import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s29343 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035927978913873974) (lf 57349) (lf 57349)) (node (lf 56628540153895) (lf 1026943867054456872) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630687899719) (lf 6789068426640514777096) (lf 56630687899719) (lf 56630687899719)) (node (lf 13503584176538181550126) (lf 7969741127546529169444) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 109960827576454) (lf 12885426216) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449485359) (lf 981883683269722164) (lf 7449485359) (lf 7449485359)) (node (lf 101553310987325458780586000) (lf 999873890375745544) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195149) (lf 972874282441424944) (lf 3195149) (lf 3195149))) (node (node (lf 3422724115) (lf 13691240524) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855654) (lf 8043744288718243676218) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622509781) (lf 828739301948194828) (lf 123709622509781) (lf 123709622509781)) (lf 3277113)) (node (node (lf 10537361557) (lf 981870488727535644) (lf 10537361557) (lf 10537361557)) (node (lf 69823216705591) (lf 1053954471044661324) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101313240) (lf 693636808134836246) (lf 15101313240) (lf 15101313240)) (lf 3539303))) (node (node (node (lf 1597573) (lf 105561572507659) (lf 1597573) (lf 1597573)) (node (lf 31338833174537) (lf 8264961094718503436332) (lf 31338833174537) (lf 31338833174537)) (node (lf 14564270277) (lf 828737101985218568) (lf 14564270277) (lf 14564270277)) (node (lf 1666396739890462770) (lf 8781532974780047196196) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 95118293082253) (lf 117659287601196) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040583343) (lf 8486340043499488362550) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 7010429357724455305228) (lf 14698569923) (lf 14698569923)) (node (lf 3293463) (lf 972878680487936056) (lf 3293463) (lf 3293463))) (node (node (lf 10182981046450943836164) (lf 14630764634) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135801968320663) (lf 918839885153534016) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967070923) (lf 6272586620770541846548) (lf 14967070923) (lf 14967070923)) (lf 3162439)) (node (node (lf 12819095707) (lf 918828887084204072) (lf 12819095707) (lf 12819095707)) (node (lf 860289795624386718) (lf 1053958869493825620) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1876069) (lf 738675003700281370) (lf 1876069) (lf 1876069)) (lf 3424627))) (node (node (node (lf 1409392645) (lf 119854821228555) (lf 1409392645) (lf 1409392645)) (node (lf 129204227498147) (lf 981879284820557868) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058124478226456714) (lf 7231871349203642138632) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7986798679) (lf 7969759143044550311974) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187979) (lf 105565330604086) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 954863185017077814) (lf 1466419) (lf 1466419)) (node (lf 972894631594852500) (lf 7231817308207136849932) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3326241) (lf 107757508804676) (lf 3326241) (lf 3326241))) (node (node (lf 84023517546408279781031942) (lf 981870486713860124) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 66524279119913) (lf 918844283200045128) (lf 66524279119913) (lf 66524279119913)) (node (lf 1745101) (lf 81369229426708) (lf 1745101) (lf 1745101)) (lf 3260753)) (node (node (lf 2886000675) (lf 918834384642424872) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 1026940569861783642) (lf 5033746499) (lf 5033746499)) (node (lf 15504007335) (lf 828746998529589274) (lf 15504007335) (lf 15504007335)) (lf 12080734260))) (node (node (node (lf 73735) (lf 94568469331996) (lf 73735) (lf 73735)) (node (lf 1351106279510458380) (lf 837768495193604148) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 112713499443340) (lf 7231952413996934955016) (lf 112713499443340) (lf 112713499443340)) (node (lf 794689) (lf 91264834388006) (lf 794689) (lf 794689))) (node (node (lf 2214731789) (lf 123158187999296) (lf 2214731789) (lf 2214731789)) (node (lf 1387137825643986964) (lf 7822284280641524072506) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 999917878962176150) (lf 6493992581253686394892) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3457325) (lf 999917870841004112) (lf 3457325) (lf 3457325))) (node (node (lf 102814874558611) (lf 819740902141902876) (lf 102814874558611) (lf 102814874558611)) (node (lf 11584834533905444192282) (lf 1053952272021405768) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 8265145767599913156766) (lf 7010591491709087449108) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3473755)) (node (node (lf 88255274414894044026257412) (lf 109959216431144) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 112713432342723) (lf 1053968765098475622) (lf 112713432342723) (lf 112713432342723)) (node (lf 1630363545428901930) (lf 101159767834656) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 100059182333963)))) (node (node (node (node (lf 548869) (lf 1053944576715079738) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 1053967664244621352) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768159698950) (lf 7969660047360073564168) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943791) (lf 7969759141945038684196) (lf 16040943791) (lf 16040943791))) (node (node (lf 221195) (lf 14362001448) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 1008905281033994292) (lf 4228243495) (lf 4228243495)) (node (lf 12396644407632368042000) (lf 972852292208951304) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3326221) (lf 8191327243009885143088) (lf 3326221) (lf 3326221))) (node (node (lf 10403094675) (lf 126458065109076) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 8412724206189379584058) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008925627905638600) (lf 7453340366678639755276) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3522875)) (node (node (lf 1302559) (lf 1008892086491807772) (lf 1302559) (lf 1302559)) (node (lf 106115691405495) (lf 963886876543598676) (lf 106115691405495) (lf 106115691405495)) (node (lf 7181492323) (lf 6272631657866327261206) (lf 7181492323) (lf 7181492323)) (lf 3457387))) (node (node (node (lf 1204363) (lf 1053952273296474184) (lf 1204363) (lf 1204363)) (node (lf 31339370061833) (lf 864785694508711980) (lf 31339370061833) (lf 31339370061833)) (node (lf 118760746287240) (lf 972852292208558088) (lf 118760746287240) (lf 118760746287240)) (node (lf 1859795) (lf 1071946878650204196) (lf 1859795) (lf 1859795))) (node (node (lf 6346382602072256233604) (lf 11543707692) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91880723694654925561987088) (lf 7896071254737473241142) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48933972254741) (lf 666609716033650700) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244315) (lf 972878680488017976) (lf 3244315) (lf 3244315))) (node (node (lf 117110136283269) (lf 15033417824) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076626847213796245654) (lf 963875881427320896) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066955) (lf 693635711173345300) (lf 122610245066955) (lf 122610245066955)) (lf 3293511)) (node (node (lf 14966841503) (lf 1053936877918584872) (lf 14966841503) (lf 14966841503)) (node (lf 35738356162593) (lf 981902374967394390) (lf 35738356162593) (lf 35738356162593)) (node (lf 195719848296484) (lf 855768595756744730) (lf 195719848296484) (lf 195719848296484)) (lf 3408249))) (node (node (node (lf 4630814725) (lf 1053965467436007520) (lf 4630814725) (lf 4630814725)) (node (lf 6862972516324592599178) (lf 1008900882987483180) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921925) (lf 7969741112153366380552) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577650871) (lf 7969786164642314584102) (lf 16577650871) (lf 16577650871))) (node (node (lf 1695889) (lf 117659958689846) (lf 1695889) (lf 1695889)) (node (lf 12282405043) (lf 981884782378696758) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 8781343810401557757964) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227943) (lf 972885277557784644) (lf 3227943) (lf 3227943))) (node (node (lf 819742003734659206) (lf 85770363011100) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115288719541) (lf 954873080621727816) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826911) (lf 6125057704176870785044) (lf 1826911) (lf 1826911)) (lf 3391829)) (node (node (lf 15235063971) (lf 100064014286888) (lf 15235063971) (lf 15235063971)) (node (lf 14161584323) (lf 8634103170363527299168) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526567) (lf 972862187813601306) (lf 131407143526567) (lf 131407143526567)) (lf 1106040))) (node (node (node (lf 1122439) (lf 112160655638556) (lf 1122439) (lf 1122439)) (node (lf 97318390292621) (lf 900818889976905780) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376005711) (lf 8781478916191355863048) (lf 6376005711) (lf 6376005711)) (node (lf 3227907) (lf 972868784883367974) (lf 3227907) (lf 3227907))) (node (node (lf 3288473609) (lf 112163608428616) (lf 3288473609) (lf 3288473609)) (node (lf 99517816152213) (lf 864793391090106426) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 8191093036038052151308) (lf 1777753) (lf 1777753)) (lf 3211569)) (node (node (lf 8043492070650799079562) (lf 864776898415689756) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 102816351084699) (lf 8634031101774372962380) (lf 102816351084699) (lf 102816351084699)) (node (lf 1004422578034032798) (lf 7231979442191768993812) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3293535)) (node (node (lf 99517413499013) (lf 1026932871938015272) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713432342661) (lf 5682227753418909384712) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407411765419) (lf 107756837699616) (lf 131407411765419) (lf 131407411765419)) (lf 8053391371)))) (node (node (node (node (lf 286739) (lf 900825483422728203) (lf 286739) (lf 286739)) (node (lf 1035927981061849222) (lf 128650914381864) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 40136939708425) (lf 7231799291609604079624) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958065) (lf 7969786163542802956324) (lf 1958065) (lf 1958065))) (node (node (lf 1269899) (lf 15435874344) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 1035926878798266420) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 5534689831825006821388) (lf 6107619411) (lf 6107619411)) (node (lf 3260687) (lf 855785089639366712) (lf 3260687) (lf 3260687))) (node (node (lf 12013723795) (lf 119861129461846) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 1035930176930496570) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866671304) (lf 7969876222341210996748) (lf 123159866671304) (lf 123159866671304)) (lf 3309887)) (node (node (lf 6375612447) (lf 1035913684256079900) (lf 6375612447) (lf 6375612447)) (node (lf 106115691372703) (lf 8634085149367948017748) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789635) (lf 7969741119849947774998) (lf 15369789635) (lf 15369789635)) (lf 3244399))) (node (node (node (lf 1597587) (lf 112158239719435) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 900814491930394668) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 6789140484234552836104) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023543) (lf 1071946878650286116) (lf 2023543) (lf 2023543))) (node (node (lf 7527046286980775231620) (lf 109963242962996) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751783085) (lf 7527172402059630149686) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531272257522401300) (lf 5682272791614206427148) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3473693) (lf 882809985267433534) (lf 3473693) (lf 3473693))) (node (node (lf 954862087049461892) (lf 15436021862) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953558581) (lf 1008911878103760960) (lf 35737953558581) (lf 35737953558581)) (node (lf 999919527894007962) (lf 8781343814799604269076) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244363)) (node (node (lf 10625612834976808796176) (lf 954862082686615592) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115624272048) (lf 1026938370838528086) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369543845) (lf 972862187813208090) (lf 15369543845) (lf 15369543845)) (lf 3539321))) (node (node (node (lf 13221568645) (lf 125352782102539) (lf 13221568645) (lf 13221568645)) (node (lf 8633913991695749628042) (lf 1053936878858616876) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1495239061920104516) (lf 7969759126551875895304) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 8523735103) (lf 7453313359374526644262) (lf 8523735103) (lf 8523735103))) (node (node (lf 1302663) (lf 105565599039546) (lf 1302663) (lf 1302663)) (node (lf 12550856883) (lf 1026920778652483638) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151174) (lf 828739301008474124) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3408169) (lf 999910174259494982) (lf 3408169) (lf 3408169))) (node (node (lf 7896026205551422750854) (lf 774704905868115996) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12886417590) (lf 963880279876485192) (lf 12886417590) (lf 12886417590)) (node (lf 53332690001951) (lf 7969732111551181389844) (lf 53332690001951) (lf 53332690001951)) (lf 3539285)) (node (node (lf 12013887651) (lf 102263037575208) (lf 12013887651) (lf 12013887651)) (node (lf 1017928978064244931) (lf 1035951067651424352) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1892553) (lf 999889283538255904) (lf 1892553) (lf 1892553)) (lf 85771235426332))) (node (node (node (lf 40134926016521) (lf 125354795368476) (lf 40134926016521) (lf 40134926016521)) (node (lf 96768634470564) (lf 918833288083767348) (lf 96768634470564) (lf 96768634470564)) (node (lf 7449731147) (lf 7969849198544423469064) (lf 7449731147) (lf 7449731147)) (node (lf 3547567) (lf 7453340383171314171946) (lf 3547567) (lf 3547567))) (node (node (lf 5436219409) (lf 123158724870216) (lf 5436219409) (lf 5436219409)) (node (lf 99517749035156) (lf 8043699252721969889338) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332287348809) (lf 7231871351402665394188) (lf 53332287348809) (lf 53332287348809)) (lf 3375413)) (node (node (lf 1286173) (lf 900805695434719260) (lf 1286173) (lf 1286173)) (node (lf 102816283967642) (lf 981896877006602316) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332690018337) (lf 7969876226739257507860) (lf 53332690018337) (lf 53332690018337)) (lf 3391845)) (node (node (lf 810742502000967812) (lf 1026937269984591912) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125907840311429) (lf 6272523563778688778248) (lf 125907840311429) (lf 125907840311429)) (node (lf 130857655943338) (lf 118753161953312) (lf 130857655943338) (lf 130857655943338)) (lf 900814492802809900)))) (node (node (node (node (lf 1106053) (lf 981890277923356683) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 8264952087519248678956) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933703852101) (lf 693629111553441800) (lf 48933703852101) (lf 48933703852101)) (node (lf 974899) (lf 8191210142822503530532) (lf 974899) (lf 974899))) (node (node (lf 80999653353768227677749252) (lf 98967589650476) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 7379535399074901999670) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 6124985642184786214924) (lf 14295916691) (lf 14295916691)) (node (lf 3227925) (lf 7453367412465659838520) (lf 3227925) (lf 3227925))) (node (node (lf 7748434236364146507923) (lf 14362329174) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 8486403099391829803072) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558297154224275530) (lf 8191327223218675843084) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178821)) (node (node (lf 4228112407) (lf 85770363666460) (lf 4228112407) (lf 4228112407)) (node (lf 864796144299327662) (lf 1026937271729553492) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15504007331) (lf 882787995705966614) (lf 15504007331) (lf 15504007331)) (lf 3342703))) (node (node (node (lf 872488965) (lf 116557561659476) (lf 872488965) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 8265096202707324796972) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314800843) (lf 7969732104954111623176) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147447) (lf 6789167522324991524902) (lf 8121147447) (lf 8121147447))) (node (node (lf 385031) (lf 128654940913716) (lf 385031) (lf 385031)) (node (lf 12953460909) (lf 8265060179407863906358) (lf 12953460909) (lf 12953460909)) (node (lf 14564368581) (lf 6272586616372495335436) (lf 14564368581) (lf 14564368581)) (node (lf 3211553) (lf 972881979022819390) (lf 3211553) (lf 3211553))) (node (node (lf 47830836371475) (lf 774704900767809564) (lf 47830836371475) (lf 47830836371475)) (node (lf 66524816023607) (lf 1053947873974894656) (lf 66524816023607) (lf 66524816023607)) (node (lf 1794205) (lf 828743699054985236) (lf 1794205) (lf 1794205)) (lf 3539277)) (node (node (lf 10625756967207516209168) (lf 98964099989544) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 12953518256) (lf 117656200872022) (lf 12953518256) (lf 12953518256)) (node (lf 61029808136231) (lf 6272640667264605274138) (lf 61029808136231) (lf 61029808136231)) (lf 3383707))) (node (node (node (lf 11074183301) (lf 128652189565034) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 8264961099116549947444) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980293) (lf 792708305905909768) (lf 13758980293) (lf 13758980293)) (node (lf 1040481) (lf 8781478932684030279718) (lf 1040481) (lf 1040481))) (node (node (lf 1695919) (lf 12483231802) (lf 1695919) (lf 1695919)) (node (lf 12550824083) (lf 1053942376416755766) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415255) (lf 76971182915596) (lf 135804250415255) (lf 135804250415255)) (node (lf 3244331) (lf 130849266335814) (lf 3244331) (lf 3244331))) (node (node (lf 85231410240267290920763402) (lf 810733703289798684) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576050203) (lf 1008916275747618888) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025162959) (lf 7969741118750436147220) (lf 123710025162959) (lf 123710025162959)) (lf 3277145)) (node (node (lf 24741763391493) (lf 918844280247222312) (lf 24741763391493) (lf 24741763391493)) (node (lf 55531042054213) (lf 123153759010912) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076604459) (lf 91264834125856) (lf 61030076604459) (lf 61030076604459)) (lf 1053928084040663068))) (node (node (node (lf 9740205152083120300038) (lf 10470015004) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1433647) (lf 954862085505450036) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 7969876220142187741192) (lf 14966972619) (lf 14966972619)) (node (lf 3260681) (lf 882802288686039088) (lf 3260681) (lf 3260681))) (node (node (lf 96766755176584) (lf 13422805064) (lf 96766755176584) (lf 96766755176584)) (node (lf 31339772698647) (lf 7896161328929044070458) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769429) (lf 7969759128750899150860) (lf 66526963769429) (lf 66526963769429)) (lf 3506485)) (node (node (lf 18143888187405) (lf 918820094346887196) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956091) (lf 1008918475173527628) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510288977) (lf 81369229738004) (lf 6510288977) (lf 6510288977)) (lf 3539301)) (node (node (lf 8412526040113556504708) (lf 117656200593448) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 630578719991365640) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69826438324327) (lf 6272640672762163413028) (lf 69826438324327) (lf 69826438324327)) (lf 98964099989515))))) (node (node (node (node (node (lf 90117) (lf 1053942377691824182) (lf 90117) (lf 90117)) (node (lf 88858040197222780681601030) (lf 1053965465221333032) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98530627489893313900199942) (lf 7231790284410349322248) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110621361574202983892762670) (lf 8191102056431446442020) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 109960827576452) (lf 13422362664) (lf 109960827576452) (lf 109960827576452)) (node (lf 3154468903) (lf 8412724202890844700724) (lf 3154468903) (lf 3154468903)) (node (lf 12396576851988690042896) (lf 1071931485487415304) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3244301) (lf 1071953475719970864) (lf 3244301) (lf 3244301))) (node (node (lf 5570207763) (lf 117661971955796) (lf 5570207763) (lf 5570207763)) (node (lf 105015777091763) (lf 963872582892437562) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311441764553) (lf 7453313345080875483148) (lf 119311441764553) (lf 119311441764553)) (lf 3359035)) (node (node (lf 10537361549) (lf 981870489130188828) (lf 10537361549) (lf 10537361549)) (node (lf 96111964126363120197550110) (lf 1053954471447314508) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1859683) (lf 6051225692985136201750) (lf 1859683) (lf 1859683)) (lf 3359083))) (node (node (node (lf 1204359) (lf 105562445430848) (lf 1204359) (lf 1204359)) (node (lf 31339370061861) (lf 819749698637578284) (lf 31339370061861) (lf 31339370061861)) (node (lf 119310502109321) (lf 882780298318970888) (lf 119310502109321) (lf 119310502109321)) (node (lf 2023651) (lf 90165322760228) (lf 2023651) (lf 2023651))) (node (node (lf 112711552868493) (lf 123156845821996) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 837769594302578742) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 7231790286609372577804) (lf 14698569875) (lf 14698569875)) (node (lf 3326231) (lf 1071957873766481976) (lf 3326231) (lf 3326231))) (node (node (lf 117110136283283) (lf 125359358771296) (lf 117110136283283) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 918839885556187200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967070875) (lf 6789095454835348815892) (lf 14967070875) (lf 14967070875)) (lf 3211591)) (node (node (lf 14966579355) (lf 963864884028997672) (lf 14966579355) (lf 14966579355)) (node (lf 1581121) (lf 116556689244244) (lf 1581121) (lf 1581121)) (node (lf 195719848542276) (lf 747682203089240090) (lf 195719848542276) (lf 195719848542276)) (lf 3506547))) (node (node (node (lf 2483134469) (lf 119856096542810) (lf 2483134469) (lf 2483134469)) (node (lf 129205167038635) (lf 8412724198492798189612) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058123378647646346) (lf 747672309632122888) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7986798647) (lf 8781415882289246978086) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187975) (lf 109963377180726) (lf 1187975) (lf 1187975)) (node (lf 3691421747) (lf 8486466144289054965814) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 693631313126834188) (lf 1761367) (lf 1761367)) (node (lf 3227941) (lf 972885277557702724) (lf 3227941) (lf 3227941))) (node (node (lf 100615985488019) (lf 1026906483658653724) (lf 100615985488019) (lf 100615985488019)) (node (lf 66524816023593) (lf 918844283602698312) (lf 66524816023593) (lf 66524816023593)) (node (lf 1745053) (lf 972858889278324756) (lf 1745053) (lf 1745053)) (lf 3293521)) (node (node (lf 11208532131) (lf 1008906378532012072) (lf 11208532131) (lf 11208532131)) (node (lf 5570617411) (lf 1035947769116541018) (lf 5570617411) (lf 5570617411)) (node (lf 16577847527) (lf 7969822186842263846938) (lf 16577847527) (lf 16577847527)) (lf 12885426183))) (node (node (node (lf 188423) (lf 100066027552796) (lf 188423) (lf 188423)) (node (lf 1351104630041640972) (lf 864790092555223092) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695823) (lf 828737102924939272) (lf 1695823) (lf 1695823)) (node (lf 3162371) (lf 972868784883286054) (lf 3162371) (lf 3162371))) (node (node (lf 3288473613) (lf 125357211287616) (lf 3288473613) (lf 3288473613)) (node (lf 1387139475112755220) (lf 7896071256936496496698) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1108004270019068054) (lf 7453223273088327909388) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3506477) (lf 8781650096957661364312) (lf 3506477) (lf 3506477))) (node (node (lf 120409073901723) (lf 819740902544556060) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911276715) (lf 1053952272424058952) (lf 105015911276715) (lf 105015911276715)) (node (lf 1008928926708973726) (lf 828743699994705940) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3490139)) (node (node (lf 99517413499043) (lf 109959619084328) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111478853827) (lf 126452293894246) (lf 117111478853827) (lf 117111478853827)) (node (lf 1630361895557480490) (lf 909828284765110304) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 109955994943499)))) (node (node (node (node (lf 155659) (lf 102262634921995) (lf 155659) (lf 155659)) (node (lf 127005875298467) (lf 125352782102568) (lf 127005875298467) (lf 127005875298467)) (node (lf 1646665) (lf 5682272789415183171592) (lf 1646665) (lf 1646665)) (node (lf 16040911055) (lf 8781415881189735350308) (lf 16040911055) (lf 16040911055))) (node (node (lf 352267) (lf 14630469672) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 8486529193584326639668) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 999873890375827464) (lf 1728595) (lf 1728595)) (node (lf 3162383) (lf 8781623053369664536624) (lf 3162383) (lf 3162383))) (node (node (lf 12013707411) (lf 128657088397396) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 1008908579568877626) (lf 105015777091735) (lf 105015777091735)) (node (lf 123159866687700) (lf 855760900383555596) (lf 123159866687700) (lf 123159866687700)) (lf 3162431)) (node (node (lf 2214846491) (lf 1008892086894460956) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405487) (lf 981901275053113428) (lf 106115691405487) (lf 106115691405487)) (node (lf 6913024035) (lf 8191093041535610290198) (lf 6913024035) (lf 6913024035)) (lf 3506539))) (node (node (node (lf 1335435) (lf 109960491892808) (lf 1335435) (lf 1335435)) (node (lf 10920724719606218145828) (lf 864785694911365164) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1663051) (lf 6125057697579801018376) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 8781559996377811468324) (lf 1859763) (lf 1859763))) (node (node (lf 7526974222789667537028) (lf 11543756844) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11215841098488869093392) (lf 8412580088802280210486) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1531272257522516036) (lf 7969660049559096819724) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3277083) (lf 1071957873766563896) (lf 3277083) (lf 3277083))) (node (node (lf 810733704834072708) (lf 128658162139236) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651826838) (lf 963875881829974080) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066907) (lf 693635711844433940) (lf 122610245066907) (lf 122610245066907)) (lf 3342663)) (node (node (lf 35736342749213) (lf 94566053412904) (lf 35736342749213) (lf 35736342749213)) (node (lf 35737953509409) (lf 8412724221582542372950) (lf 35737953509409) (lf 35737953509409)) (node (lf 15369789637) (lf 882790193923620890) (lf 15369789637) (lf 15369789637)) (lf 3449251))) (node (node (node (lf 9463472261) (lf 123154631426144) (lf 9463472261) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 1026915281094344748) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921869) (lf 8781397851398063046664) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805122822326) (lf 7010591501604692099110) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1302667) (lf 123157516910646) (lf 1302667) (lf 1302667)) (node (lf 12550840499) (lf 8486511180285328752694) (lf 12550840499) (lf 12550840499)) (node (lf 52232641470535) (lf 738667307118886924) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260711) (lf 999906875724660804) (lf 3260711) (lf 3260711))) (node (node (lf 963857191810515078) (lf 6641602571436743295004) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105565532897460) (lf 8043744296414825070664) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332690034775) (lf 6789140490831622602772) (lf 53332690034775) (lf 53332690034775)) (lf 3424597)) (node (node (lf 11476983971) (lf 864793387331960872) (lf 11476983971) (lf 11476983971)) (node (lf 15235326147) (lf 1026943868396666976) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941351) (lf 8191327230915257237530) (lf 135805726941351) (lf 135805726941351)) (lf 1138808))) (node (node (node (lf 1237127) (lf 116558702215196) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 7822338320538517733428) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 7231979435594699227144) (lf 7449747535) (lf 7449747535)) (node (lf 3252619) (lf 8191327237512327004198) (lf 3252619) (lf 3252619))) (node (node (lf 5435957257) (lf 116561655005256) (lf 5435957257) (lf 5435957257)) (node (lf 101716973625493) (lf 900822188109135930) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 8781388846397831544844) (lf 53332287348821) (lf 53332287348821)) (lf 3244337)) (node (node (lf 8043618172539944263818) (lf 864776898818342940) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 104466155454634) (lf 954875279242330188) (lf 104466155454634) (lf 104466155454634)) (node (lf 1843297) (lf 882786895523250196) (lf 1843297) (lf 1843297)) (lf 3318163)) (node (node (lf 125906229502117) (lf 112158239719464) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377215173) (lf 630578716770140168) (lf 125908377215173) (lf 125908377215173)) (node (lf 129207851638955) (lf 107757508788256) (lf 129207851638955) (lf 129207851638955)) (lf 9329115176)))) (node (node (node (node (lf 548883) (lf 918839882200645639) (lf 548883) (lf 548883)) (node (lf 1035927981531652230) (lf 128651317035048) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933703852103) (lf 675614715594063880) (lf 48933703852103) (lf 48933703852103)) (node (lf 1949872) (lf 7010591500505180471332) (lf 1949872) (lf 1949872))) (node (node (lf 1400971) (lf 15704342568) (lf 1400971) (lf 1400971)) (node (lf 12819243183) (lf 1053941276905127988) (lf 12819243183) (lf 12819243183)) (node (lf 5839151123) (lf 5682263784414951669772) (lf 5839151123) (lf 5839151123)) (node (lf 3293455) (lf 7969849224932702535736) (lf 3293455) (lf 3293455))) (node (node (lf 14161207443) (lf 123159664394326) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 1035930177333149754) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 76971183226892) (lf 1794139) (lf 1794139)) (lf 3326271)) (node (node (lf 2080595991) (lf 1035913684658733084) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309487) (lf 1008922872817385556) (lf 105015911309487) (lf 105015911309487)) (node (lf 15369789603) (lf 7453250300183650320406) (lf 15369789603) (lf 15369789603)) (lf 3260783))) (node (node (node (lf 1597603) (lf 112159515148364) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 8265060173910305767468) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 7231862342004387381256) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523817079) (lf 8191327236412815376420) (lf 8523817079) (lf 8523817079))) (node (node (lf 385041) (lf 123157382692916) (lf 385041) (lf 385041)) (node (lf 11879702701) (lf 7896107283534492270646) (lf 11879702701) (lf 11879702701)) (node (lf 14295916741) (lf 7969669056758351577100) (lf 14295916741) (lf 14295916741)) (node (lf 3490077) (lf 882809985938522174) (lf 3490077) (lf 3490077))) (node (node (lf 7822230220957683957892) (lf 15436071014) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772813353) (lf 1026926276210622528) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843419) (lf 738671705165398036) (lf 1843419) (lf 1843419)) (lf 3342667)) (node (node (lf 10625756950164884652048) (lf 1008905279020367912) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12953567416) (lf 1026938371241181270) (lf 12953567416) (lf 12953567416)) (node (lf 125909249589412) (lf 6272631660065350516762) (lf 125909249589412) (lf 125909249589412)) (lf 3187075))) (node (node (node (lf 10000375941) (lf 125353654730852) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 1053936879261270060) (lf 1417261) (lf 1417261)) (node (lf 1495239061920104460) (lf 8781415865796572561416) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8523604031) (lf 828753596270444582) (lf 8523604031) (lf 8523604031))) (node (node (lf 1695879) (lf 109963645616186) (lf 1695879) (lf 1695879)) (node (lf 12282388643) (lf 1026920779055136822) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151126) (lf 855760899175350284) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3457321) (lf 1071967769371164742) (lf 3457321) (lf 3457321))) (node (node (lf 1269787) (lf 774704906270769180) (lf 1269787) (lf 1269787)) (node (lf 12886417588) (lf 8265123239698251857992) (lf 12886417588) (lf 12886417588)) (node (lf 69825364451415) (lf 8191093040436098662420) (lf 69825364451415) (lf 69825364451415)) (lf 3359063)) (node (node (lf 15235113123) (lf 900825483422728232) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 1035951068054077536) (lf 1613893) (lf 1613893)) (node (lf 1876169) (lf 1071946878649925664) (lf 1876169) (lf 1876169)) (lf 819740903416971292))) (node (node (node (lf 9740061023700435124228) (lf 126454307012636) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 96768634470540) (lf 918833288486420532) (lf 96768634470540) (lf 96768634470540)) (node (lf 6375989319) (lf 882780298453483528) (lf 6375989319) (lf 6375989319)) (node (lf 3178761) (lf 8191327239711350259754) (lf 3178761) (lf 3178761))) (node (node (lf 9731940489) (lf 126457259802696) (lf 9731940489) (lf 9731940489)) (node (lf 101167217803412) (lf 8486421110491804434490) (lf 101167217803412) (lf 101167217803412)) (node (lf 66526963769431) (lf 7969741114352389636108) (lf 66526963769431) (lf 66526963769431)) (lf 3391797)) (node (node (lf 18143888236565) (lf 900805695837372444) (lf 18143888236565) (lf 18143888236565)) (node (lf 855786745484361882) (lf 8412724216084984234060) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510338129) (lf 8191237155624174780436) (lf 6510338129) (lf 6510338129)) (lf 3424613)) (node (node (lf 1026919682631049378) (lf 116556286296104) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125908377182341) (lf 6493884492663606050824) (lf 125908377182341) (lf 125908377182341)) (node (lf 129207784521898) (lf 130849266253856) (lf 129207784521898) (lf 129207784521898)) (lf 94566053412875)))) (node (node (node (node (lf 1138821) (lf 1008911876090232843) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 810742498980167724) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 6272586614173472079880) (lf 44535120437257) (lf 44535120437257)) (node (lf 811091) (lf 882795692287361060) (lf 811091) (lf 811091))) (node (node (lf 81000833945388945089052676) (lf 100067101294636) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 7822257256844736544822) (lf 16040452267) (lf 16040452267)) (node (lf 14698602707) (lf 6272559594774731063308) (lf 14698602707) (lf 14698602707)) (node (lf 3162391) (lf 882806687403638840) (lf 3162391) (lf 3162391))) (node (node (lf 1220629) (lf 123159932829786) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 8633977051981774651456) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224275482) (lf 5682272796012252938260) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195205)) (node (node (lf 6375596055) (lf 819749693805658152) (lf 6375596055) (lf 6375596055)) (node (lf 864796144299327646) (lf 1035944470581657684) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15772442819) (lf 82468741365782) (lf 15772442819) (lf 15772442819)) (lf 3482023))) (node (node (node (lf 1409359877) (lf 116557561708628) (lf 1409359877) (lf 1409359877)) (node (lf 102816082665643) (lf 954857687056285740) (lf 102816082665643) (lf 102816082665643)) (node (lf 129207314768067) (lf 6272640657369000624136) (lf 129207314768067) (lf 129207314768067)) (node (lf 8523800679) (lf 7010528451209908797478) (lf 8523800679) (lf 8523800679))) (node (node (lf 385055) (lf 12080578612) (lf 385055) (lf 385055)) (node (lf 11879686289) (lf 918834387595395126) (lf 11879686289) (lf 11879686289)) (node (lf 14564368533) (lf 6493947545257412608012) (lf 14564368533) (lf 14564368533)) (node (lf 3244321) (lf 1071961172301365310) (lf 3244321) (lf 3244321))) (node (node (lf 10256632915856606773254) (lf 810733698323644444) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 66524279136297) (lf 1053947874377547840) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843413) (lf 855765297221861396) (lf 1843413) (lf 1843413)) (lf 3178833)) (node (node (lf 1335331) (lf 98964502642728) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 8412724223781565628506) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219142) (lf 6789149501329412243482) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 9060024331))) (node (node (node (lf 13221666949) (lf 128651317035019) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 8412535051706494795828) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 792708306576998408) (lf 112713566560397) (lf 112713566560397)) (node (lf 1040449) (lf 882796791127900198) (lf 1040449) (lf 1040449))) (node (node (lf 7600842271574581133446) (lf 12483280954) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1482805) (lf 1053942376819408950) (lf 1482805) (lf 1482805)) (node (lf 122609976631447) (lf 972854491231813644) (lf 122609976631447) (lf 122609976631447)) (node (lf 3309867) (lf 999917870841004102) (lf 3309867) (lf 3309867))) (node (node (lf 85232590831888008332066826) (lf 7379517370382741323804) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629402) (lf 1008916276150272072) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025162911) (lf 7969759133148945661972) (lf 123710025162911) (lf 123710025162911)) (lf 3359067)) (node (node (lf 55528357437477) (lf 954873077803057192) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042086981) (lf 1053967665184194660) (lf 55531042086981) (lf 55531042086981)) (node (lf 58830516477995) (lf 972868784883023904) (lf 58830516477995) (lf 58830516477995)) (lf 85769960259595))) (node (node (node (lf 79174032212100) (lf 12080021544) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719403) (lf 963869284760207412) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 8191237149027105013768) (lf 16040714443) (lf 16040714443)) (node (lf 3293449) (lf 882802289357127728) (lf 3293449) (lf 3293449))) (node (node (lf 1204243) (lf 123158993305676) (lf 1204243) (lf 1204243)) (node (lf 34638307680295) (lf 8043735281518988918842) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426865737) (lf 7969786150348663422988) (lf 66526426865737) (lf 66526426865737)) (lf 3522869)) (node (node (lf 1279038238836817932) (lf 8265096193911231774748) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356211759) (lf 1026932873280389196) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332287299617) (lf 909808493958610964) (lf 53332287299617) (lf 53332287299617)) (lf 3359079)) (node (node (lf 1026919682631049348) (lf 1008926169741606952) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8412670170696942895236) (lf 7969624018563054534664) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030076833839) (lf 6494001601647080685604) (lf 61030076833839) (lf 61030076833839)) (lf 98965375615028))))) (node (node (node (node (node (lf 155653) (lf 100063611633675) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 123153356161064) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217785703672605851654) (lf 666607516339306504) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943847) (lf 6494019616045590200356) (lf 16040943847) (lf 16040943847))) (node (node (lf 1138699) (lf 13690830888) (lf 1138699) (lf 1138699)) (node (lf 4228243499) (lf 8634085131775761973300) (lf 4228243499) (lf 4228243499)) (node (lf 12396644407632502292496) (lf 7969903241739952013320) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3260685) (lf 7969903263730184568880) (lf 3260685) (lf 3260685))) (node (node (lf 1812127763) (lf 123159530176596) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957927) (lf 963872583295090746) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509769) (lf 828739302619283468) (lf 123709622509769) (lf 123709622509769)) (lf 3391803)) (node (node (lf 10537312397) (lf 8412724189696705167388) (lf 10537312397) (lf 10537312397)) (node (lf 96114251527134608588390430) (lf 112158642733132) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6913040483) (lf 6125012669280108625942) (lf 6913040483) (lf 6913040483)) (lf 3391851))) (node (node (node (lf 1335431) (lf 918844284475113544) (lf 1335431) (lf 1335431)) (node (lf 26940786647049) (lf 837764097147093036) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490495625) (lf 74771488571400) (lf 13490495625) (lf 13490495625)) (node (lf 2023635) (lf 972867685371658276) (lf 2023635) (lf 2023635))) (node (node (lf 95118293049477) (lf 125355869110316) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622125) (lf 7379562420672666271798) (lf 35737416622125) (lf 35737416622125)) (node (lf 8043744303020015894674) (lf 666609715362562060) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3162395) (lf 909828285167910968) (lf 3162395) (lf 3162395))) (node (node (lf 117108525670533) (lf 128657893703776) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 954868682172563520) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698569931) (lf 7010456383720266088468) (lf 14698569931) (lf 14698569931)) (lf 3227975)) (node (node (lf 12819095703) (lf 981879282806915112) (lf 12819095703) (lf 12819095703)) (node (lf 35738356228145) (lf 8412697199984778100822) (lf 35738356228145) (lf 35738356228145)) (node (lf 195719848542244) (lf 765696601867157530) (lf 195719848542244) (lf 195719848542244)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 119856096591962) (lf 4630618117) (lf 4630618117)) (node (lf 129205167055019) (lf 8634085127377715462188) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058124478159274122) (lf 7453232278088559411208) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781975) (lf 6789194543922755797030) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302673) (lf 112162400469046) (lf 1302673) (lf 1302673)) (node (lf 3959857203) (lf 963870383869182006) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 693631313797922828) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162407) (lf 999906875724578884) (lf 3162407) (lf 3162407))) (node (node (lf 118209782145171) (lf 1053928081825529884) (lf 118209782145171) (lf 118209782145171)) (node (lf 11511056563710617616424) (lf 8265096218100487585864) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1679517) (lf 999880487445200916) (lf 1679517) (lf 1679517)) (lf 3342673)) (node (node (lf 11476967587) (lf 1053942375476805672) (lf 11476967587) (lf 11476967587)) (node (lf 6644359235) (lf 1053962167626055770) (lf 6644359235) (lf 6644359235)) (node (lf 16040911015) (lf 7969876230037792391194) (lf 16040911015) (lf 16040911015)) (lf 15033171979))) (node (node (node (lf 319495) (lf 102265050841116) (lf 319495) (lf 319495)) (node (lf 1351106279510409228) (lf 864790092957876276) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436465227) (lf 828737103596027912) (lf 5436465227) (lf 5436465227)) (node (lf 3187075) (lf 1071947978161831974) (lf 3187075) (lf 3187075))) (node (node (lf 5435957261) (lf 12885884992) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740197) (lf 8412580091001303466042) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108007568621101206) (lf 738667310071709708) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3522861)) (node (node (lf 120409073868947) (lf 837755301054070812) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276699) (lf 109959619477576) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008928926708908190) (lf 828743700665794580) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3539291)) (node (node (lf 125905692565667) (lf 954875276826345512) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 128651317149802) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407411962059) (lf 101160438923296) (lf 131407411962059) (lf 131407411962059)) (lf 112159514787880)))) (node (node (node (node (lf 286731) (lf 102263037575179) (lf 286731) (lf 286731)) (node (lf 819750800901554310) (lf 126451891093544) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453701) (lf 675614713043927048) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911023) (lf 6789194542823244169252) (lf 16040911023) (lf 16040911023))) (node (node (lf 614411) (lf 15033172008) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 1026919679543509044) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 1071931485487497224) (lf 5839167571) (lf 5839167571)) (node (lf 3211535) (lf 7231979461982978293816) (lf 3211535) (lf 3211535))) (node (node (lf 14161191059) (lf 14228062292) (lf 14161191059) (lf 14161191059)) (node (lf 135802505339063) (lf 1026922977675739194) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311374647496) (lf 7969849200743446724620) (lf 119311374647496) (lf 119311374647496)) (lf 3244351)) (node (node (lf 2214846487) (lf 1026906485001322524) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405471) (lf 981901275455766612) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504023779) (lf 6272640665065582018582) (lf 15504023779) (lf 15504023779)) (lf 3539307))) (node (node (node (lf 1597579) (lf 109960491941960) (lf 1597579) (lf 1597579)) (node (lf 10920724715757726105608) (lf 8486403088396713525292) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 58829979623499) (lf 6272631650169745866760) (lf 58829979623499) (lf 58829979623499)) (node (lf 1728691) (lf 972867685371740196) (lf 1728691) (lf 1728691))) (node (node (lf 7527046280383705464964) (lf 100067638165556) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215908654132681342992) (lf 8486367065097252634678) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1531272257522515988) (lf 8191020978444014092300) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3293467) (lf 8191327247407931654200) (lf 3293467) (lf 3293467))) (node (node (lf 954848892909928580) (lf 15301804132) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 981890279936835648) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245001371) (lf 7969687075554907602964) (lf 122610245001371) (lf 122610245001371)) (lf 3162443)) (node (node (lf 53330676293663) (lf 94566456066088) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362477601) (lf 1008923972329013334) (lf 4362477601) (lf 4362477601)) (node (lf 15369789605) (lf 84667093221402) (lf 15369789605) (lf 15369789605)) (lf 3473785))) (node (node (node (lf 10000343173) (lf 123153758814219) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695816810634) (lf 1026915281496997932) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 42336231399437) (lf 6494019600652427411464) (lf 42336231399437) (lf 42336231399437)) (node (lf 1693419988264353848) (lf 7231952430489609371686) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1433739) (lf 12214796342) (lf 1433739) (lf 1433739)) (node (lf 12148170915) (lf 1008906380142968886) (lf 12148170915) (lf 12148170915)) (node (lf 65427317907527) (lf 747674506507845644) (lf 65427317907527) (lf 65427317907527)) (node (lf 3309863) (lf 8191327254005001420868) (lf 3309863) (lf 3309863))) (node (node (lf 963870385950048390) (lf 6715389547731715719196) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105565532897460) (lf 8265105225299742343240) (lf 105565532897460) (lf 105565532897460)) (node (lf 69825498701915) (lf 7010501419716539875348) (lf 69825498701915) (lf 69825498701915)) (lf 3473749)) (node (node (lf 12013854883) (lf 1008908577555300392) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 1026943868799320160) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720846502) (lf 765702099425329184) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1106046))) (node (node (node (lf 1368199) (lf 119857237147676) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 8265060178308352278580) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 855758700689211400) (lf 5302214727) (lf 5302214727)) (node (lf 3318163) (lf 7969786166841337839658) (lf 3318163) (lf 3318163))) (node (node (lf 3288604689) (lf 117661166649416) (lf 3288604689) (lf 3288604689)) (node (lf 101167217918116) (lf 900822188511789114) (lf 101167217918116) (lf 101167217918116)) (node (lf 48934106603593) (lf 6272640659568023879692) (lf 48934106603593) (lf 48934106603593)) (lf 3309873)) (node (node (lf 8043618171440365453450) (lf 8043681221830785957916) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 104466155454618) (lf 954875279644983372) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690018385) (lf 7453367392674450538516) (lf 53332690018385) (lf 53332690018385)) (lf 3514795)) (node (node (lf 125905692565637) (lf 112158642372648) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111478853765) (lf 6051162634893771505672) (lf 117111478853765) (lf 117111478853765)) (node (lf 130857656139978) (lf 972885277557686304) (lf 130857656139978) (lf 130857656139978)) (lf 8456044555)))) (node (node (node (node (lf 548899) (lf 918839882200645643) (lf 548899) (lf 548899)) (node (lf 8486322024707295297670) (lf 8456699944) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 675614716265152520) (lf 44535120453641) (lf 44535120453641)) (node (lf 974947) (lf 7231952429390097743908) (lf 974947) (lf 974947))) (node (node (lf 1663115) (lf 983080) (lf 1663115) (lf 1663115)) (node (lf 16040468655) (lf 1053941277307781172) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 666609712812425228) (lf 14430150867) (lf 14430150867)) (node (lf 3326223) (lf 8781505964177399201848) (lf 3326223) (lf 3326223))) (node (node (lf 12013756563) (lf 125358687682646) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841255) (lf 1053944575440011322) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909905947) (lf 972854491232124940) (lf 52232909905947) (lf 52232909905947)) (lf 3350935)) (node (node (lf 4228112411) (lf 1053928082765594652) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309471) (lf 1008922873220038740) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772475619) (lf 8781442895090918227990) (lf 15772475619) (lf 15772475619)) (lf 3285391))) (node (node (node (lf 7158066364012550996100) (lf 112159515197516) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 918828890037256236) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206509478091) (lf 738665110377365512) (lf 129206509478091) (lf 129206509478091)) (node (lf 8121147495) (lf 8781650068370359042084) (lf 8121147495) (lf 8121147495))) (node (node (lf 253963) (lf 125356405981236) (lf 253963) (lf 253963)) (node (lf 12953460911) (lf 900819989085880374) (lf 12953460911) (lf 12953460911)) (node (lf 14295916693) (lf 6051225687487578062860) (lf 14295916693) (lf 14295916693)) (node (lf 3522845) (lf 8781532989073698357310) (lf 3522845) (lf 3522845))) (node (node (lf 954862087519248516) (lf 15704457322) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 66524279136309) (lf 1026926276613275712) (lf 66524279136309) (lf 66524279136309)) (node (lf 1794261) (lf 747678904554356756) (lf 1794261) (lf 1794261)) (lf 3457357)) (node (node (lf 87046201075363972919820304) (lf 1026919677798285352) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12953567408) (lf 1035945570495938646) (lf 12953567408) (lf 12953567408)) (node (lf 1892455) (lf 6493992588950267789338) (lf 1892455) (lf 1892455)) (lf 3219847))) (node (node (node (lf 11074117765) (lf 126453166309478) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 94566456688684) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495237412451287052) (lf 6789194527430081380360) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826438225983) (lf 7969822193439333613606) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1433759) (lf 116560715481146) (lf 1433759) (lf 1433759)) (node (lf 12282388627) (lf 1035927977907241014) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748119) (lf 882782497342226444) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162411) (lf 118753162035270) (lf 3162411) (lf 3162411))) (node (node (lf 50031738724379) (lf 8412526031313100505116) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 981894677983346760) (lf 1531963) (lf 1531963)) (node (lf 105784551419033653416149022) (lf 8781388850795878055956) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3408215)) (node (node (lf 1351717) (lf 105561169854504) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 1053965466160939104) (lf 46734412161093) (lf 46734412161093)) (node (lf 15436906696) (lf 765703198936973344) (lf 15436906696) (lf 15436906696)) (lf 900805696709787676))) (node (node (node (lf 9740205138888510980100) (lf 128653330300956) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95119165653132) (lf 8265096207105371308084) (lf 95119165653132) (lf 95119165653132)) (node (lf 7449731143) (lf 7453367386077380771848) (lf 7449731143) (lf 7449731143)) (node (lf 3211529) (lf 7010591507102250238000) (lf 3211529) (lf 3211529))) (node (node (lf 11879456909) (lf 128656283091016) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 918836586618650682) (lf 1499191) (lf 1499191)) (node (lf 66526426882121) (lf 8781397853597086302220) (lf 66526426882121) (lf 66526426882121)) (lf 3424565)) (node (node (lf 18143888236557) (lf 8265060165114212745244) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 8634085144969901506636) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 8781532965983954173972) (lf 53332689952801) (lf 53332689952801)) (lf 3457381)) (node (node (lf 1026915284114751620) (lf 116556688949288) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172896167502018) (lf 7231754255613330292744) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1071985919098699946) (lf 118753162035232) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 94567329103916)))) (node (node (node (node (lf 1204357) (lf 1026926274868150283) (lf 1204357) (lf 1204357)) (node (lf 31339370061863) (lf 810742499382820908) (lf 31339370061863) (lf 31339370061863)) (node (lf 48933166948361) (lf 8781343808202534502408) (lf 48933166948361) (lf 48933166948361)) (node (lf 811059) (lf 7969876235535350530084) (lf 811059) (lf 811059))) (node (node (lf 81000834017446539126980612) (lf 109962706092076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 7896044233139708969014) (lf 12819226791) (lf 12819226791)) (node (lf 14430134467) (lf 6493920523659648335884) (lf 14430134467) (lf 14430134467)) (node (lf 3227927) (lf 909828284765225016) (lf 3227927) (lf 3227927))) (node (node (lf 46732801187861) (lf 128657491050586) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322663) (lf 900825486644019264) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558297154224209946) (lf 6051225691885624573972) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3227973)) (node (node (lf 6375858207) (lf 837764092583575592) (lf 6375858207) (lf 6375858207)) (node (lf 864796144299262110) (lf 1035944470984310868) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15772442787) (lf 1071939182068809750) (lf 15772442787) (lf 15772442787)) (lf 3359091))) (node (node (node (lf 2483101701) (lf 1026940571136852058) (lf 2483101701) (lf 2483101701)) (node (lf 129204361732267) (lf 954857687458938924) (lf 129204361732267) (lf 129204361732267)) (node (lf 8043708269824413548682) (lf 6494001586253917896712) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523800663) (lf 7453250308979743342630) (lf 8523800663) (lf 8523800663))) (node (node (lf 647215) (lf 12080627764) (lf 647215) (lf 647215)) (node (lf 12953460881) (lf 918834387998048310) (lf 12953460881) (lf 12953460881)) (node (lf 119311307415701) (lf 6789095450437302304780) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277089) (lf 909831583702794302) (lf 3277089) (lf 3277089))) (node (node (lf 10256777031044682629126) (lf 819740897712603164) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35737953542185) (lf 105561572966464) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843405) (lf 882786895388737556) (lf 1843405) (lf 1843405)) (lf 3211601)) (node (node (lf 2617548835) (lf 837769590141796392) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 1008926171352268890) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219110) (lf 6789167515727921758234) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 10470121500))) (node (node (node (lf 13221798021) (lf 9329164408) (lf 13221798021) (lf 13221798021)) (node (lf 11068262641749675245580) (lf 819754096684089396) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13758980237) (lf 7969786148149640167432) (lf 13758980237) (lf 13758980237)) (node (lf 991329) (lf 882796791798988838) (lf 991329) (lf 991329))) (node (node (lf 1187857) (lf 109964048269376) (lf 1187857) (lf 1187857)) (node (lf 1387139475112869924) (lf 100064014827574) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 135804653068439) (lf 6125057699778824273932) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326251) (lf 1071975465952673862) (lf 3326251) (lf 3326251))) (node (node (lf 85232590957989897410068490) (lf 7527091322972686172188) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814563866) (lf 1035937873511891016) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610245099727) (lf 792714903646765076) (lf 122610245099727) (lf 122610245099727)) (lf 3391835)) (node (node (lf 55528894308389) (lf 1026930672914726952) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926090784102505085681668) (lf 1053967665586847844) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1630363545429098570) (lf 855785088431357984) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 85771236081692))) (node (node (node (lf 900799099506311300) (lf 12214255656) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719399) (lf 8412697181293080428596) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 74772159971336) (lf 16040845519) (lf 16040845519)) (node (lf 3326217) (lf 7969876242132420296752) (lf 3326217) (lf 3326217))) (node (node (lf 1543675923) (lf 128656551526476) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 8486457139288823463994) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769417) (lf 7010591487311040937996) (lf 66526963769417) (lf 66526963769417)) (lf 3408183)) (node (node (lf 1279039888305586188) (lf 954848890963263516) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 69823350956087) (lf 1026932873683042380) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510223393) (lf 972858889278717972) (lf 6510223393) (lf 6510223393)) (lf 3408231)) (node (node (lf 1368103) (lf 119854821228584) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 5682263782215928414216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13503516619794991923246) (lf 6789149506826970382372) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 98964502642699))))) (node (node (node (node (node (lf 286725) (lf 900822189384204346) (lf 286725) (lf 286725)) (node (lf 88859811120685952419553286) (lf 123153758814248) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217821735768226848774) (lf 666607517010395144) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040943823) (lf 7010528450110397169700) (lf 16040943823) (lf 16040943823))) (node (node (lf 106507) (lf 14227767336) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 1008905280631341108) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632502259728) (lf 8781559980984648679432) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3293453) (lf 972874282441506864) (lf 3293453) (lf 3293453))) (node (node (lf 10134659219) (lf 125358553464916) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 981886981401952314) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008925627905638600) (lf 8781478918390379118604) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3506491)) (node (node (lf 86321998758028) (lf 8634085118581622439964) (lf 86321998758028) (lf 86321998758028)) (node (lf 96114251522628260181950494) (lf 8265105231896812109908) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7181475939) (lf 747680004065984534) (lf 7181475939) (lf 7181475939)) (lf 3441003))) (node (node (node (lf 1597575) (lf 981894679258415176) (lf 1597575) (lf 1597575)) (node (lf 31338833158153) (lf 8265006130714777223212) (lf 31338833158153) (lf 31338833158153)) (node (lf 14564270217) (lf 74772159660040) (lf 14564270217) (lf 14564270217)) (node (lf 2023603) (lf 999889283538534436) (lf 2023603) (lf 2023603))) (node (node (lf 112711552835717) (lf 126455380754476) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416622121) (lf 7822284278442500816950) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 7453151215494289850380) (lf 1744981) (lf 1744981)) (node (lf 3195163) (lf 8781560007372927746104) (lf 3195163) (lf 3195163))) (node (node (lf 117110136348821) (lf 15033368672) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925142) (lf 954868682575216704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698504347) (lf 7231817312605183361044) (lf 14698504347) (lf 14698504347)) (lf 3260743)) (node (node (lf 14966579351) (lf 1008900880973791272) (lf 14966579351) (lf 14966579351)) (node (lf 35738356228129) (lf 981902374564741206) (lf 35738356228129) (lf 35738356228129)) (node (lf 1603336999258325028) (lf 828746997589868570) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375481))) (node (node (node (lf 4630683653) (lf 1026943869403299936) (lf 4630683653) (lf 4630683653)) (node (lf 129205167022243) (lf 1008900882584829996) (lf 129205167022243) (lf 129205167022243)) (node (lf 1679437) (lf 747672310303211528) (lf 1679437) (lf 1679437)) (node (lf 16577781943) (lf 792724798580326438) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433745) (lf 116560447045686) (lf 1433745) (lf 1433745)) (node (lf 3959873587) (lf 963870384271835190) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 7969687071156861091852) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211559) (lf 1071964470836248644) (lf 3211559) (lf 3211559))) (node (node (lf 118209782210711) (lf 85769960357916) (lf 118209782210711) (lf 118209782210711)) (node (lf 11511308769138242404392) (lf 954873080219074632) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1008926177527169180) (lf 1071938082556870676) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3375445)) (node (node (lf 12013838499) (lf 100063611633704) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 119855224127578) (lf 13624713411) (lf 13624713411)) (node (lf 16577781927) (lf 1071941381092065306) (lf 16577781927) (lf 16577781927)) (lf 15033524320))) (node (node (node (lf 581639) (lf 109961632350236) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 900818889574252596) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 7969822176946659196936) (lf 5436465223) (lf 5436465223)) (node (lf 3195139) (lf 7969903258232626429990) (lf 3195139) (lf 3195139))) (node (node (lf 2214731785) (lf 12885934144) (lf 2214731785) (lf 2214731785)) (node (lf 101716973740181) (lf 8486367067296275890234) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568553951382) (lf 7969732107153134878732) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3178801)) (node (node (lf 6862900449933387776138) (lf 7379562406379015110684) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911211163) (lf 8265096220299510841420) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008928926440472734) (lf 7969822183543728963604) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3277151)) (node (node (lf 125906229436579) (lf 1008918473160097832) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182403) (lf 5460866824533992112136) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407411962027) (lf 972878680487821344) (lf 131407411962027) (lf 131407411962027)) (lf 119856096297000)))) (node (node (node (node (lf 548875) (lf 102263910547514) (lf 548875) (lf 548875)) (node (lf 1035923583015338118) (lf 126452293746728) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964805) (lf 6272568599774962565128) (lf 48933166964805) (lf 48933166964805)) (node (lf 1076488969238724782) (lf 792723699068698660) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1155211) (lf 15301640232) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 1035926878395613236) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 8191327221019652587528) (lf 6107603027) (lf 6107603027)) (node (lf 3244303) (lf 855785088968278072) (lf 3244303) (lf 3244303))) (node (node (lf 10403111059) (lf 14228111444) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 1026922978078392378) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866687688) (lf 882782497476739084) (lf 123159866687688) (lf 123159866687688)) (lf 3277119)) (node (node (lf 4228128799) (lf 1026906485403975708) (lf 4228128799) (lf 4228128799)) (node (lf 106115691372719) (lf 8412724220483030745172) (lf 106115691372719) (lf 106115691372719)) (node (lf 15772459235) (lf 6789149499130388987926) (lf 15772459235) (lf 15772459235)) (lf 3162479))) (node (node (node (lf 1335443) (lf 112158239719431) (lf 1335443) (lf 1335443)) (node (lf 10920724719606218145800) (lf 900814491527741484) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 99739700883462732043010058) (lf 6493992579054663139336) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135255098540210) (lf 999889283538616356) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 7527046286980976582794) (lf 105565196386356) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11215908654132681310224) (lf 864791192066850870) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1531270608053633044) (lf 8781316788803793485836) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326235) (lf 8781623057767711047736) (lf 3326235) (lf 3326235))) (node (node (lf 954862087519248530) (lf 15301853284) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1515577) (lf 1008911877701107776) (lf 1515577) (lf 1515577)) (node (lf 120410684874907) (lf 8191048004439824875540) (lf 120410684874907) (lf 120410684874907)) (lf 3195211)) (node (node (lf 53330676293661) (lf 918833285130780712) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691389105) (lf 1008923972731666518) (lf 106115691389105) (lf 106115691389105)) (node (lf 125909316706469) (lf 84667764310042) (lf 125909316706469) (lf 125909316706469)) (lf 3506553))) (node (node (node (lf 11074084997) (lf 125352379449355) (lf 11074084997) (lf 11074084997)) (node (lf 8633913990596238000266) (lf 1035922480751755308) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388872717) (lf 7010528434717234380808) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735135) (lf 828753595599355942) (lf 8523735135) (lf 8523735135))) (node (node (lf 1695883) (lf 12214845494) (lf 1695883) (lf 1695883)) (node (lf 12148170899) (lf 1008906380545622070) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 765688905285763084) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326247) (lf 111056043720774) (lf 3326247) (lf 3326247))) (node (node (lf 963870386419851398) (lf 8412490002516081475612) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12416630964) (lf 963880279473832008) (lf 12416630964) (lf 12416630964)) (node (lf 69825498701911) (lf 738671707447132180) (lf 69825498701911) (lf 69825498701911)) (lf 3490133)) (node (node (lf 15235080355) (lf 102262634922024) (lf 15235080355) (lf 15235080355)) (node (lf 15235375299) (lf 8634112177562782056544) (lf 15235375299) (lf 15235375299)) (node (lf 1892581) (lf 828752495148040224) (lf 1892581) (lf 1892581)) (lf 1032203))) (node (node (node (lf 1122313) (lf 123155772080156) (lf 1122313) (lf 1122313)) (node (lf 792728653582860428) (lf 8486421107193269551156) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989323) (lf 855758701360300040) (lf 6375989323) (lf 6375989323)) (node (lf 3350935) (lf 7010591503803715354666) (lf 3350935) (lf 3350935))) (node (node (lf 5436088337) (lf 119860189937736) (lf 5436088337) (lf 5436088337)) (node (lf 101167217918100) (lf 7822338323837052616762) (lf 101167217918100) (lf 101167217918100)) (node (lf 66526426882133) (lf 6789149493632830849036) (lf 66526426882133) (lf 66526426882133)) (lf 3326257)) (node (node (lf 8043618172539877081226) (lf 8486403079600620503068) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104466155389082) (lf 963882478497087564) (lf 104466155389082) (lf 104466155389082)) (node (lf 6510338137) (lf 882786896194338836) (lf 6510338137) (lf 6510338137)) (lf 3375461)) (node (node (lf 125906229436549) (lf 1008922871206674472) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377247941) (lf 6124949611188743929864) (lf 125908377247941) (lf 125908377247941)) (node (lf 130857656139946) (lf 5369282592) (lf 130857656139946) (lf 130857656139946)) (lf 9329164328)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954868679756480523) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 6715425585324827770924) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166964745) (lf 7969669054559328321544) (lf 48933166964745) (lf 48933166964745)) (node (lf 974931) (lf 828752496758816804) (lf 974931) (lf 974931))) (node (node (lf 42334217805837) (lf 1032232) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 98964503199796) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 6051198665889813790732) (lf 14295916739) (lf 14295916739)) (node (lf 3195157) (lf 882806686732550200) (lf 3195157) (lf 3195157))) (node (node (lf 14161240211) (lf 14362280022) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 102263038083130) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 972854491232206860) (lf 52232909840411) (lf 52232909840411)) (lf 3547567)) (node (node (lf 6375596059) (lf 1053928083168247836) (lf 6375596059) (lf 6375596059)) (node (lf 7084410014100092207262) (lf 1026937271326900308) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15504007363) (lf 882787995034877974) (lf 15504007363) (lf 15504007363)) (lf 3309935))) (node (node (node (lf 1089541) (lf 116556286296075) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 918828890439909420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314784459) (lf 738665111048454152) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121147479) (lf 6494019617145101828134) (lf 8121147479) (lf 8121147479))) (node (node (lf 385035) (lf 126455917625396) (lf 385035) (lf 385035)) (node (lf 106114751766673) (lf 900819989488533558) (lf 106114751766673) (lf 106114751766673)) (node (lf 117112149942421) (lf 6125012663782550487052) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178785) (lf 104458973921342) (lf 3178785) (lf 3178785))) (node (node (lf 1237015) (lf 1032312) (lf 1237015) (lf 1237015)) (node (lf 35737953558569) (lf 1035933475868033088) (lf 35737953558569) (lf 35737953558569)) (node (lf 1794253) (lf 765693303332274196) (lf 1794253) (lf 1794253)) (lf 3490125)) (node (node (lf 10625756967207516225552) (lf 1053941275965161512) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115624272048) (lf 1053959968602800214) (lf 106115624272048) (lf 106115624272048)) (node (lf 61029808365639) (lf 8781388854094412939290) (lf 61029808365639) (lf 61029808365639)) (lf 3416479))) (node (node (node (lf 13221601413) (lf 128650914381835) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 7527091336166825705524) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495239061920055308) (lf 7231916385199915925512) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1040505) (lf 8191183122324250886182) (lf 1040505) (lf 1040505))) (node (node (lf 1695903) (lf 123157785346106) (lf 1695903) (lf 1695903)) (node (lf 12550824099) (lf 1035927978309894198) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 76970511826956) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195179) (lf 122052099571782) (lf 3195179) (lf 3195179))) (node (node (lf 50031738740763) (lf 810733702887145500) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576115755) (lf 981894678385999944) (lf 34638576115755) (lf 34638576115755)) (node (lf 105785658223678075989245982) (lf 6789149498030877360148) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3490135)) (node (node (lf 29140078370853) (lf 105561572507688) (lf 29140078370853) (lf 29140078370853)) (node (lf 55530505183301) (lf 1053965466563592288) (lf 55530505183301) (lf 55530505183301)) (node (lf 1925227) (lf 828753594659684384) (lf 1925227) (lf 1925227)) (lf 1026906486276390940))) (node (node (node (lf 79791760605864921497911300) (lf 10469965852) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96768634421388) (lf 954862085102796852) (lf 96768634421388) (lf 96768634421388)) (node (lf 7449862223) (lf 882780299124572168) (lf 7449862223) (lf 7449862223)) (node (lf 3227913) (lf 7969822198936891752496) (lf 3227913) (lf 3227913))) (node (node (lf 11879456905) (lf 13422755912) (lf 11879456905) (lf 11879456905)) (node (lf 34638441930791) (lf 918836587021303866) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287332425) (lf 7453250294686092181516) (lf 53332287332425) (lf 53332287332425)) (lf 3473717)) (node (node (lf 15944730714125) (lf 918820093944234012) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244535) (lf 1008918474770874444) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338081) (lf 909808493555925012) (lf 6510338081) (lf 6510338081)) (lf 3506533)) (node (node (lf 1026919682161262724) (lf 117655797940264) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7822338331541218279556) (lf 630578719320277000) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1957999) (lf 999917870841004064) (lf 1957999) (lf 1957999)) (lf 94567329153068)))) (node (node (node (node (lf 1335429) (lf 105562445381696) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 7379517379178834346028) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933703852041) (lf 765686706262507528) (lf 48933703852041) (lf 48933703852041)) (node (lf 679987) (lf 8191237164420267802660) (lf 679987) (lf 679987))) (node (node (lf 81000834017453136398098442) (lf 116559775957036) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040452263) (lf 8412553067204515938358) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 6789068428839538032652) (lf 14430134419) (lf 14430134419)) (node (lf 3277079) (lf 101160439038008) (lf 3277079) (lf 3277079))) (node (node (lf 10182836931262867980292) (lf 14630715482) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802505322647) (lf 900825487046672448) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558295504352788506) (lf 6125012668180596998164) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3342661)) (node (node (lf 10671579287) (lf 864785690750451752) (lf 10671579287) (lf 10671579287)) (node (lf 864796144030826654) (lf 1053958869091172436) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8634112179769926238370) (lf 8191327228716233981974) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391859))) (node (node (node (lf 4630585349) (lf 1053962168901124186) (lf 4630585349) (lf 4630585349)) (node (lf 102815948431523) (lf 963864886311043116) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634004080183119200394) (lf 6789149491433807593480) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8523800631) (lf 765703201487142950) (lf 8523800631) (lf 8523800631))) (node (node (lf 81605370723245044590002182) (lf 102266795671606) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 864788446912544912) (lf 954863184614424630) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295802005) (lf 7010456379322219577356) (lf 14295802005) (lf 14295802005)) (node (lf 3293473) (lf 972881979022901310) (lf 3293473) (lf 3293473))) (node (node (lf 10256777044239291965446) (lf 954848888546983964) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 66524816023605) (lf 8486421118188385828936) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843357) (lf 81368558338068) (lf 1843357) (lf 1843357)) (lf 3244369)) (node (node (lf 2885984291) (lf 864791188308672552) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 1008926171754922074) (lf 5033730115) (lf 5033730115)) (node (lf 16040911075) (lf 7010591495007622332442) (lf 16040911075) (lf 16040911075)) (lf 1138728))) (node (node (node (lf 7231862348606289805445) (lf 10469310492) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351106279510458404) (lf 837768494790950964) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13758931085) (lf 7010591485112017682440) (lf 13758931085) (lf 13758931085)) (node (lf 991297) (lf 7969876236634862157862) (lf 991297) (lf 991297))) (node (node (lf 1140957193) (lf 116561118134336) (lf 1140957193) (lf 1140957193)) (node (lf 1387139475112869908) (lf 7379562422871689527354) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1108007568621101266) (lf 6272631652368769122316) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3391789) (lf 999910174259544138) (lf 3391789) (lf 3391789))) (node (node (lf 102815008792731) (lf 8486322014807327686684) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414162721943142426) (lf 1035937873914544200) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1008928926708973774) (lf 7969786154746709934100) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3440987)) (node (node (lf 55528894341157) (lf 1053952271081603112) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 125352782266468) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1630363545429098538) (lf 882806686598234144) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 85771236130844))) (node (node (node (lf 109960357789828) (lf 12482723880) (lf 109960357789828) (lf 109960357789828)) (node (lf 4228259887) (lf 981883682867068980) (lf 4228259887) (lf 4228259887)) (node (lf 53331750395977) (lf 972852292208869384) (lf 53331750395977) (lf 53331750395977)) (node (lf 3178765) (lf 96762392526896) (lf 3178765) (lf 3178765))) (node (node (lf 1812111379) (lf 13691191372) (lf 1812111379) (lf 1812111379)) (node (lf 65425170161703) (lf 954865384040333370) (lf 65425170161703) (lf 65425170161703)) (node (lf 12691792317210438565960) (lf 7231952416195958210572) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3522871)) (node (node (lf 86322065875085) (lf 954848891365916700) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576148527) (lf 1035940072937799756) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321433) (lf 8191327227616722354196) (lf 15101321433) (lf 15101321433)) (lf 3424615)) (node (node (lf 56628003282983) (lf 119855223881768) (lf 56628003282983) (lf 56628003282983)) (node (lf 8412670172896167501956) (lf 666607513789169672) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13503584176538449985582) (lf 747687702794911780) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 1026920779927552054))))))
set_option maxRecDepth 524288 in
private def p29343 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c03d466f8cde0272041c05101051a3e03080bf00c21a3c3d2869d1ef940a61d481b0a04f1714107502581163eba7b9c7210ce51a2e05f8f730d1519b6030808d0cda40127f8c0611fe1408e2618568a0431e7c3be501f8e7615cc2434fd19fa206da7fdc3c11ff53e367c680be9ea30a0c7a8501d8e461cbe3da872ea037024c14780da8883025422050198576036a2abc6550aad405e03090169f1f02fc7c7813c8e4b02fc345868f0f661e943398725202f01d40048402888b0254222501580da0a4406d501388361202808cfb3036d40360ca80892019259e1d48966a01f0bf4350500d820a0bf47d75003a0061112805c44709051a4e05f869320131dac3cb86009fe3087c7f8500588ca01841e09004a00f0184802c41508093fc67f88f50a003400405f46ed8ed61bb41575003804e036a800c68f1f6201da34ac695017d0e1e32a83869fff12f42884ffd80c204f27fdc5d9086513962ba84e49ff33ec439f466b80c219aa7fbc68b017d3fd612982aa9fe709341024ff19e1e0aba3cfc7b70f3e18824dec37913793fbe2b584869fdb018410d803d00e53fae15c83b49fd33ec43754f4d9e9a01e27ccc0e7043e09f43504f6587520aba366c575090d1a8603086a10ed61b341018011000e3d92350c0610cf61a847cc4f8d9f1a081a7f3c65507091c3e3ca870e9ed702fc7b581b69fcb094c15f4f6f802e02fc7b786668db71dac36d4f7581263dd234bc5750d2d3f8e03581a709ae052a38ec7a50e393f860e282729fbf041c7aa472b8e2a1caa7eec65712e53d067a08fc28cdf19bc05f4fdb838a07c2346c68d017d3dc61ac80bf1ee2056234bc46909cb02fc24384e50d15047e01d806101ce05cc03a8697023d3f667d981b09eff070c7bf4fd79f621a0a11ac35904693d160368f449fab0a4c1ce4fd3811608d2382c7b70e0904ee03080e7031a06c409d8fd19f221aea7e7c5cf03ed3f160348fc49f4b1d1438a868884db023c07a826d1f493eb61bc8fac9f9b0a4410646d38f361b4a7dfcfbf17c93f2e06280d11f2d3d161488f44950b1964542475d8f6e1d727e4c693017d1d263db87489f8f0b1416f4fc581ee3e5a7e1c2c505b93f0632b8a929f7f19745eb4fbd8cbe2f9234bc6970f6a19d27ddc1551f593ee64a9865712a13d5603581a51ea93ede17581f09f5b0b147d646d7817e3dbc36b46d58f661b5278bc04f1e2d3ed60e085b904111b263d286c89f671aec7d8c7a50ced3de6032821f1ef13ebe03180bf1f1e05027d6c2dd0e060d6a7d5c0d707412cee59c865716751a063da86809f531b9c1554fa78b4a3d663108f590edd3e9602a80a89f3b1ed436b4f8d9f1a1b227c2c0651f391b160c58175017e026c337c68b0f6619fa336c72b017e19bc34a46658d8a1b34332866d0ce61ca47c24fa38d1e02fa335c0bf0d161a3c332866b0ce61c947c2cf8500ed3e863d287249f3f1b343b587289f3b07041024f8b80c63e2a7cdc1051f153e66039800502753e5e026807a9f2b018c09d4f939f1e02fa7c5cf8b017d3e463d2869c9f1f1a747c6c7a50d1d3e2e3488f0902753e2605f8693055a3e1e33686ec9f0b0024202469b8f661a6a7c1c063007a039c7c0c0731e9b02fc7a686729eff0a74036830904191aae3ca86aa9413077c5044f7d841a0bd409d4f619ec21b127bdc19302753de601d80729eef1ecc36246a78f6a1a9a7bac1c504a13dce332873b09051c863d987209ee31a9c7b7c7b50d193db635b81b29ed73d3435b416b812205aa7b4c0c5057d3d9e079807a8d97041c0a4469f8d3e1e543654f65827601cc7b1c69b1ec31ecc3394f5f8362047c7aec6b91eb71ed434b4f598f721e720fdc09303f53c0e04a8f029eaf19b436647858f6e1e127aac30b0291093636680bf0cda1a4a0fdc299049907ce0f9801f03f53d4e211807e82df02440b74f518382080a0b7c10f02dd3d3e15486e7817e1b9c7a6c7b30d153d2e4d58f498cae26b27a3c06d053a3d160e1820c80ff01a403f4f3b80da0a740e1820e9463195c51846ff804200cc0f8439b812205ba1ccc39b01aa0e62338c6710dfd1c0e79d87029e8707340e7862e9e831ea4379c7b70de51346320840109a13cfe16482ee9e7b3c1401a4f3b8f721bc279cc48f09591e863d086208e971eac3a54f378a360d6c79ac7630eda1c1a799c7470eb71ee43ad4f318c9a1d6c3dc87a68ebf18843af87ab0f411d4e26887470f721d4a797c36d06de0b5c12546f58f561bd2796c2bd056a036a795c61107693ca60e9829b04953c9e14c82489e4b0a5c1254f23891a12aa790c01d00620fda688cd1104b639f278fc1c7038a0dc278ec36d06e23c6e04981c50532092a78cc06901ee01ea78bc069084e01fa78ac10702553c4e095802f03ed3c461558f0f8d8a1ecc3734f0d818a03242b2470b8f661c2a785c7271e131e5434f4f0785960bb2069c0cf01a600d2782c1c7039218ba781c47908893c0623e80da9dff04342524efd88ca121277dc06900f53be6083812c9def01a407b807c9deb01a4212807c8ac71c84272c7b30e751386272862509c1157e2b180d70abd3bce24e849f0c5a0bb4778c1ef03ce00d2777c29b04993bb60e582488bc310b42f047718f6e1dc2775c42d0a3d126608b8168892f125c24c80349dd3072c14b82149dcf152c772c4910a31) (ReplayFast.packedGroup 6 0xe4225809aa1f7105420350f98a2e10ba87bc059026143d6355868501353ff60238ffca1e7024c14c80daa1e303f40828c929f1f018c7c750ef80ba00d2876c6470c5d43ae15b80a304e543a613d81bf04aa08da873c19f021e05427c9c18d1f2604fa1cbc1a106ce0a641cb50e586ce3c9a871c38905a20daa870c2930741437e2c285a4a1bb1dec3b74fa78ee2169209ac5851f4d04be09a801d025d436e14c839e87ff1dcc3c343f587ea00841ff50d980ae116c1e383f6a1af1bec16e50d58c5616ca869c76121a31cd422a50cf85960dc2866c7490ee2168c30d84aaa19707ac17850c985960bc2863c64909cd43163248326a187125426043ef87de16ca860c24306e142fe2c785eca17b0a641ce50bb8b26164401a5019856640620bdc11d02f542e612185eea16f090c1b550b58572184a859c2c506bd42c60e2824aa15f023404590ad8b0e178a855c48f0a3d1ac622987350d6142a603287291f423d5c7d1800d0409429e04684710ed9429600e81f0a04340842de50a380ae02aa850c405213f3dcc03b509d84fe0ea41c1509b8b2a17b284cc27f07523f243888382a12f00fc2088405212b3dcc03a5093809602aa848c19f021e059a093c05d03ea07cc019812707f9413604c904d0365423e08a82cb02cd423607b8ef580a23bd2845c19f029140f62d8853507f93b7e027842700f93b462ce903c9d9f3b4423484731d9d3b4676f84671da142262cf862ea10f1cac2014f7181160a147b846d781160a141ac86d69fdb0a4c15f4f61837a3fb47b08202a10b18442f8508385920bb2840c2f520ff0d541d0507d88d21db283dc029029141e603581a501b541de01c841b089e01d47ebcfd7013541d620f807520e719f43a28486a0e3069c0a4506f889e120a836cf5520d7007477d506980363bea833c1a505260ebc1858396a0cb0a5415f5063850e3e8a830c39f20bf0b441b8505d84ea0afa82dc38d01b53c060d48f00a0b304b409a810b05d9415e2bd8480a0ab0ef420150538c0e036a828c4c30295413e38a85fca09b1a0435c4f0185423c02825c58f0be541262d6862ea08f113c04d50458af606ca821c0c7018a0e72806c76d0d2a19cc395900ca08316b40fa50139e0a07d2806c0770012100a803c4cf02813db63b68f6c9ffb12a40904ffb898615827fbcfb100ed12163b684849fe70ef42024ff18e7612027dbc2a1073d1d5e3ab862082b304140c586830cfe1a147c886a50d7a3e540ac81b105ea0d541d183969f2f3e5c33d4fb587960f243174f7b80e63d8c7bd4f9f809a3bea195c32b02953e660278efa9f2f3e1c155432b8c920c92191c3230c4e0caa7c6c2071f073e7c202468f80da1a3a337c0870cdd3d960328ff29e2701947c646c581c21b12336c46d0cd91ee613e8ff08ccb019c33247b7831a3e0a11ac08b04691ed607590128d9b11a436647b384fe3d923d5c08d1ff5155e23b85568f4b0a2480647a380ce3ed208fc0ff023d1e8602c8f128f3b06347fe479b831a3e623ccc467200d1e5e02c8fb680ef018403b407380c201ca03ac06100e901e6030807882b302240ac420380ca080a04ec087013908de045823682b702240ad415d81120572202c06708090266043809888630234218440380ce100a204c0670811101e033840684130194104420580ca0812103c065040d05060318140827b018c09e413f80c604fa217c08d085d026e043809a813f021c04f4239811608e2219c08d08651e560358f968f1f1eac3d0477f8f561dfa3b9c7ab0ee51b7e3db86de802f1e9400b46c38f4a1b0a34cc7a50d311db63d98ff68cc71ecc331472d8f661e3a38bc7b30e591c2638b87088df71c5c37d46e58e2e1b9235ac7170d691d8e3b687628eaf1db43ab474f8eda1d3a39bc76d0e6d1ace3b686b28f131e6c3c447358f361cd23bac79b0ee919a63dc86688f071ee43c1477b8f721dea38ac7150f311d1638a87448e3f1c5438f476b8ed61e5a3b3c7950ecd1d663ca87588e031e5438046bd8f2a1af2333c7b50ccd1c6e3da871a8c431e8c31046698f3a188200bc669002d199e33380168cc7198c00b503f86b2065414283829fb301840c580e9043e00ec0b98fd89ea301947a84f7b820a018c7bd4fcd831640fa7bcc06d1f993ca60498f289e4b024c7924f2781263c9a21ec095087902c604780b0815b023c056420d80da083221fc095087d110e04a8442842b01b410a421180da0842107c06d041d084e036821284a3024c128424981260922125c09304953bb60498eec849f024c127414980d605220a7c06b029d05460358150810301a404040ab811e02aa054c08f015102be04780ae829b01ac0a6414b80d6052a03ec06900f91266048849882d302440b441678122059a0b6c09102d93bde0278ef69dd301b477443ad83160eb47bc4fd99fb201ca365c06b0d9540fe04480ff02e6056281ec59b00693de607481731fb23de233bc6770f4a1bac157503b8dee1b863cd86e0a07309fc07683a90551121639d8484a06f09fc156470d9f221c32388c76b0e2140d617c86a08e671c5439946a58f661a92819c03107f940c60e1829f204f01b4813502f838607d236bc6d704713bbe0498eeea05b0a6c307469180d2013c03e40bf8d2202fa7b3c04b00d23d9a815c04f1e313df622580e50d891a7607b807b804a)) (q (ReplayFast.packedGroup 6 0x25560e58f24929f0a2417b8f128a5f045c297839a929737fc10f8e0e927711e48074939927224ec4a581dd129d24ee0eb81db12a924e649c894303be24ea8b5c09500d60c8418c8f430c5e0f3c01a5169834a0e7a8b3c24304e1459631186291e86458e148820ea2c309a402b80a89edf022408281931edd457e07b909c9ce316e4738514f82f2453a8aec40d1915456e24784aa9bd706f46f551598a5a05a28abc1f10b653f4e7e986db2231455617a8396998f05e40b98cc6a2a7066c8a8c4cf0279453e12d80989c1f086c707514d82f2038404d514b8a821442611cc23184e10346124c15881a3052620cc4318821034623479b85fa1e6a8a4c64509cd451e12d809ca28b16c41784d658ea21bec1714c019802358c20a8d64a28718b431384e6a28303a410f827d0eda3e3c339800500e53aa620a8ea8a27f107c74f513d83823d9289dc2e322731f4c2d44f8585063e127b0c21b1ec137ae10b90689bd337a420a8deaa26f1c9c7d08f091f46002c09e51358c52188c271500f8a5a1592362c0890d891f36144900e8f931f2432b87cca2671bcc1714dad831a368a66bc4111d35330e6618dad02ee335a661c17902e6330a889c69b1f292ffe1e0842e97fb064c8894beb97d22ffc5f3817517f92fa65f48beb02ee30625f4c17902e62fa2898cd6b18c5428600a80072141425e2c285a289a312342684e9785720ee26b5c41508363a5a602c415083635aa601cc05081a300a723c3bd212d37fe6ff82251c8d44be3e985a2a25b085c10d8c5c9093212486f512b858607742c290df0c863d620a0c2090d3e0502894c267057d449e15c81f09c1b087c10d8e0ca247435417650d78c821d5c268509d884e0202842cefb003e083280bc6790e4e105480b507b831e4272834c27d1ec9413e3328204a06709447fbc2d106d93df61de840f08053d4e0de8e718516081271fc543025538f62408ff70e7d360e0258d829c7701447a94e378e3a1cc2703c0c9018e183a702c45b1bf30f1c21e452b8a560e6a6eacf430419373628b815c870f067414683869b7312746d9c3cf0c5d3636085801f059a04aa6c4c2830411360e079807c8dbb08dc82786dc8ec31e243b04d398f061bc2691c6fb0f62193245ac8b510e204744834d1b80da083c01580da99db226c04b886299c7125466fc6490c5d333e026807e9963161c2d146178c2e18648914c4f8e6e1dda626c58f047a17ba616c2cf02460bc260fc01d2065306e02b80b0981f38e472885d91cb12fc62c388538b4a212686b8778907f023c04981eb04e920f60ed85a8907708048104803805608323ffc085019a032c1d083b28fcf195c41d47e587b61886310874f09551f6669c8d2302ea327a042c7cb010a1f4432b87f68faf16943e9c7750ded1f460478093057209ca3cbc2c305bd02163e580850f2d1ef632284e28f2f195c4074471812e10b467141d99a6605d464b40858f9641ec04780930122449c3ec87d7010a1f446678e710a6a15043f387e502aa025c65c40858056094c0428797199e1ef2042c085019a00ac10680c10036024c6fc81d91c0a087c3ff8c2c83b302440498db3019a00ac10683af19bd0216066802b041a0254047808501260764401883d0fa6363461d8e3d19da018c1128e370c220ebc7218e3b1baa38fc238828d1ef91f4e0478093043631346078bf1075e313c60f82fd02ea1f4a41ec0c120d1200e060801b012602446dc821b18361ffe2e9807c8fdf0a8c30947d784a600ac00d81f50fb241ec3e59127019a032c04987ef0fae195c1d0885303b6381a3ebc2530056006c0fa80cd041a0304049809106ea200c0ed87d70ffe3bec41f883d02aa346c6dc483f8a6a39c46674803819a00ac10680930122337c6d947ef8cae1fba3ecd07b0f96449c066802b041a025404982331b060ebc84288030fb220fc6588e710a762122658c08f012232c46694d83819a032c69bc3a1076920fe41f85331091313610d82171899337e6c48cdf0fa534860ed8d24999f024c6908ccf02ea05dc69b4ccf9a42023c0498c9b02e6333a66fc08f0126337c0ba8dcc9977023c049809102aa025c6c18cbb04aa32e241fc83f0fb1449e29f87c78cba1f1a3d7c74f0f5e19326c4ce071b120bf46fc4e718052006c0964d93846610b47388d9305fa38f2892c587046610b42f15123895a36d616f8da98df61d426c1c08f0126024465a8db304ae36d26c0c4911dd5346e17e8c0b0436360a658cda905fa346c6c08179196141ee065907a9097212c32c885ca24316fc3174da9811e02446d18d1f02f232da6d2c7750b4534ee0ed90de9a43023c0498091197236940bc8d209a4b161c2d2483f82aa20fa424c65d1091334e0478091197f32fc8908d3b02ee334a37ec7050df932fe65f8da8998b05e40b98cc4997f34940bc8cbea24305cc0ba8ca0a23f05dc66d4f63852e072c10749f19ec63e524f2c291222d276e4f889e507ae276a88ec1d103a618ba88dc62f03a60dc288cc08b04f63f2288bc1c3041d44562dc8406a22704147c75111887e14dc222510f811a11bc3b64d098892113c684510d81ea09a4056510b83420d9c0b35109851e099c883c1c5049144165a48657168d440e2c385a6a1e743cc06d809106e144062258449194543fe3a58786a12b4254201509f88ce105484f8406a1fb) (ReplayFast.packedGroup 6 0x25d43c68ba10a6619645c8478d846210ac4c390ad0f1a1b942998a1903be098c04b8b6d0cb22d9a50cca3d0cb228e24c3cb990cb214cc5c749758aee29e432c853314e9211e32b8ba08ee7195c53c45778f1e467c0e98231085615dc29c8773132e14cc32c89868ee714e42998847215a1e1c3b98975127236c24bac9790cb225d2423c98f0cb2261237ac657132d15e632e91bc8aef484c3c7919f03a646848d19199046210ac0b88133143204742bc85330a4e15dc90b884707b61bd432c8a4503be025c8cb46f594a61bd404b90d10ded211e5ba865917051bd6529884715b515e608e8231085614cc29392170aee42b43c3878b0dea1dcc3a58737150a0f6c6d88451096207740ef8579134d2a1653686591572211c5194a6d946e2af4423c1df05860b82358cb770cb22e122bbc095085629b42bb8659108e290c04b8cad0ca6193c6508caf07160e3423d80da8aef48545268097195a15dc2b986b102f92a0e5ef8659179529b65b9865916f9286650c8a950a662a1250cc42b0a662a0c856878b0e6e29b41ed8455012e287432c8a1894db29cc32c8a6c95072a3432c8a82a42f0b441c4836ca42b14cc5e652138f1e4664909843f0066092c14791b0a4270364908c2bf23b1467e0178031233d483e39b845483a746840e9803322af0f3c1e3915683a710fc06981d3038a48362d985d307ed3f3e02a80aa8f1f14dc3c785391f9e14cc597520b9aea29f632f8a7ca4131ddc3bc86fb0e9e48241704fcf857247641388273087e015401980ab018e42d47e7860ea413187c25752079b62313c22a478f8f1e481629991bfa37e196432e8ba2a38719645ea478f8f1e14cc59782b923b2470a901c33313a94806258857908a11e3e3c791e3a3c62f9432c853317a9478e32e86570a662f5a3c7c5330f1d35d64cc8d738cb625a26a3cb210cb62e122d1c6570cbe2c8c2d18b348f1f08fc11d85370a722cbc15c91d9087e00c401081331a8e2a1c3c7811d1ad3266432c89888f1f10fc1e38b2f046210ac9008bcb16ee2f642c390ad07b61e1c6b986530c9e35a46ba8363205a0d9c8f18acd058618fc3c7848d175a19146dc52018cb22f7c5c290ad07b61e1c6b9874b0ade12c2543ca970cb22a1a6a3c23f047608c4215865d0cae2a244c58bcd023a42b43c386f50a4e47448f18ace9a6334c46a38175195d47f60ee90de8b470f6c2d151ada35a47f47de506182d241828ffc2d1072a0daa8fec2b908ba09ca8fdc37123f30dac0d08168a3ef0a8430951ad8a6e46b2330c6610cb220828fac6450b99271619a8341138947ae00e802102d2035c22251db9e6a0d7a8d6d1ad1f7a47ac85a4b25a3b6196c59251db964e197c5d151ada3b63ef629e8b2e96772cec32d8fbc965f2cbc598c65d0cbe195c5984b2f965e196c3308bd8965f2cf432c8b2e94c7298c32f91ac94c72a5c32d8a62a3e700840fb51f1805e0e6a8f7c74f0eed47ae23d829b23d547b63b0851ea3d709440198444a3d30c9c8f3c19f021e05a28f2c7a90de61d2416f861f0959478e1c490329acb359425645bb8f0e1d2c3bf84af095a103c2dd51e19df610a28efc11d10f13bfe77f862ea3ab00d416c8f33893e18ba545c48f21563ccc25545a38b0e47542d14a7d8cae25aa52dc49f028a431a4dac9b514fa2a345458a5b091e162431d85f910754776078868aa3b70ae48ec84450042117413b82b9047e470c0fb51d988f6184a8ebc2b704ed1c0e85987031f8547561ff85e2a3a707142d951d1866a1e5a8e7c1ed0b653f067e08a949f27018c7c951cd87fe16928e5c335068221f28e4cd6509612c9632b8b2494ef29e432b8a76a38f072c14b8250a38b042409944eb89ee13ac47651c38c260a6c2e7860ea38313cc48151bf9726195c5ca51bd8cae262a8ddc657151146e630f82dea36f22ec8dac657117946ce12891b18536184a8d7c6330c7229728d6c65714c938f60758e3ca07b017481e504d81c241327b8c1951ee11b5e0ca86d6a2ef03ac8bb514f81da453a80bc0eb202d40d61109034a35703c415751a981ce06ca84fc0eb213d19b6075866c8f7303a43dc51478086451a706c2211c1937360cb8dcca22b11d488a504781ca411a83bc0e520ed08d614282348d9b03bc36647b381da1eca3d5c46d0f55155e0ce85568f470a1c3d15189839a46228b8c05d22e1383e2328e0e9277068c49d51a7834645628b0c0f522c14536020914c9f6f06a47db508b821e422a836c0f720d94696165836a8a57068c29551658b824592794c5e71e513bb614b8eeca347466405691a1803e00848cfc24b01b210fa8cec5b9209d466e044808b2165466606380c9049600cc21f519784c6115439cc6e50e7146560ef8262a327070c10651918522084a8c7c1db045a437c3b886d0a31b00bc00e81f68e4b1c94001800f2129462e2a083f8a3130c141085187838608428c2c2cb06d940e612a9038a09f42848275183837a0864101518188fa15960d485649b1307046c4511f80b204ca6d8c3db2205331e663911f1b6145fe32086370c7a2f8a8bec37104ce3c728bdc8dd067e22c28bcc3db07b22762295c1170a5545de20f857b090d45d60de82890405424e0799092a2e7013477c517184ce45be2d8916d838a07d2807c59900693c9646788bd066a24da707c3bf089210ba6ffc3710741))) (q (q (ReplayFast.packedGroup 6 0x15040be4a858c560daa53bc53502f928ae32b8958908f2c8c04b8a2a8eff191431745158fae0b8a16fc7870efe16f20bec2df02fa2e7c0be82df108d05f616f817d150a145432786f08eb71d6c12546f18882110c23d90b51431145616f85150c9f14f48df4515950a0b7c0be844108860364064847b006600c401090b503f2092c0568a770a2a2e8c5cb8b6b1476077c8df853f12fa025c674864f19d5145623d90e314ee032485a80ad03f2035c32b91bf171a2e645b68a3d158214fc2c381df05860cd431c816912fe0b7404b86f1196a33a428a8668950b0b7c59249878a7e261a521c3db16e9265e2468ba6930f05a41b8493987aa2a2a3a8cbdf0adf19745e642df8ade0b7c3a889390cae14fc4ca49398a7e265a3adc59323a51d4616f8746879f0ccc16e42df8ade05f416f83cf1432110c29e854515290f3e0be83cf0ea20ae459742df8ade05f44c38a430a7a290c04a84410886036406b91d9006600c401083c7049607e416f875b150a2a1c871853f127225844bb8981131a36c4161863f091e161c7ac4a87950a14fc6b94a858a7e26623adc6570eb614fc0b4893912f2263c4a48f2f07b60d041d78e1485bf14fc16f895894872a542a28a4294eb2d9432c8b589487288c59784410886036423d803300420f1c0fc824b21c6290c22986b115060f6c0ef8e1b1c42387c536c5730c9e2f62521c6570cba2f345df8a07159e29245bc858707b6123c41e82c30c723d62511c78d150d261e2b7875105722cbc3adc53f24151d460be91d9235a11021e7c53f0a7a110422180d901ae11ec8ec8031079e0f1c85a8b7d04ce16ca2ddc05d07f5168e1ed90cc8adf05f42b785a30b762864221853d0e8f3efc32b91c28b7705f42b785a302e23f0408e87470cae19645288bdb17aa14f422084430b762e023a3c56f02fa168c7e0811d02e22f745298be50cba2f5c29e844108862e0c2ddc0c9006200841e383db012e02bc0998ca28b4705f48d6844108f642d459d856f82fa10ac4c3811d0b46288c521853d0ade286422291d90b9e0a8c2e984530e8e19645e88bbd16b216242fc863b12f6123c2dd4747978e2f6450a8b65091e075c27b84ad0e9a1d1c3a886e10eb61bec12f90ab05c208c45c7456f9486288c29e85a3130e15bc215865908a62a0c0ef8b7507b22d642c385d117a22a3c2d2456f82fa290c511853d0b46261c08e842b178e114c5418bd903be161c2d2848f0ede1ddc3ad874f0a3215bc2564a439446168c4c3811d02e205f422084430192035c23d8031004202bc0b481331a6224dc3278d45195a05d46974a338192036415f4a238b46261c0b8817d235a110422180d901ae11ec8ec8031079e0f1c85a8b7d04ce16cc519865b1a8e27545118b329467351c50a8bdf14470f6c0ee8b748b47261c08e817d0cae19742d18a231f7a14f45248bbf091e28cc2e98a0716b6075c1a084fb1ac928ce32e8657149210ac5e6858703be290c5e68a4903be2dd41ec8b5b023a05c451985d121c6485c7b18bd323d647140f98d491aaa16e46a74a238cbe195c08e81710856110422180d9019200cc0188021143202bc0fc824b026629d45368097150a325c0eb8a0a8b4705c40be842b235a110422180d901ae11ec8ec8031079e0f1c85a8b7d0462099c2d985a2936b0b441b891ff02d1261e8da89870a7a2a1a4c3d1b502e205f4220844301b2032406b847b006600c401083cf02d202ac5c88a19049607e44c3921706e2083416086270b9a26d45388a1b1372288c04b81db19d52e4685a8a62971f054c160837096fb05a4830836e96ef36d42584b75823a48248814b678462438a56dc3db196126b60ee89ac959b0b0c16e4ab98c8e0ca20bec53702f92a562bc8d68951f1dbc3c1897a948f196c49b4a45867a2852521c5f7239a1772519c587023a1f5c8e882e306822722511ca970bf22a3a2d3c455189e169a0bec17d2409288615189898bee184a429c05501611e3e19a885282fb14e40be89890f1e26624c4c6570cba14cc4c5478f8cb214cc4c446b385860cd416e42df8cae255a0bec17d23c5074e1e68db282fb05c40e9878f148a04740be8a19087e032423d80af0b9e261c8ec90e30ba64644299852706de0ebc16f86b108a6025c3598659159a2f4450285f9040233d2359cb6515ba28545ec84f707aa075c19991c888a7295432c8a4685bf197432b8acf140e29245bc8bd3066a080404b8cee82fb29140e9878f08562a54510817d0cb214cc16f8097150a2f2a16fc65916ed05f6510842b0f1e074c5228a95023a14cc293837105820b445c28097150a2f345698a2305be1bdc37c87350d66114c2be817c94470ccc5054a2188561e3c0e98a45023a28cc299852706e20b041688a230cb2290c5108ab905be1bdc3ba8db103ba269a55cc333134d288e5268a4914460f6c55c82df0dee1be439a874f24012ae619989ac946f06347c74a33946e19642998a32952b047432e865f0cae29d45368097242a2a160ef83db240d29b65918b7d21c6161c0ef87d714d929d632b865f023a28ac5268a3721c6161c1ed8a23225e4742522ca450a662a1a522c65d0cae14cc5444a19806600848ab498781b20324908497b8b1217e42ee4975812e11523c6c65d237515de32b8a8c83a715dc0e9853912fe1964299897a83a715dc3c7919f03a6) (ReplayFast.packedGroup 6 0x48ee14782950bdd48e61478248a46f014403f5235833e052a919ce7519fa096c7094f6981aa3da2832ce0720c944be29f912ea08f011482352318cae486a917c2cb05dd48b62c786110bdd42960d0839a9d0b00bc8524e679cce321410f8e84a4570f1c01a52298cb2249a913c3c723b210f290dd21b11792e5e5cb88b2a44b110c2c883c70b65488e00f8033241948862ff87150e25487e09e800b0ed937b607e813c9b8b0ae413b48d591ae13e446a4d719bda397c63c8e7d1ae23f646e24ecf88de3b3a90ec65d1251486e1a08896a4330ae413883b5242b0a6412848af89ee195c45742378bb208da909c3cd087948461948325034a052a6b4ce7323d635a2807c0c5201d48262478620a40f0a7410752058542183a8f7d1ef14a92ff62678bfca4072c5c1bb8adc9cff163c85f85f3038a478a739c2c919bd1ee66478e731d121ee47354e7b8686225a195c32b06452a1e62d8e7b082239fa4cbca87132e2e2a645d1d908812abe2dc8a0c88ff2784502847f13d52a8e32391c90c5d2a665518aae93af0de454c49cb807601d24e4c9c913a20ddc4eb49bf83ae1c0a4dec9cb137a26fa62ac24f23c642fa618cc55186238346fe4c4f9916313a900c1d71f8547fe19481130c5d27fe4fa915b13fd2a4e52f8233152547be5f28233162d47ae3248f32a3c717cc3048248a3a70d4417651d1859a0b3c01a51c985a647228e6ce070c2533ae26c84d50c5d0cf619f8657067931566758c54a3930b5401a49cb86fa0e044e55169853e083a8a0c065228143662a190d895d308047254aaf95d20e045574ba78a9e2e9a73bc2f305e20b241a84de7985a0bc4166803496232c542fc8b1099d7089410b8c3e89fb192424f82d50c5d13de27b8de709f9291657f8fc314f10cfe473833f148a2a5a19fc33f19d52a761bc837d153913de5b28ba309ee2f626f3c4fb09f22d6a6e1c37711b52446488891b0aa6244a6b3c9210a96246262ace451c1a3152392c0670e4933d6325862e8263016c1fb813105923ed219ec8bb067a2392570c8e5119a0cdc44a433986720d0c43e4aa795c20e045534aa386fa0de45514bb582160434317463d8c6618f236bc1c10dad141e2ad814709cd0eb61a98cf4830718d45da40278a7215148e4858f048617bc2f9847b012a10f401383c7079a16cc0f591cd0a7e173c2e986110c120d34198918704e6150c0508183030a360c1b8836f0c4e3c048b484e70a0e13ac73b8c671bce39546e183ad1acd4736013824305a247fc1b5839321e618440508272a39314e42a282430b1e17cc2f7847b012a10f401382432392416c1b7815f01b60ac40c18272a0b70e2c82d51c981420adc13951c3a3862432481c4fb1205470e47b84ed122d46f685891a49b3344e416e4d978cae233a608cd99182210546cb51bb89c641c426f51ad818e03141cf51a38cae468632f88e6a33f34bc326519985260e7a8cbc7a90c9945ee5b2865b16391d9e3b3915a9a23344470e463d8c7a18fc56251578e5e1cf2807c0c90ad13bae1eb883c950f123c2488b888ec31d84775491589e6245230fc61f150d177679683b88a3b17743b0851c8b2f19143178597201d44be868911b8cae436e86d8928a20701741fc90ed806607d2522ca451679436e32e90d1924e196449b50cd893a165c3bf50ad9f4a12027e9c27b1fa5418607882811f51400e27789129f8336a425749ad83be26b23b3d1ef2205155605f87670aa93efe04a9002935b26b450e4fbd8b0a1e7a488c54d0a9e24427cdc5870bbd3d6e88d878e9eb308042de4ed788f21582765d0ab1c371d842ee4e1580661292658c4af23de32c2228c42d08a136d60ef8acc9b670f6c8ad91ef0b511ac65df86570d612d160198b449b6312343104d738192159a6b4c49d1de1359623c84409a9f12743174d499eb61c8a1e7c2c303ae0f3a6a2c9551a630c241b54bd586e2436c1b64bd1885a25ea5cac479087d2e4e0e28bcc8f5f0f543d7915a9723007c01983f6927310b449c4b878b1a43b227ecb9509fa2d225acd17b11ed22be49388f709ee243219ec33d11290cc619888ad115e0ce445d4b45805e12945c844eb968a13ac645890c968b2d145e88b58968b2e1c5c984f516892f4627784fb16992eb647c865711ed0cc65e8833117a92d665ac84ed175934be31986390c6a2b5a67ac14b064533ae5328343137533a61b6836f01262f72672c09101260dba645c4f309fa23b2627c8f109ea244a5efc0c90ac12f7616b82d900690cc619f833111992f569018aae97a30cd419f88c0979b0a3c1254bcb82423d740d94b97866a232a5c8c2d70b2618ba5c7c0631f352a1e0eb82dc94ef3c140f84a6d878e110a0fcc053015105f60be853b03f11d467658ed70822322a0fcc74702fa14ec5118a77150e110423d81f9216a2cba0fcc17d0a8607e2358cbbd0cb22f1a0fcca77150e110c0108a19006607e422080c9015a11ec3a88a830d622a54229809703be33a46758a6d19c92dd632385990c5d2dae2a9854d17591d463a8817d0a76288a547c6290c4a2a3a4dac2d1136a04241b8478f86e20db414c824a8ea329dc0be8b6b0a76150c2a086f1088211ec85a844300660364125803101ae05a490b83710582195c32e875114922b3c2c381df0f1d2dae0be8b338a762cba547c20b0b992a2e06b8168950f)) (q (ReplayFast.packedGroup 6 0x124428c5223a20235ba6bdd2231af611346545223889e112465341cf8066073c91183fca0df119c837531d8b9a175298dc18d099204fa98cc4670af6104c243531781fa3e2a98ac65d14014c4e02e83fca623014c099530f85ea1e8a986c05b02654a2e224928aa0eb03ac83a530b9f4a120a984cf6313ca09d2983cf8f226e4c160098402a6070dc40d0836a9183068c291816a917f22fc46051dfa3be22f2980c62b0bce37fa82fc11502cd275e1be89d69e6f2b0457f8377164d2c165828ac706ee2caa70dc1551e6d368632d88dc9a6703dc040452188b2148495a4d2d892a1dfa694c48d09de12b268ec233012a023c0498091012e33dc65c842d02aa2022663ccc71a593336047809304e9332e00d802b03ed1fde32b87f68a3310b470d851888af025c22b41d983b23472661cccb1b4205dc6994cbb8126024482f484582ee333241accc31a51203e29985668fef203c42288350fee32ec3ef4c4b812a024c2f94c3b9876176462552ff82ea06ca97ec4bd07f54bee7d084049b571cac6d550cf8126024486752f9893614c2825c58f0062090c16c90b920960dc423d816508794bde04980952095473e1f991cea5eb090c8b392f384ea4bc607a80aaa5df3c1c917805925b94bb67b191650bdd4bae32b8a68a5d340ac1dc52e7948e239252cc65d14b14b9632e888ca5c701740fb47818cae27d2338c6710f014b8632b897ea5bf195c47c4f739ee649c28bac65b11c93c461448f1122e949ae12190e28e331c8438c51ed81d649620efc8bb03be24b26b3c65b17712446023926a8dcf24446b389288bc303c4373451d8a3a10b42f0861b23d91476216851ca5bb090c12381f49eb3190c7ac52db83ba0ccc1618bf0a5b3173496b83150c5d4b5e14e8dd4a5ab0f3429484449c4730dc20b8e22a5a7014c05851eba3d600d284dc47d08f2426a67cc1a319f14b4624d9212860308041638300a59f39dc1a952cd81d203b40788c26981b064c0c58c0c9c534b34714846b1c454b3623384751c614b2e2ba81b4a4570184074827b017d3fa695582251fd12f2e07e818d179538de299853f02d1369e1df84311c6e0f7a056c04b01591d4e791848d0ea532f62ca922a996f32dc65e81771b4d3c4612d80e31e214b26302909a996f05e465e4ae782f205cc65b4aad966e2b9c1c08aaca58f070c18d9263853a08328cec475233936ae0c780ef0d29350e14d825099ab190c1009262998333040bb817319a9330666081791b5534a66948ca49a3f347c64c4d2d995634b40ba8d429a6b349c0ba8d3c9a5334fc0ba8d289a3f347c0ba8d34a4b7328c64c8ca508ea06f41de840f24b532f66688173197929de0278a76a58b176441448039006036a961c2eb07714aae01e92aaa58300f403a47a185d61e82188c213041e0c447a152bf8cae24ba95ec10502794aee88e8248a57311e42968df8a56f3f744b852b588f237e2959c8770cae21e2958c1cb204d0f2e1e583f89fd33fa415452af84fe3daa956c5c10c5d4aae1128072a5530f042368404a54f00e403a4ab38c7218dc55952a5812e22a21adc2c706b54a8e0d3814e9a2711ac23a8d128dcf0a0437391aa9fa306347e88f94a543022c13d82551e9d4a7e13d82ae8e3f1c7c344504581de411294ec1cb052e083291ac10f24693c560268f14a53707cc817929985920d2402c82eea52f42a42029295801e00547b25293a2ca27942d950578826415a948c3c717294a3e23b8602a51b0a7c1094797823a1e5a7cbc0e91f2e01da945c46509054a2623c843ca50f476430385eca50b181c2f7528386923cfa940c349210549fe02e8e089e6b3cd428d527d80d633a40878034a4f703c4241500180c2400293cc1f1245e3c9a922c03b01fe05cc073815b248a01d293bc4731ef949d623384c91ef949ce049829701b549c623683c1080549be07f818b02b515c62b88191235149b608791a6a00f066c803526b877a103c25483dca4d3163c2f7526781d201da269c5952171124e07e849309a53ece2f4843e8ed31c443b441b181ce06c47d98074a4cb18ac3118328a4c70b1c1bb8300a4c31dc43c290df1f3607541188270a4bf090c8d2525da172090c542514f8082453a80bc467202d46ae14091aa9d9f1524767514781c6451a84cc18f213144de0319136a4b716e47c18e709bdb06346f65259883600fc03a509580e6001c102479da02e1054784879d0026001484a5257809e3cf2158c2b70562036a92ac6370c99494e02d8f2102594946026807ca49f1dc42d4524d823a3f1a925c05b07ed47de14991f6a3af09dc13a82b104a1028605091d6a49317bc77685cca48f051427151eba39247aa58dc6250c4e0462056c0f301592c6658c85f91635207e32d881e9047195c32f8822a48b1a9c33a4bbd8b9618ba5d3c48f095d22fe1bc88be8c1b1814306825096d72dac5d38bbca407480c59e52439c96086c62f52418b26488a900c49d07a145fe048839b01a200d26a7c6491a9d060e8bf8182856709d413b82b304a12206440833b118134e6304923b0c25097e119825e8bbf08cc9008d390bbd48fe2008bb8a45718142f74f338c8a3cca8f8c09101260dc2736d1f10491382604a922a99f306a41b64ce799ce39b467d82591c21339e673825504b633e2673cce704ae382291ec0c1019a0afa66fc49b19bd) (ReplayFast.packedGroup 6 0xa4403d43858b6a17146528caf00ce119c1de828d080a1c9c7d0870f1f460e141c180890caa0d54649852b1959496e14889e504264aac64b43bf88ca0efc2184f7d992a03bc2058427084a32ac651925b2632012602483bd01de119c033873f0e8a3e8493a8f7d080a324426184c50b6a32b47b181a71936022c0df8287002e1a5407d934d02a14d5600f820e8a5f459418e83150c5e423465183bd05ea0a7490180f7192a4cec0c6806909ca103465384050e4e3c2409f8f950a5e133c87882bf195a068c23c9018a6a7184464e53518b6a03c60788ca8a69f0ea40db40f1852e326c0458291193a0a7c657806304f2036406a80f108d61a5434687150d4e17f430085d90caa329c65685690a2614b464990f11f0b0d640ae40118332018c17e81411f463ebc364801104110506005800d02813c3e0788279053a0a6464c8c9b26524cb464b8f851e1e18928eeccaf269e03c426185b5011609e406c8ca500ce477434a84470e561c5420485fd07760f042eb843f194d477613c80c700ce4774206841519463bd45f3534fa67e32ba9a6c18d031e4d2e6489349863632829a3d34519513fbe6549345194a325407b8be71952037406480c5082a1e7426792c1098632b433e87451fde159a9a2c46719493ede1d78fb6a687130c26786eea683064464a533f88d632a2407c1a9101e15a299ec5d704a1487e39f873b1f22487a99dc095194e32a499cc4e519494cde03480f701b54cd620a8ca8a667063c13f876ca64f324c1aa8166a563022c1428fa2a557089c10d8c9f061e3262877cfb521dd4a7e03692ab00e6325c01b81c3007e00d47da8ca289cb24ec2724ffb831206340c58c911926135c087814a89cb03bc0338465011a3fec64e8a0f09ca1cfc7d18191031a062c6568c911926043c98c8fe319553fee7fd8cad211a440465180f701de11948af8efb1956007482b873f1f4249c493a84c3192244660d3814a9ff7423488080ef08ca15d4240873f1f4249c4262915f1955139623280ef00ce02345078ffb195a06442724ffb9f4249c42618ffb031a062c648923519253fee5078067011a1194077868d0e5e1db439d8fa11ff603bc2328cab20ae440484dc425246d3fee2138ca5213615ac71d808119460314064840d1c1e49c42898ffaa137119439d8e3b194644042068480941f09e413d827d0502326c64c92b1195d24ee2068ca300a24c9a3c8c27d08ce019c07880c908fa11ec6568ca7011a32540c885750eda1cec3c8840d1dea328a3c8c46709023bd4880472d993a089407882811ec60aac12a8c9a8aa3154424346ef82a2324203dc07b041d1b7603490152036326492d81b919351a7607580768c4b095410b82aa8ae74ca464c81c301e21cb439d87150dde1e447d0876b08ea019c20a84870aa216d47b1911719360a7488c8ca1033232442b98211061e327a2b9c229074a4a7a2a8c41508ea1e6480284070ae6329c2a8893b1959149614386dc869718942f48caf195a11dc14782bf0c5a099c178909b0a4a325c64c81bd0bae0a2c2fe87910d923d4c104821905ea0d2c64f4625851e0afc316826705e2426c2928c99192e18a431282512666035c23d8479195e32942e68cad0b720e746508655141e086c34e8be6a6670f34888509b848605f4306c47925a914966548f6303961834657846b238e175c2da83cd194a149484d80d7087a111c22c8ca3077a103420287291f421dac39f85fd0166120a84dc28f1ec6471c0e5860d195e01b431682bf04ce0bc480d90bd213632846568655067e4b3c64f452f85ea0e441c48c950a5e06348788f94a27b022c89e533185ea4cbe64d839719254cb610b932b992e32a4994c28b0b7211d4078932517ce3c5c6558c952632104c39f87431f421dac20284070bfa0eec1e08573098a175c6538cad08f241b421f5327881601fa992c0f10516087c936c4152339480e2338ca8a24317f422385d7087d41b60c6818b1922324c2a2926c9277119c49d87910e5a3e8439d840524f60ef4223906d194524ee0c4828101e2119c2fe85d7224210147d0873f24f6121c223856b172a24ec0188c93032a064c6508c9106360522890c3bb172a14dc781506da56a14b481ecc931d93062c64a468ba53a326a2b9c3c1194e0ef4651800f07760a04078846700ce1a547e4868b0e8a1c5436d8447090e15cc2fe85b50b7232647648cad256a40f464b90e91f073d8c64d4ec98d9a32522b9c4470782329c1dd85d7172a15cc6564dab834a053c26b8cab082632a2689c2a1260248123d1cc950316422c64941b99a66102c8468ca3194a344c2dc83bd1f06423465180f701160a2c03285b90f4611d41de8c950372327c8368ca10102102c2028dab195106e664a908d19460ef407b806504320cdc64b8ef71dbe102c6548cab080a15ec07787271f421af439f8fa30372415c0c8818b02e235ec656926d192532de2dc83bd08ea102259ac5c322412c4e5898c79082a3b22589c40d08223222572c86b10de13e443b4ad785da3cfc569c05902591f6665b87d8955b2ab4589837715ad2aae5698b3506ee2c3a54fca9f15560e045724a9f86fa0de454f4aa1955a0df41bc8aa09b8722fc6e188e6917f22fc4674a999532480a991ca55149213e451e53218cae477e32e8a48913f477c4874899913e218408e8898a63f)))) (q (q (q (ReplayFast.packedGroup 6 0xa2489bcc990b8a3d8a7c1c19900c609bc84290f10ce63ec4390869b1f2a004c65284670f324ac42da8f82a1e309bc84ec075082a3292842c1990012001401e8f95192e1a8c4f2872b0b6a41863cc8ca4a0bb32840c78c94a073087c933501b844e325a024cca50816406c2da85b91932109c4f28cab192e0124366501b994a0ef4233840b080a3e8439f86cc9ff7328c65283bd08ce019c04a840b04de01ec23c8611195e32547fd806901ee4cdc80a901b0526326464d8ca10b72063c97d92b09ff7025423c8611195e3294651807b17ce3fec2da85b919322794148901522ca325c02f8f632322083c0178fef25aa45ac6484ffb88ce09bc7234eed84de019464a84271c76328c776840d195a1f8c34b4fa980f63e4e1d7839e8cd7039c03a4407a6821054137847500ce0a1c04580bf0eda1a5478486730e563e4c20385b9193227948c88c9705ea00f403b925b1922133c9829006880f022c14384751f26019c1378fc91eae1a54395841500f619ac9b384071922130c92d8c99261e053a7c9c06704de3f247ab86950e56105403d85b50cd61e649b38407002a3244261814b029e0b5408982f525562e1c1048c97231a32641878f3e846f0a1c11b4eed992a13946538479012a01ec7768c9d01ee40543088c990b7232ba776c5b5133a3c5c64b82171932020403f80c726a9267664a8ffb133a283c2da8c9509ca329c233826f00ce01a47c98eed19363ea465785b91ec632627d4c5e91c0d3e4e23c809508ce09bc033807b01b63e4c64c85b9195e3c0414d8ca119360ea49504f9380f649cc14f8c9b195e022c12a90609ddb022c12a8fa893e344dc201499d9e2e325a03dc07b19491ede3a286cc8e031d14240468f993a0d1e3088cae84df03bc64a413d838a099c125407b995201ec64c8065031204f464881a5033e069c6508c93195a3254144808901de09bc5f384150d2d09be1378346870b103482a426f995204f4648819f192602240c4807b1932019464a80ef034a328414481a7195a102c34b413d9952119c03d8c9903123254077813d099e32b40d481a31942324c878828905fa4d8a09ecca9192a119c077879d17ce04f465580c5213904f664a8ca901de04f43518745263104f603d8c99263604f41374347818a02021a2d11d04a109be17e8ca0828703b464a413d831206940d081a9192243c48a88cac81a303a41d2827f1fd20e0c129825519360d54776407b80f6031409e81a5034e328465680d117ce3bec00f9353195e195444b40d181a204f464a80e700c2069c65681a5194201ec0c480730cf23ec435e870102864a7464d92b108d232a20a1c13d192a069c65681a5194201ec0c482f5028e0c3c4448c9f074e0d1c1a281b705b6153c90d40d1827a035406880cb007a00fc64b8ca30386083c10686470632050c877413d827a0e1417a826f195e324406280d5194a3e4c2da820f003e4d9403e426fa6a6031400f8efb027b325409e8c908417326c64b8c9d04de09544ce413d97ce01ec073820b195e4d4c0e181cb192e326c01e80730ce619ec34d8f87027a40e4650413d831206849ae90f10279082e5f380e700f6062499f87b713e2000c002803d1f16325c14082870d1e32741058c9a93e301ec3db80e703124174039800b13e14176030807b0312039c3db8f7b1f02324c14681a119410e1606280d5210901ee06280d520ba421482e807b192203141878c9f1df6013c64b8223070a327203dd36900f641729b4c0d5041a007c0628efb20b901ee03d85b50b8a32bc6528f93818a3bd465182f5192a32a423a83bd01de10347c9840519421c9c0d081a91e1243c48038cac80f7031406a807aa6cb32542138ef51956328c6528ca926363c2c93a505d81aa2f9c82e91170426325c95582271922327c1849364a0bb2f9c03081890b6a17146578ca508ea417464881a5033e069c6508c93195a325414686550112039c349505d97ce41749b48cad03524d9282ecbe7018a0354106929d0386325c1128c9d20ba2f9c1138c9f044a32741d79365a6ca32529b4cca5099e062417a813f1e12405c654535381aa409a81cd03926a54d9e26784068f6f0bd494e8c9b050e022c06a820d0386325c00f80c51df62f9c99f87b6a6cb2f9c0738ca103120354030936505ea464c94e8213192e326c2e28ca5195e11d49588fb1266a4b029b2cbe701ce32843478c97044a32743088caf194a3e4e0c4828d08ea3e4c2678cad0346324c878936381123e2a7c9d1371f26022c9b0c00f193610242da8f628d1f2f9c0738ca101aa070c88b8ca50b8a32bc14684750d1e324c0d18cad0caa133c3e78f92a6bf4a740458c9a8d1f0414044818901aa1a3a9adc2f50419082e7a283952211073607590008273072c64d808b0386325c648935b053a133c65681a9098606ec2da935f039a329c09c8ca8839b082c0e581cd053a06a4807852d1bfd4b562f792d4a6bf325c64884cf195a06ec0158025003e036c23c8ca9194e04e4333cefb17cd04e61e08067007a401433687230272199a9aec1c3192e00ac0128ca5099e32b47808fef01f14d6e0e58c9b0386325c0158025050e32bc9ac8f01195a133c652535984f63fbc64e5357834a05421c2cca9211a328c190831922ca18bc1878c9f192a0c6c65083a7269a0bd40779357070a1034652535781ee) (ReplayFast.packedGroup 6 0x2e465780b7193216e40cb40b9864200a4011807b0372036c06e8195194202dc64c8065021e324c04481130222005c33485d70626329c15793470c5e179c9808c9b05ea07047a886c70d923e743978fa30472055c05c42af837201ec08781110226065465086690626329c19080290046036c06e8c93002e03ec18f83a1073e0d541d18f2d193a0abc37486a71b9a32b426e880e862717942f483130c5d19a60dc81951942044c0888b352409065e1908029004601ec0dc80db01ba065465080b71932043c649801701f611b40cb8cad1d9217260448f13252e0bd46d5419780ca02240cb8f13017e0bd4355927286433294014802300f606e406d8195194202dc64c8321195e4cb464e933717ce088464f830b075e46b2190c0b7193206e40898111166a0c8464d860f0c2217a464e8ca9194e087c5f384e519290c860878111016e32640ca8ca1046201ec6ff86110616327410e8c9e86270c7c6ff41b9832a328405b8c9900ca043c6498111002e118c8138321062632940dc8caf08fa11ec6548cad194e065c354910f203d06e664d932d193a06e45f38221193e0dc48334313994a32a405b8c99204e0c8464d8463032a3284032810f1926022400b80fb00f60c4c657847d08f632b46538197017e3f243558f571b9a42047a843138382118c0878c93002e007473885b90d9e44f43958197062632b41e083c588f2329a190c10f19263b2419043c386161e8a190c463016e3264032810f1926022400b801d017e3f247d186950d561dac7d0873305f632bc1908ca5195216e418983bd19460f0c2eb85fc878703ec018802f04a20d540ae851308b2110a189c463019210143cc83128643043c6498089002e118c05b8c9900ca02fc35586950e660bec6578fa31f42032400e8ca7194a32a42dc83c1200a1014189cbe7081601f217dc46301f600bc23e847b194a32b465385171b9a0f047e84195816e3264032810f19260224088801701f600bc1ba819505f6409c1e186ab0642118c23e847b0d2a32946568ca70e66145c6e683c106b20c4c219432185f6044c0888b3507861aac17d9027021e324c0ca8375016e326408880fb006200bc9a38669078a329c2e483211e06326c2898f84878b0bec3348ca5204e043c6498089002e065405b8c9900ca044408993470d2a1ccc1e0860f00ca01ec2eb84330a261b5c31785e707891b5e26e85688cd30bec813810f1926022400b8195016e3264032803102224d1c34a873307861aac1ba80fb005e32b43348ca70a2e37341ac8c9b064202e62eb80b88cd3324c88885c980ca175c2f483c58dae326a1e1d027021e324c0ca80b7193201940448017268e02fa17dd02705f50c4e2eb832119350bee657810f1926065405b8c9900ca022400b85c9267e3f247d18f571f420c4c2618ca50b7232dc88a84091946102c00a83c50786082417b82ff05f648dc3348be70f4e105c32689308627043c6498089002e065405b8c9900ca4cfc7e4876b1eae0c4c6568711129f16e465247118caa0dd405b8c990222043c00b802f00f64a3c2eb83211936362417a814e862702dc64c8065021e324c0448017032a4cfc7d18fa11f923d5c65285b90626327c17b894f0412460c9968221002a325c64e8be7080a102c77b4313a54602dc64c85b900ca043c6498089002e06547e48f5706ea044c088801d005e0bd41898d8904123c4c3178c9b037a4cb48198c97193a163c96e91088b9301ec2e486450c8e053a2e4c5b5195e043c649819506ea02dc64c80650112044c088801701f600c400e802f0c5e16542c6832119360dcc0e083590b9208d411c82530bb2329c99f80bf227a1aac0ae81f50a26325c78181db195a195458745c98112005c7ce933f0d190c861b68250816f043c64980890226044400b8bbd05ea0c8418d830f0c5e328464f8195194a019c05980b70b2a32bc2e491c708ea326c8138fc90e2240fc1d38c94a04f09bc6544fd188660d5499e452f80f6053c15bc6452559005e00b82b7195d02ce017820e802f005c13c802f041a0a1c64d8281193a0a346508ca5002e02f405d80b304f203ec01782f50636324410785b51fa22f9c2978ca89fa3391c7ca8ca31e1245c433c8ca9192e10549604bbd805e083249dcdcd194d1aa620a893b17cd172616a810f06360db215bc01704f200bc81340b78b922ef200bc279004600a4017807b193209f41418c9d1936005c05b9019049502de64c828319360a2465080b706ce00c40148023003a2f7400b828b195e00bc2f382b7195a203c24f91d509ba046215bcc990506326c1458caf0bd2329c2eb8289194202dc1b38c9306aa02f407d85171b9a1abc39980b988660f0465240b7993209f464e807b005209e400b82891942008c06d8283193600bc79382b72179005e64c8ca90506326c13e8c9d051232841458caf016609e407d802f00f611f4656801707420e7412882f505aa32541d183af0bce15d48ff831f1fa2324200bc28b195e11ec6538ca5078211f4656802319520a0c64d827d193a0a2465080bd017202dc07d8031003a00a41aa8bdd06ce324c28b8dcd0d521abc39984331c1e175c651917d192e06f400b803d211a2f9a939d07f1b99499e2b6846920e9496e03d814a8d2f064434b4a8f85a62a3c5ba515183323ec4031826f2562326c339800b0eda)) (q (ReplayFast.packedGroup 6 0x17a46a14165828602dc648819b194a133c00b85b9265a02e20aec0b31926329405b8c9101f60d541b38ca105fa401c386907a822711ec2f4825102ca1112078c0b71922005c0cd8ca5099e03ec7c740b9a1524a5420440b3994a02dc6488063002e02240c980b3193202e464e820b028616d40788cad099e11cc34a872b26ce10242058015077a3d94651821f246e2f9a078cca52406044c650802901723274078802300f6050c11a80db016e32440c9808902a6018c00b80fb0062007434686a706420bd41d0835517ba057408c851306250c8604480b3193202dc6488193017232740a1820b0b6a37ac64b8ca5002e03ec7d78f130992087c65582fb9e2e2f9a089c0b9193a02cc64c80b719220bf408940b9817232bc0598c99016e32440c98089194a005c07d802900f60a548138235266e2f9c654903508ce327c5fe8f8b195a0bd417e8fb7194108d605c8caf016e32440c98089194a018c00b846308f611f434a8ca7195a32a43958234841702e465780b71922064c0448ca500c6005c64e814305f61a54395820b08f611f46538cad195208d61e084cf0d52100a105cc9d016e32440598c9904160bf465082f501e2054c018801d004600a403d8235016e324403d8153163602e46578c9d01e2082c17a80b319320bf46508321195a00a401180db0286064c00b808900c60bec34686a701f601ec70383a10bd20d5449d43218052008c018801d005e344c1d091d5101d0bee05b8c910166326410582fd19420bd464e80f1017232bc0a98ca500620074011802900f6118c23680db194e381c2f4823587422f746ff420b994a480c64e81131942050c05c8caf016e32440c98089194a005c07d8faf0986133c656819788fa203a089c0f1028602e465780b3193202dc6488193011232940318017004600a4017807b268e1a343d2823504161a9c39784c3099e326c1aa8cad05f6094406d85d70bd2329c1e084330a26403a078c143017232bc0598c99016e324465282a10536328464d82fd240608d205cc0b3193202dc64881930112329423a8113017202cc64c80b719220a4c65082fd204e03c205cd027194a11d40598c99016e32440c980890172044e0cb8c9c817302dc64880b3193203c417c8c9f05fa328405c8fa881e3329423a81128173329423a80b71922064c044801701f60bd48138f8a816700bc07880b30286458c64e40b382a603c4190802f01660a5c14e82911936328464e80b9046902ce07880b28643329405b8023005200bc03d846308ea11cc6578cad053e085406d82d50232128c189c49f201d03c60a98ca5016e008c014802f00f603c414e9027041a0bd416a81190946127c089846308e6036c8078cac822702dc64881930112005c07d8f8a81e3409c2da8ca10b8217140898ca5195e11d405b8c9103260224031801701f600c400e8023005200bc34a8faf0e56130c26784c9195a32ac0788c9d1ef2457c6548aa317ce125c802850d194e10847fd40f1816e32442da8ca10b8a32bc2e0811300c6329423a8193002e02247e480fb1f5e130c078876b005e08d464d820b06aa09248e382530bae180c6528475016e32440c9808900c6005c1bc8f88841702dc648808900c6082a11ac0b71922022403183590417426464a40f1832603c2089cca5195e11d405b8c9103260224031801701f600c4017807b05ea044c64e8143041a4a74346869501b2326c353872b06b2057428985ef088a329c1e08dcd0812408c65641b99f26327203bc077000e080a0cac18d1929053e34f8d8882270a44017935a817f3ebc05cc2f5042102de65280b7032a32bc14f8c9903720a6c64d801d018e0a5464e82af1ea20bd403d814f016e0654657829f19320a6c64d81c1002e00740638295193a0abc032810f19260a846508359028604441b980b90112044c07d802f04160c4c0ae86ad0d561b6c05f823508e6094c65681f509ba4122189c0b7032a32bc14f8c99052a327400b8065028602e40878c9301120c4c901868c8627144c05b8195195e0a541508111021e0a6c1b98c931942326c1ac801d018e327414f8c99055e082c0e080171df62f9c06c8031005e3e7438d82350472094c2eb81f5088a16842d88ca719460f042168411007e0f7a157c21f0ccd06e605b8195195e0a7c64c8065021e324c1508ca10536326c1ac81c1052a32740a180b901b2022400b80fb00621b1c3648f9d0d4e3e8c11c815d08da175c0dc4195816e065464e82911932019405c810f1926022400b82af267e409c34642af821e324c05b8195193a0a4c650828f19360d641488c99038202e406c801701f600c47ce86a7047205742eb85d90373144c2228ca6832b32940878c93016e065464c829d194202e404481b917ce018423a802f0222044c1578313193e0e942f08ca886270444089802f061e14bc10842af8452327c18782110b8e4ab20dcc0b7018e41aa0cac195265a32920cbc1430b7237ac9954195a67e01940a180b9016e043c6498089002e3f247c38f57032a32843d98c94832b0a6464d81c11ce2329205cc10f207902de6528197194e02e465783210052008c03d81b901b603740ca8ca1016e3264032810f1926022400b80fb006216e423a8c95031602fc7e485c91e2642a47b286ab0ed632b488882f5002a175c20486030aa641fc0ae4197994a) (ReplayFast.packedGroup 6 0x32440c6806308d632940de8cab2632132490f41bd994a32a40fd8c99265a06f2104c4130469012664a933b01ee08246578049010108266548c9500f6082412a4049a11a328c6548c95194a01242728cad1ff6329a0a8cca9036a3254008807b02a206440c7818b195a328464984dd194a1394653847920da14b421e839b06ca36e20a8c1b5192a01ec0a88c9d211a03dc99d8295041209346578cad09ae11e46558ffb0dba3bdc64b4295992a095699c8ca6849b054464e8c95267601ec1048caf02a232748468ca301ee32540248080841311ec14a9336836b004492d4151994a054484d8ca282a3119c0338a0f192a09bc008807b081a0ef40a884271e2e3f8c0a58c97195a130c2ba8403036a3e8464f8fa304461f8a0a8c3bd081a32542338a0f04de32ac2bd81b5193e0eac0a881b719321afc10e86ec836b019c64a801100f6052c0a48f5509860bd4650840307521c9c7d086bd0e1e3e8c0da907b011205c49934151941e325465584e5194e0ef4206846700ce09bc1d58209046a32440a88c9704463df465785c5251a3d8c9a692a1193508d60c684c913e105460088069012a013c0e18035079a325403d92c722d632848c39193253a05440c785c523ba326a104cc9507560cbc15182090446325c10ac04f00fd08261dc89d2840f119c2068ff283f7109c64a84e5194e119c8af80811c7601fc0fe8c9d018e0324651801f00421ca47d08281081a083c3b5873f24f616d489041bd994a0a0464a846704de06f464c93290b72325c7a986cf0d921c5437585fd23560aac3d986250bae0e8c1d582531942326c0fd8c9f06c60bc41a941bd884e06f43758fa103fb119c0408e3b00fe031c651801f081a0ef410785b5080906f664a91ab0f660e8c1d58ca1193e0c241a84077994a032464c8077192e06f4657932517ce3df4040407784fa019c13784630192004403d9329195e11ec23e8ca7195a02341e086a926823f243b68fa31eae19cc7d084032686131417a8cab00ee3b7c5f341bd84fa11ec653847d195a1aa4046826f08c61e445f3803d268240020dcccaf08f6329c23e8cad0d520f0404681bb00ce09bc231801100f607f40e181cb192e326c13d825526823f247d18fd30db63e848748403080a176c9a184cd0996133c8108c9106ae4d220cdc227192e17144f24165a322279464b803d192a32a403080dd269a057464f822700e63ec47b1934519364ac47f7934a82bb0bd4187830919223e0c6504141807a19ac64a4113843e050c7d8807881e30bd40a440bf8b1e16ca05cc18f269d02de14f85c51a3502ce008807b20a1008e1488ca5041e16d42e28caf267e409c72340178322443a008cca52406325400880b3195e044c8138023016e324400b80fb146d02ce8138023194a02dc648801d016632746548c950f3a3c645f340b3994a02fc64c85b9204e008c05b8c91002e4cb40ca80b88023008c05f8c99194a02dc6488017204e02cc65785b9002232841498c9d1e1e32a2059c023017e326405b8c91002e03ec150829b1942326c0cc82fd2049008e81380b71922065405f8c99194a0574650802305260a641508c9d193632bc04581c10b724cb483440238986008c05b8c91017e32640a082f9193e0bd40ae8ca1194a132465580f1195a018c00b807b1f463ec40cd80b3037237ac10f8164816702fc64c80b3192602dc6488063002e00bc89e8f65193606f41b390e5072e325c884825307463d3c64e419b85ea16e41008401195e01e47db8be71952267464e4141816e3244261801701f605020aec0b71922130c05f8c99002e03ec17e81418282057465781131f15059617d8c9682bb050405f8c99194a02dc6488063002e16e40118fa31e263e84364932d0412327400a81bd080a325c654841520562f9a011c0f1195a02cc6498023005201ec0468ca708f214b480780da828303c465680b3192601ec06c8141011a329c0a7c52d0ad105060a08c9d018e02fc64c80b71922018c00b801d1f461b240a78caf0536326c1578f50829f329400b85b9265a081a0a0c0bf1932329405b8c9100c6005c14a828f195e326c2dc808b049a362205fc0bf016e32440a0829d194206640598c93022e045415b9350817f03c46568141052e326c14f8caf0116005c1488c9d028602dc6488063053a32840cc86950e66053c06c80fb005e01ec81180be829f02cc6498ca50a2614b43d58ca6828302cc6498117006200740118029005e083410785c1154503c601780f11932050414e935b01e232640a0829d016e32440cd8ca5099e02cc6498117022a005c07d802f200e1a8c39590271f5e022c046800f1936329c20483670b6a471c10a85eb063a18ba0a0cca1194a03ec05b8c910282401c351872b1f2203c464c819b099e018c00b90271f5e4ac49b0414181e2326417a80b71922066c2a480b31926045c0178211041a45249a840f1816e324407882fd029e3282078cca501e232bc2dc80b71922066c267801701f6409c0a08fae829f057464e8ca501e232bc2dc814f016e324403d82f505f23e4c64f414f994a02dc64880fb051e0a4c64d8ca105fa053c80340f182ba327414a80f1022702cc6498031005e022c0468c9b0226329a078d02701e1057605b8c9103363294267801701f6050c64a8165195e3e3c017808b011a326c653815d0417))) (q (q (ReplayFast.packedGroup 6 0x32a4035c00b0eda3e2c33980052139002e00c8ca9001e324406e804917ce022c0058c9b1f2a45c47848ca30cf24962007c00f00da3262007cca500d61c840078ca9036a130c0248be7082a44541a3406d80d61c8400c800f195206d4261804917ce05942da8ca5268e43ea035c019001e06d40248be700d632640b2864500da32ac26a8f431ef200646548c95036a01b465584d7195a15d40358c990d6e037418d830f269a328464f83a7036d01b60da801900922f9c007806b1932059432286731952037406180c10022107c0a09259192e328c7a281c3063243ba035c73b0ce600640078ca9036a130c06e804917ce01ac10d8221192e327c0368cab083e4964651917119360a0c65284670e4a0f0c82e406d992a32a40da804917ce135c6528cad082a1b32035c019195203740248be7002b329420a8078801f32940da84c300d619cc390806d193a003c64c827d00922f9c10f8f77002201ec654846708060054078820280db012499a8be680d701245f38c9d001e326410f81b50986006406e806b195a135c655841700f101ae13e804917ce087c2399341003203740248be700c232a420a806a801f32740da801901ba03040248be7002201ec0a48649061e0c6464f8229001e19cc94f406ba01a000c0fd400f994a327403d801102920c6c650827f063206d432484c300d616d42e0800f0c5e136c656406b8e1601ec0088149061e327c18d8ca10032031c88b8c9700922f9c17a80d1269a3252007c4730e42006406e804917ce0184204800f26821db200cc0191949009601f841b0d3900666548019004a326413e804917ce087c0a1807b264a01dc20a8467195e01b464d80930536036c0358c91032a1eec059406d804a32640248be70032087c13e84670286105482785b5264a32bc03b81c100da328415080b7032a324483c8091012a324c65383c1240a044c2eb86d90e6208e40ab84328373148c0b440b7804a3264045846700922f9c20a801904fa087c0a180b380c23d32036c02519320704045846700922f9c20a801904fa087c0a18061002201ec0368fa3201a1b2426181fd040501b6233804917ce105400c8025193209f410f801100f60664648806d04061b3c7bb8673207200240a584c3210d01b60cc80b6804b0064012829f0fdd0096654801900922f9c03d8ca508ce00942da85c50b8e1704657828100da02cc1128229192e327c2b98f7f23260c3c30085fd19420c1464885d70caa18bc0cc8cad0cda329c23c85291f7d02ce0a1804917ce07ec01b8009007e00f43cc8ca3192e1ca42d881c31f0e3fd40fa406d88ce01245f38415028619cc33e87210e8a1542012cca500320a8c0248be700f6445c64b803d044a07ec33d8f870e5a083c0dc8d1a803332740598ca5037a01245f3807b195209bc20a84670032329c8028fa10e7e009464d8093202a32643088483195e4404145824d22e2086c64b4025994a06f40248be71952006465390050e523d5c104806d19320a0c6c480250cda02de17a87a3192101b61048231194a06f40248be71952006465390050e461cbc059807b00da45941488803016e40542fa90e3195e024414385d90f56324c3368157101108261188019194e32940248be719521054059807b041232648b282911a3602dc80a85f50ba24b146574209837a01245f390050e463e740e082830cda1844657905d046e0a4c7f241fd85ea0bf4377402588ce01245f3841504de0184141904f0442327c1d78ca120ba0bf495886c91b110066059807b012a405464c8ca9194a06f40248be70c2232bc145824d0436088464b8c9f03fa0ae479683af004a00640358ca103ea07c464882fd0b9e0d2440041fd8c2232bc654804917ce0a2c126821b192e07f464d8407195a119c13781bd0a42391c65141fd851e44a2059cca5037a01245f38463016608d43088caf195207f464c9165261208242e385d10b9e09546538479195a101c64d834b25b218bc65083050592195419f8c9e84ab01245f3841504de40147d0873f2516120c651844707ea12e46559319192907f6129846300922f9c145824d0436325c1338c9b080e07040fe424d80922f9c137926c846b0ae40594209a53a3d1413a40b3837a118c0248be70c2228cc6578ca904de105411a8665214239c464c8209192e00f484f81fb0ce61c848028ca708f202cc656423580922f9c654841504de28cc2318061046a32641048c97044e327c1d78c95194205740c7929d19364b047d892b0846b01245f3841508c60a2c1108c9f075e3254650818f0cda329c23c8cad0d9a19548048742841327947a282078b9e4a6a0fec525195a17641e240b3899e02cc64841fb882a1a720dec1bd193218444a78cae837b32a42da8f63193601ec3088caf050e0a4468d8ca500922f9c231916504de10542038cad08f217cc65383c10bb206f49848a32837b01245f389e5192e00f4148820f037646447b180612502438c15c81bd2556089c6488c9f1ede0c442958c92837b277c4db89a90ba628220a8cf43041d018e1408fa2809332940de8caf009232745078ca904de32540a88c91031a018c23381fb1956109c91b8f171946325c20682091f463e840fe82071932085c776420981161f8c64d8217226d07ee233818d08261324104800f260d06f60248c9d141e32a41378c9502a2) (ReplayFast.packedGroup 6 0xcdc66a4551811648aa2a7c46b24f514be2368bfe877f11241df438588ce0e12295c0df254d149615c82708a2b131493b419f82e649ba0b7c19f02dd04c6790813080d301a492b450785b626b2272c533130d060e319818289ab1924283435786ae470a269c2d316e913365a58b570a9e2d4a061c52d0185132e02c8f3c88eb038497f444583264af221bc46f089215d470791570f6910ce02b83c708b60fe20dcc28d1fcd06060d18109030206e2204c52d1e05101e14d85e921610e6e145839a879b067432a86928123024458984170826103c63b409181220f3420e841918f90f36760841f18e502460488ec2879744c474f43c38b0a13bc1e1430f85720c3c6e243c387863c8a117c201045d0f162c28f58878736943a6409181223b521d5c11d09610e9e2d287d306390e961958148873711d42dc8f8c872f16242fc85bc86e74b44317435983d639da1abc35709ea240a1abc8eb09de23b21a5c05b25f90d1e2c6877e867f138c08391ba8643084c14e836a863b0b141704151864e0ca414e815086370b246b44319858e1e7a18ac46709050c4e02283dd0e3e026a187c1f31fc207da184ced10be50c06233879c85f706340d942df8a7214fc8c042b7858a3662157c5c525190a5e63b844b18e90a3e147829713d10aae00f802f02590a5e4ed828f07aa277214ac2eb21ed0a3e8bc89da850f113c2268ebc8507113c23386c484df21cc484811d116d09761bb8381163d09568228f5d1ff9093623790f884730f6c65842378486412c01391fa846b0c043388f58841b40b4902836a841304240b4420780a602aa102c9370a764872101c1dd0a2907f632e8b78839708c48718b0a80ef01dc0e0d0d505e106f654e8aa8836b17cc13a847b1c09066e5b58bd8832b0114070817521ea056a0b2c02f003a07d20aec24304e9055e510822a8287485c8718389021e3d8c19641418c0a134a09cc60920a504867d386d08227474417840f1a5324a02068c2c905da43140f481450069030e0d18ed6817b3c8471b40bb8176400c48240bb89f2470205bc97b0b120b7a05ac0d5041d02ce15c83b081232c4c20d8c7e80f742fc1e585ec80ef0f9c1f984bf1bcd01ce12e903b05b901b634c812080d706a42b34063848617ca024c4370be500de0f4812905e1008e3158623064900660768062802b22fc6e1837d07022342008c0ef20f9003e1488f4513ca081c15f400d80ae3822005c00d05ea008c64c800f1922002c00c80111e8a325c9ac868a8023012400a400d8092006407c80231932002c0078c910032030c060804917ce00440b280731942003464d9359050e325c6578f450386172c18a806c801b01cc6508023193200340078c9100922f9c00c80dd002201ec0e5806b19263dec01b803d192e3dfc133927880e700646548023193200340078c9100922f9c00580bd017603741469085195e01cc3399151222501ae1b3910b0a720e6a011c02300150036005800d1932008e13e828b0d1d003600580bd00922f9c0068ca104fe0a3464e8ca9195e02cc0ae819b193d003600580bd00922f9c0358309001a406c64f400b8092002c00ac0f90031002e005933f068d003600c80c70386083c32380c3018201245f3801106120c5464f90ef0452328c0118c9c8017006406180c100922f9c008800d0016326400a806b06120c5418e8c9f0452089c64e8c97038601b60488023194501ae0078c9100320374063804917ce08341098ca9192a329409c879c802b003c6488195001a002c64c8015001e324400c80dd00922f9c0308f81000a00f47c58c9705ea01da00ac01100f6022c04680891936329c64983670a4e0e6a005c00b0032037400a8c9d00d60e8c33b800b003203740248be700e602d4001806c80d7002c006800f192201ac0ca806c816b003c0ca8c9080db005464e800b001e324400c80dd00922f9c030876d1f463e048a086730d92001c03c820508023292035c00f1922006406e804917ce022c04480b51936324c8aa86a0802b002c006800f1922006406e804917ce32540c690350d42327c17a83af002a022c044932e802b003c6488019192a063465480dd00922f9c030876d0ce60052005c00d001e324400c80dd00922f9c030821f0436088464e8c97193e0ebc6548c95031a002c3b68fa30ce63e840358009000a3e2c10090608017003c6488c95031a022c0449331001501ae00c80dd009242745f3400d801e324400c80dd00922f9c0308ca10332003464e8ca900da326417e8f6100d6325a036c00d193a01b465080b380922f9c7a28c97007a00640078c911952066406e8061253a326c9588fb121e10036036804917ce0034112821f016e325c0e18c98801b006406e804917ce003c6488ca1033200343e68c98801b01b40248be7001a00f464b807783860064063820c801b003c6488ca1033201245f38061003203747c0806d1942003c6488019018e022c001800d193601dc64b81c5016e02cc3398f7701a2464c64c40d185fa080a05bc019018e01245f3821f041a3262059c01901ba01240398be680ef01b40078c91194201245f3822500ee326417e87e080ef4d7c036cca100da32646548049003201dc07c4091838643ba03bc04917ce003c64882f51f0501b617a800f192232840cc801901ba01245f380610f9a3d8410f8c97193a)) (q (ReplayFast.packedGroup 6 0xd8c14c45d9862e17620dac1b50bdd08d6321823484070d0410140b78bf202da56bc2c915ad03b607693328023064400841cf803e073a188c291062136960748fe885170a2c8ce4da388ce415a6ccc19125953396672927c9b2b016c82c4b6987ae2da26c4cfb51b0f016c1fe44b78c5e3ed425b924a921f13ec4874bd58cae2462577c3d907ae2bba1cec0cd07392e9624c8bd492473ce45d24915922a248a6c2c1e71509347e0d490e0936326cc27c89b099270b0c5bb4ba98a06430a573cf391a522ea2556cc930a492a865508aac908b347c57388451b452b0e31a8ac29ae72e7427c8bd28f5700cc018802103ea1eaa6b4d1cb10f50dde55e8b2306ee2bda6a0c69d076606a42734d138c5a0b3c8dd4d05959e13e456041a5835206942704ced8676233a462cced11890f3623b83cc95a70bb4177816515a5340e06a824b19fd2a161668a8499ff0e348d24ac38c6e18e456149938cae264a67bc65d179d33a6649827096ef04745bb4cd9823a002a66ac0d5071a46f2661c6570cba2b3a65ac65d140d2426926811d12121be2658c107223132be2608cad8a76143a655c065002d289e32f865d144d1b867b186e099532ed40964ca785620ed2652c6fb2371325624f8c949947195c44b4ca1818e428a370c20f052209c212fc25f0dc21d3227ec58f09f9327e07c8138993b34646e581751bed326e7b191690bdd32663038df8992f331c2bc4c958c92491a5cacb9502f9324e7e7827299234a049418123130d31fe4c38591063514662c4851898ef248c27c890698eb00cc01081f498e7195c62dc65d17a530be24a84e69833195c5af414b82960ca21cac0c51ae50e4e1c9839501b50c2e17784ad15ad052e164830b0296041c17744f589ea22225f3c12917cd2d5e1388b5704e5305e31484e692332464277890e981b24642798928981704240b64bff838a438a5fec2d1071247a490b4be7824600d25eec38907652f6691a832c895b041c19442e1891a047417084ac977b12742cb4b8f821204b25a6c48f1f823f1a2a6c4cd0a9a154c5a64adf8cae2a9632f8b1e8ce3195c576425d8ce22a94338825d15bd275e55b8657156919c6338837713ae2ada5bac2c7161f08cc5874b5780aa07da5a9d1e7065927665588b3f040227625a5c2bd0c252c6e32e88f08ec30554248876096270b0c4244b0f885a12440aa91db0a3d1d863b091249187230c19d8882958f1dbc3c18f9a955712542cb415f82be0ac2551caa31556112c2248cfe95573a642278d0295533c140fb4aa39a0a3a942268e9a953f0d3c1dc493b9276219a542c2ab05e128de0b4820902ca4322510c0f5015d1f262fb8f588e171f2438544a18f921282377c7c90ddd132e3e484ca86131f2418441138f92044a068c7c901a1165e3e4859680ef1f2403b41398f9204e2006c7c90019283e3e4927e94131f2485d42b18f920ac2502c7c91c110c6e3e4831a93e31f2482d49e98f9247424efc7c9239117763e485dc93bb1f245ee49db8f9233a24e9c7c921e526de3e49018935b1f24780499d8f923cb24c3c7c91de125963e48ef281b71f2406d40358f9200d224bc7c9092d253e3be8f589277047445849098e9e34a2481c0af01ea184a2d1c5a3232d159e0aa856691a34b242ea48c98b2a492238dcd250e361de2463c02f1c2922fe1218a8500c522de0588c1b00aa02fa407c8010c5d202616c82cb0255200e0d788f090031f2476847ef86ce05aa3f1c10702951f862088e5c87bb0ef41ee47cd8a7614323ddce33191e086c73547b3842e316a3d5c12d05e11e9e60b82fd18e11e962088dee84cb025c132479d820a1e723d1c46708051e76289815a8f2306440d9477f8c5a0bba3b5cd951d061324745421d843a30ba3a1c22518911cce317836925751cc62488e1a868b195c102429985320d12394c6570add076639481d88e5b1cb40bb81751a811cb6005817319b11ca6661817902e632d2392c5330a76129238fc0c100f91c6e372825e8e23025c005470d81122e3a294c52908f2484a00bc575002d0e7606590cf07391c2e32484e3226a18b437745c98c6e172204ec465089612047d2809c8dfb022c043808d19ed1bbe6a791ea8947195c4bc44a18c5e128c25080348ddb0ea47c446dd88ce11ac2328ed28db7447c98685b28db3117c85146d780c611ec85c46d1893218ba367c6cf0316064c6c346cf9b5a3612363cc0d1832063460546bf848609ca356c47b1f65005e23280ef002e3fc21b2c1a106ca417a355c54d0a962d42354cf410c991a8e28389bb0d43076c0ee8a1c8d3f231c46684ef11911a760d283b31ed11a66045827b1f451a4e62788f68d1f14bc80e92708d17090c934467b8b1e17522f2c4f10922152c86b45678bca1bf42b3411782da479c08b84e68cef068c0b5467193ae2bb2336c4651b4d180607286008cd311ec21e4667a3ee0e72332c97f09f625ca319c62b0c5204660a2811886b705542478f3506b518965308965023a2bfa301cf212619180622584650cdd17d64868877023a22ea2f2c37706b50a1614482851c71178632c8a0485c336a417045db953e2aaa1a2c6270c5a0d122ecc11126ad172e08a816c8b9318e43198ac68b8f2dac5e345c599ca3cba23ac18b08e906e60ce81b8872f18ec1cb414385aa050a2dec18b248915ce07793188acf) (ReplayFast.packedGroup 6 0xe6a3bfc00f0a823a5c63a877f00ba0fe23bfc50f11a51a4e86787fe89e313c4349451f98b22a1c2068c5689eb13d444a44f1989e13c2260c77f0981003e0078181842a333c04092812192031c06282bd1a6d003e28f8a852502182c2868357001e1d0c68e400f801e147c542888306ae1434940860b057218441d7888b247243248c28109030204b42c0805b017e17549648527012213343dd87f091073a5c1dc82ed1e0e184491c88868a3f003c286851f0c0a17542d888d28a3f184c007888306ae14341a4832f057218441d7888b221245c48c28153112242fc2158527012223bc47b88eb091e147c5598f309123461428685d502ca4b248d3858114e9222e65e92690ba9220e74b83b90c22220c91782ef2212221e31585ee91070aac02c81f5025a173c2d6922d02122ed488492170c9504368b6810c90ff3024614817917f51e9e7508ea918cd17c672784151ca5053663d915d190104362f785f1012a2002007c00f021a360c6e28a85199e020417890c9018a0af42868357211e093c66a410d821a003c5429281118214341ab814d059643243c78109025a014c30586d1076a1d0c1b38ce71e951b4615a83af04960daa305cf7924c60ed20a6c50d06ae003c54292810c16173c108814d0c961b4444187438e8644b461c821f1c211d0e72487431c011b4654282110122247445383d30b56179417882c1225a22544488889110e224c56185891b61179602d8ca8829b230428683570c16003c9408a850b9e08441d785e505e20b3c0a68bad10d2247445387a7043634722f2c8c10a1a0d5c30582bd001e4a040868a85049e173c47686d90b560f4c108832f0236016c9298ca90a7a14dc31885e511ee12c632687a90e9212c48df45e5923a229c368889110fe2224449888d10fa222c2c482c70bc91b46368889a914f30e471684151c49226e453820111351b46368821b17f6096462846d19c0233cc12c8e408c1723042868357010a04342ea8bad1b260ed466b83f51b0a184c22f860b01f21b426c9c8c10a1a0d5c086800f057a23b436c83f50a6e361417885cb04bd3616173805b0f560fea68ecca31129335e286809099ab331c67388609727016c1fd48c1801e4a041dc82ed1b2a18446c686270c56448c98e410d801e371429287d105722a1490c8feb059643241b380530a1a0d5c85a812d021a2cd47039205135a1b6423d85810a62024426687f11c663a241128c8e801f0854007489d8b620242434cd9711991b4615080db0342097e66392b2801f227428682e5001e04f44348cd51e3a097c00e805d1c6e347212fc89d05ca097c286800f027a21a478e8cd52506311c36885cf1a3a059471b46d18baa192c6c285ad17261b42434c50d1b6e097c44e82e50a1a0d5c00783b51efe04f41d18c4710d214f40588c33034214cc0b54869913a0b94286800f027a311c53a4863831a05e42e1c0fd1ebd04f61da81eb03c6175409e838b076a0e340f481e3216a182c2e185bf166a274c5c9849901f209ac1b8413d975a485466b8090801f2274286835704be4a0c15c82bd075e09b415a800f027a46946cd853d0a66160495188c11aca331c43a886310ca21844348d9310d9366e2868d9b1b6f01744694d9b988e34762868a758122209a476c50d11a702445d6489d84be0bbc941922f07660d941dc826d113a143468f8580913b14242758829998e2a5212fc11b05d6016417492c31d2e2b4c6e182a303aa311c286809111ea23b4475889d11ee097c4694827963629d2403c0591e0a18bc265859103e9097e12f8d288fe3278c32b89e08fab20a441288070fe21f5468e8826993b39746f24c478b623272620c0e11ed52cfe59f8c470826310a59fc417083e3982495c201167d24766248e63082a39a23f0c7e11881242e485892b123a36cc47e4c9da1da0fea61bc031004204b2619ccc71ae2219c43583d510d12e4e86782cb09411b266478ee11a323b3464e90768553195c5a140e981d209f415486eb1f621b2484a46ab84ce2e4a0a5c2c90c8e0c941c882c90c8e052a114c229044e08846fd454d986a30dc2068c32899b153426686ab16b510de7158dd31c4238c46db8e350a2e10da66bc3f508be09ca5fcc2210fc31f8420d84151cb51f863f08e6097ef00ec01c800a97eb2fd45fc840d17ed311662b840d18b130ee61d8c44836f039c0db4c61883610446cd40858692433c04243cb8796318466b8c6489e3249c27889169d4b3a94632841318c53a9620b913e9d37333c10a82f29d33333c10a923705e218b42604d8d9e8a3de41768d8d05e53a2e90b8aea9d0727ac21689fc98c335ac2068c609ce303647d54e5d8836377a70dc2ed05de016477c4d959b2a0bca70aca0913be338a5e7d00f0b0113be27785a29767437c5e741c19e72456c08d83d3038123865cc84ef17650b5e6c1908d04ed044e0f18112847f0b5c11f88df86e24c0c10444f991be13e44704e098ba62b7a6f5c1dd1599379e16e86190c9937362c68d2c9b97189c689c5111a25221644385a31109370e6c282cb1e0e48bc3c781ef171d36e61f389e89b5b464494686129b57087c73a4233846617e47cd4319891e0c626d4c6571645369e3138d12979703bc5e54c178c46305a0e7c1c3039d368e0778da29b3303bc6cc430181ce0c02541c72915051fbe0d087ee8533))))) (q (q (q (q (ReplayFast.packedGroup 6 0x461c17585410a7a22bc2d8914b0b5a07ac2d083a3076a184c150918101220dcc054846123b241e42704373a302111c07c8e0708ba175c2f987ef1ae20dcc01f84970fe219b473344979afa37d47348e871fb237221b9cc5d189232146478c29191209f46554205827a14f42a085110a6e175407482e5001e0ed430988872302127c7aa84e08343068424b841108363ada0d0ceb318d61054758413d801e021407482e5040a07bc0f381eb0162126c1a4813d076a3d1c175853b05b616c429981a11e36184c2fb82a1240a035c6ff815306e623d447788f311d623a421685891d950e2e4958ab086e71f842f08d1c834316c42d68f4707464a1c07c8d3901b641e40c481a10ffd0a3e447888511290816074800f05ca02142ea828f03c607a41028612851f003c09e80e905ca0dcc1da834902ca3c6c1c5828f17590e2e06b84e51ce10a3e0748853027a0e2c07c83b502ca3d54274800f05ca0dcc175853b07ea0d247a381d5010a0e8c16d89f10a6642943f083fb051e170c10f886110e2242c38d88648b871b2436385c2851f0a3c4a1893f128a1d9c4a0438b8baa003c07482e5010a218c0f181e90715218e074813d076a0214429858101f226b430944a183ce126e2c683f0871742d4102c5bf07e104f61c580e905d60b940428349001e0b6c09e81ef03ce07ac2d680b1040a144445783f1230e0ed42a38f1b0942126c431908b1eaa13743c7803125f239c4888486397ee22bc28883a3104e34742f0807110c5178643482010bc224ca431cd911bb633cc4318d58893731745fd887f18a2095c7dc420581d204f42d6838b05ca0d2400784950a6a0814696862f0c62126c2f08657126224d447f891f118310b405b45e18cae24c410088688937195c2f0413d871603a417582e50692003c1d185d50c8a0ed44608511115e04f41fa8f4702ca214c61981a102d2126c8dd48c1801e125407485d505ca221e59a861289b32a541fdc83517d61044660800b07f605d4693438b871603a417582e50692003c1d1837303de07ac44885b10162151c457851109b2422c41444d989c2148c61943f19e662ef401a43738baa19149648595250e0dca1c5c00f092a03a417283f10b1e18bc0f581ef0162079c1a483e5230e0bac16d85b1250e430c29a84d9071639fc21e803102da221a44dcc051ade10446bc447388e611a463e488787460ed479385ef0c120e840c487ff975a1b243f085c30ffe34722e1cbf51846165c0708be90082170a3ffc21f150e1e9e20d84151cf1165e6018c068a3f35ec9118d6c87170ed41c5838d01f2274a1fdcd3d082234fa1f8c0e9001e0b942ea83e58b2a34b2074c0e90a7a0f9407483f1001e0fec178862d0c4e0b3c2bf83b51eaa139a1fdc50124a616cc31486230afe0ed47ef84e687e30f940748349001e13342d9853b24a6369c17843e581d214f41a483e5150a182c5d683f50fc2147c68e43e58a7603a607483fb0a822a1429b85410a2202141a4800f099a16cc1f283f113d200d430982f1020e13848c083b4899b18a43158623067e0bc21fdc349001e0fec178862701d2150468943fb8b2e016c266812d00620fea2cbc4cd0a9b144446944cd8a8203a6266851101d20bc429a83b5059e3d54313800f0c26460461744cd801e03a417882cf076a189c3168f5509c503a607484bb0a2103a61da8fdf0692003c1d184cd115e2a14929860b0e8603a402980b104a6165c2a6828e8b2f31e472f8e7d1c3a09f46d240e9915e494c7ef800f074603a42a6d1350b6503a63a185d5051e16d463c8e5f1cfa344407444cd825230b4007849505ce02142cb84c18baa12fc26044b3a5023c1c1d0414b98ba3a1c20a8e80801f44bc007814b195a3a621e8c7a7223a3d6c67f82088297052c042800f099a0bac25981e70b6207bc1e844b382961334172800f0a9a17542a084b30ffe440a2a6c54d17591e9e165878f1a060822266c4cd175913063dc84c0899b003c3d3854d099a15340a58349001e150444382b91b8a428c25f83b5018e031486483a0910f003c2a0854d183614ec29a84bf05e243242e58828908b181446447ff966a42d23dcc5930b651e9e29d84f08a9b153428780908a9b14ec007451f8a3e252c10f8415150d147e2a682170a3d13062d9862b0b2213020ecc1d904362112266c4b9001d13065f382f0892f31b42068c6e87a3125c657414b9d36052a1cdcea50f4d088620f84151a29052e1cd800f02964a0417682f30c5a189c3158887097e02fc2ea86050b99052e1cd800f0296017425f9283245e0bbc3ff82cf059a27a450783e711a1052e007839b0a76143c260812902460ba425a8e9702961a4c40382210b9e192a110c5d522da32f20a5c53b0a1e130425a812909e214d41d182f50abe052c97b858f0b9e32443dd83bb07a202441108407099a18443dc414ba05e052a449d2850879224694e82af24d1221e6c692d7076117c62f88c3e8737003c29d839a9107230c47b46c998223184364414b829617523ddcf3b13ca0ec23bfc917123e154c49b439b801e0e6c17984bf0736234c00784bb05e51b2660a8c1287370ee4007850f0efe16b42d884c105d212d431785411d2e07bc058853503ce173c15a824b0c96003c28784c1024613c44da855f02da1b9c36442218abe02442668ead1db6323c7718e6b0442) (ReplayFast.packedGroup 6 0x13bc578459589223ef22c6c64d0f521d742ca858c8b331974446833b11951656990864d0f521dc40ed8d3b1a4a33da26cc8a909b2171c0ed859489e7166448a81db114613cc45045e1911a13cc444458d8cba163214ed3150cba280c4f389cd224a27ea109d19104260a741da4497892e241a2e3c5c71355173632e8a0113ce168c4f745c793fa28444a389f7138e273c5ba89ea821b059408645c38ba6003a260c4c11259166648a865d124a34943b7878311ae228c47d9125123516560d28ac30c9a1ea432e87710eba16346928bb28b1b2dcc5d58bc917762c244c281551b0115760948aaa8aab2a1c3d38c448a9b48fc5b244a1986e0aac250454b97122e6c2008b468a2f224c0ec450181ae05aa26ccb7b17b62c344c68ad11782292c5ba8bb0899b330469a800a8983233446c82c7119a23fc4988917121a190c2c2848d0fc912ce97a805302b912c666d8cfb17f633cc659879b1a1907ee01e81fa8943167c77f449b827217ba24bcd29124511ce6118de908361e9221bc0d504964c0a1e8cb61168210b45aa439f86d64c0c1cf43cd88fa15a21c5c92d07b224320d7c1af10ed02160428bfa86e70fec905435b87e636e219fc17910ed0bfe6d9891e85fb2e7c5cd85f917450be65888b16837b06f458242e78bd2093a0dec1bd07022a7457142e585ca104c20f8c8285cb323420b8ed8859f4bcc13842b1a416196c514809716410a2679b8aa706f20df454d41af924e06bc47242659d7e31c420a8eb8845f200c46e4221993a3082102caa516c907668f185ec834b24d443b8917123e236449688ff0ec222a20cdc8770efe247c466890d06b623620c0cc4b0ddd05265b5819b0b8e152c5dc40e98cae3032007c181225e003a038c63f040202da007c071077205240748071001e0ecc1c8853b0c920b24078928325022b5c6548e1b00520ca44f2858d182e07642ac82b0829301c41dc80e9034a08140f78f45001e01c415c86930a7614f451084c30292088417784a124a608bc44187f113ae09947278e531b1e30fc1808dd684cb080460c8b5c845f1f841e586c905f2231443e8bf917e9088603882b9001e1a4c4b283b30c4e0b2c6a090e08293386c34e82cf0291069615c80e9001e01c4349853b07662b4c3168627059639c40d24205801e01c415c83b3056a0bb4259862d040907661648ad2834b0ae46a0899c81d301c400780e905720694940928301e20b2432481d90a22386c89a8ca883b31924164849519c63c1482041a580e20ecc03880e9001e069406b90e1056a12cc0ec822f245e0b2c2888e1b044244d4132422f80e203a400781a501ae438416581d908f208862888e1b09c1069607481d900e20ecc00782b50d260af406d851103490766074800f05721a4c15a8071092a076406b83b321c212cc165922f02461b2c4038623045e0884132c0d708fa157410485ed22f908be23c8221897613820ecc0e900e2003c24a82bd05721a4c15a80db03b20bbc102c6271a81076603883b301d20ad415e869301b6003c25d81a481d301c41dc40858442345a038d12f00e101de25e925280e301c403b85b1010a1504070c53d0a990216074800f010a01c4172807703ce07bc24d85ad0b6207ac1a48f4503aa0ebc151832f01c213a467582050fe24adc0ec919f11ed07663d487ad0dbe1b4c11581d904ca0e2a102c7e103421b2417e886883b328b41008a1e81c303a4007808501c216040c4c55b0ab22672070c07105d6003c03b85b101d20d2413690c3115e151c414908b0a46138203bc0e9069201c47a282eb05ca003c2ea82b90c22059407085410a7a144403b40e18572059430883af0baa19147a2826d220601dc2e685990b2a1b445d681a101c21444299816d07f621a4432838110f103865d6910302ca140429a816d09b101de03b862923e901de32291ba80e302141a4800f00e203841788077031214f46e54189865e0d2407483af00e20384864808500ee0bc416082cd0c160a2428890d50a66172c1e984e90546173c15c8611183648e44458a6d031208140ec886910e621ac43a886d0c8616249044205840a32fc42f418997d6217c0c48d2f0c9a1eb43698869045e21ca0c4c991132a06244b04289869203841788da7001d04f60ec8bea81c301c40428349065e003c08d82e701c20a2429e8511115e04f426683d30bca18c425890d0851303a41d7800f010a01c417380e124a602fc1a48a850c16173c15c86d105122eb2150c64304022302147ce8314210a263f081a10bc208166518937139e0e044e34189840230ea09ec4cd0b6503866e684c080e303a41a4800f0baa191415a861100e20bc4316862b1baa1732038c0e90c221754007864506920b9c07080710a7a1504288813c81c33de48b28d2d055501c607482bd057202bc1738611056a0ebc2ea800f0c8a0d24261820509d212ec288857f150a0fd43d5856b0a661734314859509ce092c22186cb0dfa06245d685cd0b2a0b9c31483d118161eac22185b506920cbc3f081a101c20194144886905fe0a3c10d80711c5210dc34a83cd0e56387c65b8e2681c316d42e6814d18461f840d08bf50c5216540c8847300ca0a2404380e107a2110c1e685551816307428b8c86840b191409ec13d0c52173209ec645067d03a6102813d001e021407482e503de079c24d85370692)) (q (ReplayFast.packedGroup 6 0x8f4897814b057218442f68df901ae4bc409d835b09424bc4287812b04bd04ee3089269017e42342c783e725ee0fcc4ef8ce30abe0e8c17a8389242e091c67286d3097e05a407d86e71afe37dc68c8d9f191e05e409d414b817e163c11e92270be63d8c108858f010a02fc1f392f707e6277c67183eb03b248dc287814a847b14d4042c08503b21d9a042c5d3042208f42e780bf246e07642888b910b1e326c04284f302971d0c972408583b244bc2a388b70422163c05f8b91193648dc28882f50712485c29390bf0c221d0c3f8891d0296229c1328f110109076629d821103b208f62c780bf1b8a015c74b8feb241a0c0c1868fb483b3173c2c792411936174c10880bf1e4214fc2c78533045a13cc91381d8845b0b441c492171c6e479c0d1832d0b0219242864211a25e08441558d69045a084415587a4845b084419a82ab067621ea108c22d0756084432b8ac084230eac1168781234608f46e290930572173c116924104220aac3d5423d847a0eac11687730b9e4904108865709b2165211ec7730756173c11692410422468c05f823d1836195c2cac9f516da25fc51e859517391fbe04b820119b91dce155822d07561dca30fc65d14710eae1d584fb0fde195c2e98ab687571ffc11687ef0b9e490410891a305560eac15c8dc5212618643d5893c8c33047430b43ab8ffe1fbc2e783ab0ba6185c08e895d07aa256a30bc61723ca19321d5c3ab0f52193430c863516ee257a1d5c6f30e920eac255893d0c3e25323ffc2ab0fde195c52e47ef85561fbc515822d05561fbc2e792410422468c40180bf047a306c32b87ff1375200e15587ef10f60aac8d187ef045a49042e7821110060ae46e290930f55200e26c86570fff29cc50e8a91012e08041a78cee847b0ae431e8dc50a4a08f485180c51a6d1fbe11685d30a2e195c31c864d0f521bcc3cb88788b2b08040eb809719b908b62e982ab0a76165411647e581ee09da116c2ab234608b46e28d830a4a4a7415c87e50f570d3c61846d3897202fa2cac65d172d0f3e31c8d23079d08b629d822d0da60d0419a85948da70aac3d5833b14b1115e19d8a56845b14ec32e88a30a762c6c29d86570cba2de43ff87ef0fca14ec32b865d1986075c1e786f70da61cd454a85cf08ae08b41008bd288af107420f84568fff14ec99085cf0fca14ec3f7865d0ffe19343d486f3079e330a3ffc6350c722b2a3f7c53b05561e323f2c53b25c91eae32e89b28f4f35a419d87a5868222b2238c1d708e11cae8ad89828d3f2a2419a8ace836b090c0da463da5ea015c0ae4621801e468a2f0c5d324a509461678207018e09422edcb5306d917268eb8ca104a116367b18d308a2f195c24b44d9815e381c4814497921e23e2246ce7b11cd0d6e0b6816b005e035412485168337195c252819b0556195c1a289012346328c95f800f0cae233c90e8505150a195c2e881a5842224cc43c88ab0402076c04b918f19ba01bc60d8428833706941608627092e13641ad858d0cb2236424689270a66066a246c63d070224b45628abb157e1a7c24683db0c42161c2c28ad9108a2b522c6c4d9092e14ec91444f3a47248b21adc49706b6170c1cc835115c22a642e9850d06ae3a4a1adc1a50c560d6c2d944d9892e24da260d2431c25125e15591a3068a179424b84b58cae12966768896892f172495f865712320f0e32687a90ee20ddc158c5a312010aae2e191a2834b069415583c305e20ac400785c3183e125c2e8842909d21302158cae106a20e6454c8937003a02c41588cfc894300bc2f78d3904910f0e8e9800f0ba20f0a24bcfcb1f3e3f140638d3687870aac17891d305da170c08d832f0b92195c48c864d0cba1ea43b8874906ee2b9c6948533175d0dde5ce8b990f4a27d2155cc2d034b069415585e507320d448d18a9915c222a44968e1303b62252155c5cf034906f693490bf049203646fc41a585e2192c0d285350f3e36240de812d009a003c299850b085106f617881a50a6a1e7c0de429d8cb628520dec39925a604b41558351009a08440de8a9915c209667098e4b18be086c44a41bd867208441a88399037a384c7258cfd18be086c395923304b248e473742899c86382c10d8c52837b176c14481bd0cae0f6c1bb41bd8bb62a840de83c30511069624b85470f3e125c178864b02520bb419784a1053a178427981a4853b13642e4858d0539128625a880e892f0bc408d864b0f3e474c29d812d009a016c250800f05da0cbc32584a5085213a424b84c08f4b34ec51e44978b9219343d487490ee2160c32b849715ce16944fa81db14791e7e2e191d2894b18bc25288c703a607621a1c88f0686238a3cdcfb50c851d9e2e988ae8ec316b4671475d9ece40ac139472b933e197c4d5471b818a2f7a37ec91f085a23fa19cc339110117862f088948dbf251c4f5809713551b464a58c43042e3162259c4b321911b2e21a80da8d8f2b1c692469d8f1e10dc24c469587aa1004687466d96422ce42168b2c8c873c148444113822600d22cccc7526250a762f085990f521d743c2829d1352269c4d089a5085a268c77389a48a3b055428e463fa1be18c686e83c48c170b1c41d45e58ba2003a2ccc5990c99171e2c39261129d165632e89c289df13bc32687a90b2a123c2d1879f0b0a2bca2cacafd0b2a2be2277cafb1602) (ReplayFast.packedGroup 6 0x2b3442486f717a61dd42e885a907ae2d6a0a0c53b033607540f9815d158227d416192db10922e845ce814102c10f9e32b865d15120fac29d91af14f22a442d185d107cd0fae0cd81d50b0a437c3b7877b03e60ae43098a5d0f9226ea1f3ca6909f629e2116c22d05650f3e2a9931e8787195c24643618cbe36a20cdc19b23450cd61b08341066a27021d5c78d06824b9215bc3d7056d0dde32e8a95237e1a7c30c419b83360284940923086c3115c4d7419b833602841978e968337028419787a70d263c1c0cd435b866637aa19dc0c1194d0c4651b816a861b03bc34b42ad85722ab20c9c1930e1906560c58194816f18ec05b41fd8cae227a0e5c4fb0c3106962c4931e82bf0d3c2ee40a1a23614fc29d830d0142195c0e5815f13da25244fa8a13023a2b6c11c8ca50ef1057e0af897916da2e0c08e85870405057e0ee82db02ba2e842c3889f0405057616d83db0b521de437d835a8143195c0e581a5061a05740af80a10a8607f465a82ad0621057e0ae8657061a072c0d282b90a4a459c118815f0a6a0c4465a81dd0e0619742bc81550d610c4632e8b0a82bf07f40af8cb5055b077415b83db237d057629f81cb0cae057429d830d02c227b44bc8af716da077492687d3067505860af816103ba225a0b0c2c5056e212415683db0ba22e720afc2db13a2189457f81dd07b644ea0aec1a50572459a050d16702ba028404780a502be27c436b862b1002058486042b180c61b5c21e41cba23614fc8da8657034a0c3429d8525001e42d414d92810ba234bc11885331b8a0ae40e584b3076a0e841ba80c50352081c2c082f109d21414160864d056213bc3d4897f171a055438283608397371429282b9001e14fc2e890b5150a47340e5415f848622fc1b7925d08f6057a0e5cd43040e43220d2c6571202195c186814b034a4a04188854306ee0c340d286570a0e0eac8ef865d196a262c04b83c30ef21b9437d91951f86072a1e1c65d0a0e437c7758bd30ba22c6a1d5c14b034a4a0418686570a760c421bbc657034a4a0445e433ba1be16a45bf83d90ba22d0a188d21d0a7e22f4480850706220d6c37b87750b520cec1ed89f486b7227c171433b907a0ab41ed85d106ed0c4651e895307b6047489d41a5a236328c29d81a4861b195c0a5892e834b14fc0d285e50cae052c1a7812f125e1a8418642ad87b60f5c5a4421387b616a20d2c2ad25ca0ab40d2814b0cae0c44349854303364324969872923be316c0ed865d198615e410987ef16f10c46394865d1986288c5e9850716250ab629d81a58cae4874651853f0622195c156800f150a052c49784e9119e069448043118cae052c69783c3125d0ab6188814b055a0c44697814b0b9a0c4432b865d1986288c1e78a48855b0ab4394833b1362195c6b9850721bd0cee32b8d730d42437a188c53f069e052c32b892f0d4604bc186c89f1a950ab63bc86fb0cae34149918a231b6a2a0a137cbcf2145097e0a2815084a318d4354424f85a22f641b6409d81ca027211ec4011a2908b6029825084234bdc05f84fd0275052e32b814b234107862c785f3193249a20ecca63164a186453e41bf92961b4461a4085a1c6485c7b180848297174c005c00b223504ee1f983e71c29002e29d8517225e173c88d853b001502168f383228017002c15c82ab001628840a58211027607640428511025e16cc94992652122325a042c2ab04220214005813b03b204bc0a58a2124820af415a85b3041e02042c89265212214cc0df41d9829604ec10885b30c46002c1d78629062218ac196909114420aac09781d90a22325a0ecc14b027608442d9862300160ebc31483110c560cb484885910b260aac0978a21010a0af42998081037f06fc2868145045906fe6638657012225ca09dd11b1e422e4415586030296002c15e82b50106083c1e982ab144214cc0b6865724620aac09d414b8016021410890e3179a2e443dc400b8b9e002a095c3f10c5a139a005c345225e002a071c3892429002e042821103b2002c92092188017084409581d90a220aac0429241049e48c404283a309b20aac09785a119ce22640058d511ab6357c02181bf04f6038c15686eb0dd21b0c34081e10132186430f414387123faa095d12f0296021410885b30c56188c2c98143025646cc138422d80be00d43ea865707f61f7a095c0850a66052c10885b30c56188c2c98143049e0aac097822d003a02c403f812b0c4618cc0b5855b022d08b6299814b042202142d9862b0c46050c155812f0b6616442c984d9239a020402f87f70069050e1c481430a660ec42c6822c829744bc5c880850422052c13885c903b30e241da414b98360aac301814b1e422e440428211239a020c299812b12aa08b4127412b8a1a04aa0a5c085225e47348518dc50b5644bc29982ab17220f4c0ec8657246e486c0a586350c9a1ea43a489ff186245a430941d9810a084489784d90a660aac301864917220f4c197923703b20c1416885cb0cae04ee0a586350c9a1ea43a4813a83b318bc245869d0cae052c31a864d0f521bcc3a489ff095628f453c81d71489052e1378b9d0c2e2a4209dc9ff027a21e2095c2ab19ce22646af8c091aa208947a4408584224bdc05f858f03b202141f583e707e6277c6718c4f0b9e0aac0ec8211017e02141f5858f07ce4bdc1f989df19c6))) (q (q (ReplayFast.packedGroup 6 0x16b42e68501006205a40b680c51f9e09cc8d3817c84e71a2c121861104e51406221843d056214022e6c6ff1d0a2a2c21e45cb83da079401a4381926e0e0446c45c986a2003c1a745c78c5e3c1408a8a0e8b53039c03c45a39c2e31947298e9f1d56086c55744b18e861b7c25845978ba6165c2d9908d0c25165e77b86128b2b2d745b285f916c10c563a283148997041c7da84ca867302d419c8ae08abb086461842c387962b7a0e1cccb058506f60e181bc850f0a1c6848d0a8a9b2f0c564820113f9151e88486128a3b28cc943450788ca11243da4315881a0c5227ac03f00ea47b40738dd8895f26f44e4448d98da104c637439f873e0a4c8d244379ece1f9404043e7886e05a43c7438b97d60eac20a8834868715040a541df83be22a212fc5e90c1d02d605a8029065e097c1f380b50f8e212a12fc0b50f7e1f2c1a087c0816b097c2e780b484bf078c19780b507160d0c84141299e7e1924164849519c604a47a1825e86873cfc02c81e704be0c6a05ac38b03c602d4197848d068512b685e8fd504e5123694083c3801e0ca4093438b8786173c05a834303c64a0c007928107860b24197832907150f0e89783c30ba61232114ca0d1422162411443c3865e078c24684ad0a0e0f0c429800f0a3a13d42d886570cbe12ba27ac48d03c6141c19784ad0786147442983570a1a22a427a88fe8a3b078c29d8516878712342e981e30786144228bc00f165d144629e90d089eb23dc48b893110ee100404b8d14847b278450689f70dbe13d411e450fa5022cba283c1e3065e420a282cb6f09da2d02257cb27166e2cac4b58b1f108e1a5459144ad83d6420a246c48d016a0d0e1a1892c891b078c164832f091a14ec05a8a8283c7078c1978e9706790fae2668835081a0eae3968daf0e5a331469543459ec6083c94980c719d10c8e7b1920706d5034606885b2829b05343a842ff93be1bba12fc6290b2219244ef825f006905360a6841508363b12173c59303ca16ca0f1d23103c60cf211ccf69146615a20f1d12f03c508a64fb8a1513d627f41e78a10839f4a4c0e7820e82330b5408c41e3865e078c114853d07720af405742298a76078a113ca7f12ae286c5388a5f11722a4c28e40af915223fc09785f5015e1c4443b422393c60d0453441e3875643420e1ceef0bce0b9c62a415d8386326a068c05f141102d611385a1016a00ac00d832f068a420c0fa885d0fa2207a05ac2230a7e02d411182270a760faa05ac15d065e089c05a82c90b4208a40688ad2816b02d40aec53f044502d62568223095e02d41a2811b0a6614f429d8997126a23fc11c8b24816b12bc2568223044e0b241a285a1065e141484181d503d2078c05a8623193614f429d85331c3630dc0ae83231b0e410c77d88ff0baa10a427482ff12191416111822705921684197853b15a512be11382c9065e0bba14ec29d13a912b6111853b0a7e0cbc11382c90b42123674b8ad2874f048c2ae438b8c8e1232194c5d10f75049e1c58e97001e0b24324832925024ba494180f103ea07242a28127059233ac214438b85921924194928101e2386c24a8e9720250c9e58a8995176e2f141628730810b0e24042864717f90c7651d811d12a1089e11383451175089e111833d068a0cbc11381dd045214fc2fa831d17ba236218ec90d0b420c741d386f90c3616143a784af12620e2c2e888f6845314ec1114227868a2252111c34521a102d605a9207095a484205ac327064a02d43f1421da39a020210cc219045208746154219844608641138c3c89f7226c2cb44f7829235fa0e9c1d3088513be1398277038a038a255c3d914d512966b38b28859f44741674245893604e412286cb0bd912862a68be288af14fc29e819a868b115c2d092310592446c19783450a7e2b4a246cab9020e48421e1c00f0785122e38c83dc8233127c08c4457865e3a5c1e143eb8c8e0cbc79f82c91c362b5c55c85c117690f9e29d853f15ad0bb68b489e50c25034632482c905da078c79f8c371c36034479d832886ef3c348f0433581aa035c3074319a25e0482161c4cb045700cc8f9415785722a7a0a0c1f30141048632b84a52346195c0908639119d04860a08121066a003c32b82c30cba330c29b8a07177e0ae485a85f70ba22f4c2c285c7078a1d1c3be854102ae46fc18c8b0a82af42d430387d10486055c92f412185860cd400786570cba330c2e88a49140e2f4c0ed85851a760804090876f04561dec151898907890cd60a08541066a195c0a0853d0a6e0f9c32e91bf06ee1ac427b848f0ba2281c8958d7287cf258c682861915810d8629e8a22866b1e34161c53d0281055e87589f08283168488d81410cae24020a0d1a30cae129429d86571b2e05040cd81d502ae003c85a85d10bee0b0c4fa863f17390b0e1ed85a9126618c444b41578282003c0cd8c752626195c6cb81d50ba224cc2c290df02421dbc3bd82c313ea08040ab83c485870f6c0cd918710a622ac44b893310f2025c1008cf082c30b2c12190c105624c0c018816882bb48bc97782cb11bd05060a0836102820cd41f3815d0282066c0ea81610586195c5f88b8287cf066c1f38605216a07ca1f3c141066a05740a0819b03aa058416188490cae2dfa0b0c657157905760a0865714e505068d186571e4a195c0cd83e70282075432e8cc30586) (ReplayFast.packedGroup 6 0x83602b80f501e6394c10681fb04d645ba0fdcc3f0aba07ec6fe4025804a083633e8745041900967298469087203740128486841b10e4729846908c500966eb80f3187e394c21c80dd0e7e3e8423b80f51c8a03cc61f8e5301920a0413d8e591c7217a4012843f00660eec10587990b6a0832012c0f51c8a09ec71c82811cb203cc61f8e530146116c2038e4d0aba009223dce5308d210e406e907308f511fe0ba8dba88f710e4295447780c21cfc39d8fb10022000c03a446b8872394c231c0dd090d11662098e4e88a7355c221c1091ca110e62058e530be2393c20692371c990a662f482990c1a2cd470343f9878e1ab421f83f91c72175c2d890e91bf90d2e0288435088e112c72883c706960fdc25e8d56886b451c78b8dfc86970d2c8a785b11bf904260b881751b7604248ac43f58fc6363a1a5c3f90696111c8a68d5687571cec8bb43a389da13421cfc3330f2d0e1e13d830c87070d2494086ab076d0df605a88cc84cb039c7b641998816003c16582c907322a64132819909190d16165839e86833ec4295431d927623aa127c5b107e909165c58b7107aa2d5210bc21713e6251c36f8cd8842f0bdc3a186d103ae2cfc209831d042e3572099c01b00521f7441987fb107204cc08e851e847b14b494441df8116418a0dcc1b903be309c2098c2883bf105420b8df4837337bc612841f1be1066620f84171d6d058e7558c69082a3a8a024c5130abd008e93580b5009203840f980230142052629e911a804706e487192170712008c2f4861305a247c44ce8163049e09142f5926b009203840f982470746077c11e81991c6a0d0429d8ce302910d0609785f51aa908f629391e70a22386490990c70efd06661aa85d705ea08f40cc424fa3e233e44ce8612847b0a3423b83870caa48820ccc28d06aa175c17a852723ce362c0cc83830e261c5411e846b1c5d08f6168824e8373091487180230bd249ac02480e103e6091c90b838905a2175c1d180b505ea032406b846308f210d421c84990142479c0ef90c7047a052471a81b91c310cfe29f90d083730d54146824f0f261c3c1c181b9031e3742127c28d0bfe17f432a85b51c4e0c8c2dc8e028047008c122d26b009203840f980b50a8a14fc05090d08047438c12382d125920c8c935804901c207cc90b838906aa02d417a82450c463ca4011832d049e479c26185130a6a14dc291812f0142077c2fa8d4d1aaa354c1c387690aad09162f683891e5508f60f9853b0a7a028405740e18712163c89780e11e5617b20dac7430479038687185e91696485c293926b00922864871824705a247c41c481b501ae10f42e980810a82116407041b58b1e0b4424c8245170e0c8c0394049a1c6003c1a485d325dd009e2c78027048602fc0da80490c7908160078205001e3682059c5c901650cc61988b50849f0b442c6824e8663195c5a742f7914e388c20f841318690b0e00d871e84472fb45f9821717dd07962e981e5029623da0f2c2230b5a174c2e7882702fa28645ca815d0a6601ca0bec5b1225e173c0f283450a6605f47fb80648447174c111867115d5088e16181d50ba6173c11185d311ed088e32b822316be18d435488270a76125a161c5d325d6299a145c07300ca174c897817d0b623fac7fb81d5016a0a2c10a835307960aa658e8b5516ca299c4b88aeb02aa3eb2145c0b5042a0d4c161426196ca2c741bc8aea827b45ec06cc353079501ce032912f012a2864221843d0b1e036406480d7093601cc2e68ff7220d01ce0328a1908864a2421e80d70ba644bc45b814b017e01cc7fb91e7041205a424c90c71e4214ec0a484b909e213dc68c833f1bed01ce50c843d0192110c05f8ef50296163c04a80d7093603642e9912f116e39b412492410a7612fc09e40658ba644bc04a850104c207542d885ad00ca0a2c37f8443251210f406c80c901ae1a4424d8231220e0db416085c900e628c41e587e103420bdc4cd8341142d01ce198837d1fba01cc15191d880e70aa404b865700e629a21bec65704450cc61e581a1029a194c792428b8ba6172414542bb8c22099c934428b80ca02cc8d1406584c216c428085d30516032421e844114320aec2e4806485073a347258e8f18be39d401f827d0822087c7cb406581660cc42e9912f06fa424c1398a991d1a36fc7258e911d1e33f473a8ddd008a019413e8282851709842d685b103aa14042e9912f0b9e02543488fcf05161bfc221843d01b2035c23d849b04623f6c883805906da0b041d5832f0c260a8c229838b0fc225844c88201128d0eae1d983aa88a728bc5338b4112e2025c03943ab86620df61e5917a851709842e986910b62173c145834d06620f2c55a8b6513c22c745ae837d15d10a2e89786f1055a0ae42f4861284c344bc2e7814b244a02fc6fc80c908f63bd485182610c7a37141a683311532168c74a8e4b1d1e317c67e84c101ca10541454261a44a02fc2e9912f1bf2032477a81e104620f4c0a5842b0c2e06f492085c9112a157415184b90a762a5422983ab012e115439c8260875729c45a08abb06660e6a09ec3ab027a2a521d5c94708fe0eaa30bd225017e44bc6fc80c9078e052c28089db07e602ba280c5d3225e173c8f3817d244a163c05f8df9256a0f1c0f080d901ae14040b484991e421ccc32584b909c1179e2ae889482fb)) (q (ReplayFast.packedGroup 6 0x394c82286c10e8a042403483c71c9e39442258da28213394c6eb80050006044482286b90d0215ec01e8c3f01e633bc07b8e4501ba413404d810908960f1c7284111831e063472580fb8bb2363a034c0f319de0014313862d0182010c0208dfd1aae042c03440ed82f203ea01ecdd70222363c0c6806f00c2001472980dd1c9e119c11280f500ae391401e8fb10d3238e40e880ed011a02247288dbb022a0032076c06f1bae393c11280f51c8a01840888d8f031a394c2338057007a3ec400180ed1c9600640cb8e58807b01bc00284391ca6037403a81fb0076071c2d8803c81db01bc6eb8e4f044a03d47228e5308ce04446c7818d00c2000c1d480ed0d6e06dc2b583948223000c00281112231042600280c70182094c12d82571bfa38e40e3805d13ba092205cc5130211028e002862b0c4e18b4063825304ae02e2001ce530986000c72680a3187e47b43398721070a393a084ce0f1ca1028e72780031c9a03cc67780451ca6113c26183850e461cbc34080a28007394c00b800281731ccc71c40039ca6000c72a8e3b187e01ac6eb4003800613a400286270c5a138c00286270c5a0c5c08891ba8007000c6eb403d83ee0ba46ab40039c9600f461f80f7076e000c03dce3b1ca9000e01e8c3f01ee39141d4827f031e000c6778e530af6021c3e18c40807b063c0018cef010e130c00284391ca60374030803900d639542bd803d0cd619cc33c869b0eda1af4142837b08ea46a409f8dbb02e2363c1b49090800710e472980dd01e603d461f8e451bae0ea40c7806b1caa00f4001829880d706b4727403d8af6404433540059ca6001400bc4671c9d00160028e5500f630fc6eb8e530af641d403584c304f639346eb807b187e005c72980c1007600f46ab8dfd1c9e0c046c784dd09b6132a035ce531c9e119c0848cef000a395403d8c3f1bae03d47228017087202e43358003053201ac725429980c203b41d540b99ca6042467780051caa375c2bd80f51c8a005c06e86790d7a01ac05c8e4a80d70324807853300d509ee0848cef004a005a126c4651ca104266eb807b187e00e40028e55002e10e4729857b0cd619d433c867d0d021af43a284751b760424726827b088e112c126427b8872394c06e80c5229a026c2408d5708ca110a084c07b187e001472a8039087219ac33e87450cea1a04729857b002e031422790470a0e453422940fb8212355a03dce4f01e633bc6eb80051caa005c72980c100f63934028827b088e112c72883c70a524a4495a823d0a2636ec0ba818b0532056c07d8105101e363c26e911885331abc3a2857284f7394c2338dd701e633bc0028e55002e10e40628da30e7e1cf47d0872f0d0245346ab80a30012100c26184c907e9028e0798cef1bae45346ab80dd018a026c051817102ea144c0cac2091b7501ee6eb80f319de10e472980dd089e01146d1873f0e7a3e8438e868124ea0f74488809b1b1e129c6ab817122e5001600b8e4f00f633bc13d82991c9a394c22780f71c8a10e40028e590a9e1cf43408434800b019c7298467089e0654725843901ba00148c0900f0ad6130c2408563070906566eb80f71c8a021c076867f08690016729844f077a119c03384390a2606546dd852d1ca21a3c2618004832b0114729844f1bae03dc722843901ba05d43628195062609fc07d80ff094e392c6ab82df009a04b214cce3b04f500166eb8e5308ce10e406e80c5072a403c2b5851309021cf4353872f0d02028c297914d000a39446ab852d021232c46dd86cf02b509ee03d8e4f002e375c112ccef187e394c233843901ba083435d873f20de3934112848108ea111c225824f9b76093695c8e50844b15f472940a381ba03148a6809b0a5e114a03dce4f002e10e472980dd01e603d461f80251c9a015c03d81fb00ea00ec6ab8421097a093c0518c4680f7394c00b8e4f004a3934233843901ba19cc33e87450906121c223807a835b130c26b83011b1d01ee2b587210daa015c6eb80f51c8a03cc21c80dd019203140608421044a39642ee807b1ca210cc2d8814b0aba278203dc2810e42019c21592a9214e01ec2da81ad16322c7a112c43901920fe47288395098649c2105c375075203b41db8810804b03cc61f8e4f0872037401f80750ce619f47d887451ca61c841c284c31bae03d4722846700ce10e406e928b090e39442b580c31b7602240c580ed00321a647258e59053238e200bc0171ca6395c2ba8dd6802f395c727801719de375c012808700ce394c234843901ba03240c8820b00223e8c346873b041a3e742408c3f088e112c22780f71ca239347228051084a0fe2105c0251ca611a421c847b187e03dc722827f04f6392c71c846b0e7e1cf47d0872f0d02082c72883c1089649c4126842f099e36ec2898d8f06ce05ba105ce5301ba031c2f48225228e37f40e290b10416094c1b3847f013d0896223844f0d5a0f1c72640259cb2009472280f7187e375c21c8e530d9a1cfc106c4390681009604380671ca610e4140830d1bad005e72780671cae10e472980f51c8a375c0128e51011a005c72c82810619005e72883c11bae03d472280f3187e019c7298e57087217dc00b820d1c99005e234803f0a0e112471e873f0e7a005c112871d0e5e09ec1ef86c7077d0836728808d1bae03d472280671ca610e410683871c71) (ReplayFast.packedGroup 6 0x303c72289ad0532392a021cc3f1ca6375c0228e5700223934012840b02e200e40218cee807303bc01c852b0cea19e434086bd013643f423a8447049d010e0b88c3f00d63954729817f1b76062c82286bd1c9e405c2618042808b01ac72a8e53000201140b8809f1b1e1e5461f8dd70172131472740b98ae21af480b8e4e813f01ac72a84c7026e394c2b68549013d0116729806b1caa15b42a480111c9a016c0228ef91b1e131c04fc4e1122502760228b8f08fe21ba03cc19101de1cfc3a084771f621af42958079258206dc67782a71bfa09b472240119bae0f4c0358025000200446c787950851004604e8c3f009a004204ece5300d639542bd80ef004a102c8f686790cfa1af43a282fb02e2028c24440198002006413f8e59135a392a035ce53000200fc04e8dd700d6027a051c001088e113c1038cee813f39348f6867d0e8a03bc012840b0002027c67782070afa111c244409fa3da19f43a280ef081641bc727406b813a39340b8806a813b1084012409988423932012cdd7004a393404c803d1ca5026604c809d001e08bc433409d8132011409740998002494461f80251c9a05c4729806b830a41dc677406985d2447a012c069008a00942758e5480d300940228508804b00940848c3f1ca6009472784151bae01ac72b857511e100962618e4f1caa01a461f8025088e394c6eb8467082e368c39f8fa11f62100c004866a804b393c20b80450002492c1e38e51004a49c46778727214605fc35e8dd702e236ec0c590451ca501a602d800100f9011672984bb1caa011403488f11ca612ec0308e5480d3000420c841f1c9a30fc02d807c808b011425d8e551ca6393c6eb857b0086244a022c5430976393c2a084c30816395472984a70002081c67780451c9a109461f90170eb213fc030c57b1bad01161c28045089e122a021c4c50992395c6588d8e807f3e7c61f403d881a393a012c4171ee614aa00bc0e52616026a008c0011df5001e2278312800b3954001c427010200060008cef01e630fc07a8e450006395c6eb8e530872001c71c800504d615742d487b70cf9001e030808b070d00160008cef01e630fc03080f51c8a000c72b8dd70322394c2ba8469000a18ac313862d01ba031c0e882490e660d8c6dd8e4b01120ea495740018006395c6eb8e530aea11a421c80dd010e0094240873d0e761d0434086bd000e366404d8001008600e40088dfd187e40ac72282a5013d001e00b8d571bae001c062817102ea0652012ce53089e009472640179ca6000c72b8dd70aea11a421c80dd008205e400b8e4d004a42b404d4025800e394c0648447089637e47284007800e00946dd803d19de05d46eb403d8006001431680250a6e14d42988dbb000e05c40608dd702e6355c085805325a64c4417482cb13d20b3421d822c804b001c0b88e530006395c2348005018a04541b281671c960da40ce8e39004a33bc07980f5187e39146eb85510aea0ea435e81b6804b0014003817106ca392c08a80c502ce0da471c80031cae0674729846901ba009472280f7187e018410692b0804b00140038171022a03140b383691c72022c1b28e4b050a000c72b819d0546095c0128c3f1bae05e40348d56804b394c0018e5708d2001431586270c5a10e406e806f00c200e40e686010cde1574728844f0b8e3932003c0071bad005e22790ad208d001e0018e570322394c2ba80dd0366000c72b8e5308721edc3604003800a10e472980dd0006375c08880071c9a00f461f84f5007e19cc33a86790d4a1a0435e80171b76009482381b1036633bc2b580f50e36391428983a902b6392c08280fa804b02646778007004a393200bc0071c9a10e401e8c3f09ea19cc38b8017000a394c062811502d2469c05c4099800e393421c803d187e13d43398717002e375c0028e53018a05d40768dbb1ca204540b485131c1d00f600b8dd7000a03140798cef007a05d40bc8dbb1aae417c034c04d101100f60038e4d1ca603cc6778017000a000c6eb8111208e19fc352803d0bb20d948078d8f0f3a36ea01ece5301e633bc0038e4d208e1a1435e80f71c8a00140018dd7022203748148e4a802f001c7268dd70872394c0b8803d1b7601a407b80f31c8a33bc022844f208e151434487450a9e396416f8e4b076e0ea413f8813002e1b12034c03d1b7605c40038e4d000a000c6eb81110872394c06e8c3f09ea00fc83b86730cf206c467786a50d7a03d40d98e450ad60ea438d8e4b0a2617640ad81051b1d00f60b880071c9a394c01e8c3f20ee0094677403d82e2001c7268dd70872394c06e80f701e63914677844f208e028c34386891f0e1d142a78e5905be392c1d49036800f00140018dd7022210e472980dd007a30fc07b80f300a239146778087000e39542118e4f00ce119c034809d0212355c0c380410146026433f820b0eda392c14082df1cb104262118cce813b375c01e8c3f00a203cc67780071caa01a421180f71c8a000c00284391ca6037406280c7013a17641b28d8f1b7605641a5409d9c8a375c72583b712cd01a600280c502e205d40bc8dbb1aae423c25e91c4800f00f461f80f319de03dc72280050006375c08884391ca60374062857b00d205c40ba80ed1b763944051905f08ca02741aa83690002001c7e98e3880d300f461f80f319de00140018dd70222)))) (q (q (q (ReplayFast.packedGroup 6 0x11240088481187e1cfc0028fa10f45001600384c50009001e0018e51000e1194729401382e201148514007800e39540048d571ca615ec0098c3f007641d2009c0071caa394c0018e510012355c72780131c9a1124036801880271094009401988922442009c0170079001e0038013002e00f42f840138012355c72b8041187e00ec07380750cfa1d1433986a50d363ec401280031ca2393c2368067011a394c00b8cef00ae004c6c780fd031a3e543b68019034606a46dd8e4b06fe3f32009ce57004a005c6778057011e394c00380130662393c0018e5108da0f040048d57008230fc01d80e700ea19cc39084050c8219f43a28fb100ce13a40468001034e00640c58111031e36ec725810f21ce26b418f8e591f6a16dc01a81bb0cc6040408187570925006604780031ca211b4033808d00021db413c801901b6391423e8e5903be38e401c848280830094003806a807f360c61f4025800639440098e4d007e009439e8e5301de4a2a01fce4d000e000c7288e4f08da00246ab856b1ca603bc2248011090230fc39e8681229a00f66c18cee804b000c7288e530e5e012470740139c9e000c72880090026355a003c421000d004e26184d724e200fc6c740079c9a000c7288e4f1ca603bc2248427187e47b418a867c800700246ab8dd70006001c677400388ba375c0128e4d1ca603bc00984790005004e7298dd7004a393400980091aae010401e84c309ae393c6c78467081a415401fcf0b1bd900f67278041002615fc01e8c3f015a094c84981710096394c23380670082375c07780091aae030c6dd808901fe062c29c8561088206a47258f711c7217a48868e591c8a0a34376403d9ca6119c0128e4d077a019c01e80410a92375c07780091aae011c21591ed1c8e19cc39086a5070a190401f856b018636ec04480ff031605cc08f815b1f9a198c7728491058a162c3af403f9ca6009472691ed0cf21af423380670082375c07780950012355c000803f01b609e4021814f1b75010e044818b02e60992020cdd71ca603bc0128e4d0007395c0c88575000606cc0b89093187e106c03c86cc8007009472686bb1f6247b461f8003002500f6012803d1c9900e6223910c804b00246ab8061004a33ba009c03919de004c025807b1cae39540048d570002393c26280410156111c22d8e531c9a0e1438c8910808301ec72b8e551c9e00246ab80411b7603fc01c8cef02e2010c0308e4c802701ec0098e5680f701ec01c845d19dd01ee0048d570a42393423c80411b7600e46778e5500f60084025843d187e144c20e85bd1bad01ee2908e4d007233bc00080ab02e2375c0048d571caa01046dd80ff031609547294041807233bc04a80090002010472b84790a5a068c06d807b02e2469c0b5802f003a00c408a922f0152102485b823b135a0a4c6268b5680f7394c72a803919de010472b84790a5a381472680091aae12a4023807b1b1e375c2bd8bca80f7010472b81a30a5a11e404a8001021e05bc83882d107260caa036c71d0e7e368a020ce531caa15b40208dd7032203bc0d986c10e8a11643664041807233bc72980131caa15b423481712126111c22d8e4d08320104240873f1f42145472740419ca603bc6eb40398012355c012c0071bad005e0048d57000f05e400340139caa00246ab8c3f0076499c72940079ca603940048d570082009472a80171c9a10642549047000e1a0c009806c802f009472a8e530012355c0208e4f0826119c00b844b1ca20f1c6eb84670012355c0208413002e112c728844701ca15ec2b987410d7a06cc23a81911b7608f472b40259c9e394c0048d570082119c0128e4d089e103400b4025804a00042118082804b394c07280091aae010461f90771c9a17c429580250ce619f4223844b0d4a1d1472880391c9e119c243856b00f6395c06192b51b76144c0cf8dd680f71b346eb406188b600048518543000201ec02b845b078e174c1fe40398842394c01c806b187d00e607280611c9e119c0048d5700820f1c26180750ce619f439087450806004c04c8d8f09ae395c6eb80091aae05e42ba80388133405c7848467088a454c6dd8e57201608f203dc45b21b2428a035c00101050186727841300f617c2021c5151a923ff201fc0091aae069c0d18d8f1bae36ec0b982fa802347b47fc85068013393c004853d0002010c1038cef1ca601ac72a80111c9a103c02180090ad6000423380a301ca01842408c3f0e7e1e547d092751b1d004603580091c9e00fc0088e510a42160201fce4f00d639542098e528023000401f846d0086000436c8cef0a5619f43a28e53001215ac07580990022120204cc0431ca60004103806b1caa00242b580eb083e0112035c00100123e7c61f8e4f00d6394c2f8846700c2393425e853d00c239340758043001215ac00090a3249633bc1e3852b1ca219f4225870080d7393c72980011f3e30fc233809900c3010c004856b014647b47fc87b4808b111c22d824d090100e606f852b007219e472b86bd0f21010e29f8008804b14ac06f8fd68013394c0358e5500c20022008c44b19dd00260088e4d004a10947298dd7008a395c0088e4d00b601ac72a8025081630fc0218009013a33ba004c0ef0002023c0fc8207088e116c728808d08ca120439f873d1f621cbc33592c1001237f4218826d04d6) (ReplayFast.packedGroup 6 0xea44b54043804e010402e800d009e01540f780310ba64bdc02180f9027214cc01c833d0279010e013800d0b1e008494390bf0a6610f2020c031004e007c00685d30b9e00542c7814b0b66326c028805707e644bc1ab850d036900c6013800d0b1e07b42d9805704ed009e2e9807f004e174c0188204807f003c0a5917a804f009c018800d0b9e174c2c7912f116e00fc0f285f31ec63f6c0a589e1168228bc5338971012e075c1118cdd043e338201fc027001a44bc45b86130ba6005497b853b007e14342c0403f81f226b2013c0310a7e174c00a8331004e07540f58533007e3fac29d8e9706ea0cbc02080430cae25cc5768b49121229a2021c97115d6299c7dd8b548083003429d802703d6075429f85d3002a0cc42c79287046e010416085690b0213a488280430cae25c41708a66808725cc1708a68807f14cc01381eb03aa003429f85d30b1e2d6401f80630d7e08dc0be80ab05a246b201fcadf0551009e29f85d3002a0cc42c7814b0b66009c4b88aeb16ca14cc5aa81e102aa154c24882310a361d946d08709001e42cc53340318ba600543e680308073163c943800f0082010a018c00d0c2614ec299853f001a174c2e780150b1e4a1c97b80910b0216c40f0826f201e15a40d3814b04ee3d8c4d683570961006647f92a510ed00362e98031003200542c7800d057228642e7861125da00e4934801f003a48e401185330e4a01cc1b18cf48073006401882b91432163c01c853b2419003600c80310b1e003401c85b3078e14ec1fb40398c2249a415d8fda801b006400680310b1e184485c8a330a660112006c01f001a163c2d982bb09e500362e7801d003e00c400c858f2476005400683f3039e13cc299804501ae12b41d680648063163c3089269002a174c007923b0062090c15f85330a7614345e740318c2249a42e9800f2212052c9734015807e005400cc611217d0056299803f003200e429f80150b1e011406486d70c0e173c6d688b700e628cc29d85d30b2e14041d780310db602bc0f1814b0fb216c41e58866808b163c21e8df914320aec2d9403f807214fc00a858f250e00fc0228533087a008450c80ab04e501162e7803f0b1e4a1c00c80151b5a14cc032843d235a055c50c4041871a0ed201fc03f007214fc2c78063116e173c00c85f31dd2174c00a834f010201040a585e680830ee47748040807f031401c853f0b1e018c45b8533250e006400a92f70a7603e401f8045067a0d348d680310db638dc1b687d90c4e29dc0a58d74806300740188e852419011697b858f002a006494380c502bd00fe062862d02be2e9200cc0390a7e00542c792f700460b44324862f1a9e337c15885cf116e147496885f3217e091c7b18611030200641c980f900a2013c2d940398b1e00e42d9803f0a8e49a201fc58f0072184430486070b9e00fc29984fd0c9216cc0ae801525ee011496884d50c5e036c145904306060ee2022c58f0b664bdc73f92010b9500fe2c780390b66173c0ae85d3002a00fc19e834d073214cc03285f31cfe442412981ed00fe0e6414183cb04b900fe299858f1a7200e42d98015007e035c1a78e97008739fc37f843c807f163c01c85b30b9e057400a92f70742019485f8e7f0c0e0cec09c40398a76163c2d885331a7207840a585d307a644bc00a92f7248206f416b803f0ab615fc2ac92b5136e42fc13b8057241a010c1d080b315320d3419e803918bd010e05a8d4f0e160c1c1cd88f6807f14cc0f085b1248206f42e982d7002a44bc301814b007e18448b082b9217e0cf46fc80d7095a07942fa8353180100fe29981e10b6249040de858f0ba60b5c00a912f0c0634e40a582770db2015c90683c90bea00fc05a8d4f218e0c1c60088f6807f03141d080b3069e0cf454c8d60802b174c01f804303d6173c2c7815d25ee0c6c0f381ef001e16c42798399067201fc1a88001008a00546d58c5e808b0e642578c5f1d1a3a3c20887f0808700fc2c7814b0b66174c007804507322a644488043067238ec1a882588087010c022c58f0ba6003c2d9803f0592192466f8ce3096e078492083590379010e2c7803f0b9e16cc2e9800f029624c429f85330a761e7c0f09241037a0b5c0cc8b55163a2bac4b88ab50ace278201fc53f0b1e14ec2e1803f219217842d9403f8596079c97b858f03de0fc4191831b0a7e14cc0b088b7007e46140218370807f163c97b831b03de14ec29f803e8087174c8d68fed0d2201062d885d30c260ce41a884070796000455189d8807f2e3c1a8922e807b06a42e2403b80a60154864403980de0abc30880011c1a271c4f08947137227cc7528c92804b1a8c5058a4d03ae2a3200cc3530649005e05a84b480272b7419b8b3c8023462c2dd4009842a10da003c1a3047a04e485f40018002375a002c47d2409000e1b392148003000400381911ca6005c077857519de00447268005088e428c0b881b300061aea002c0190007004c00b8cef1c9e000c6c185f08007000c72883c11f623e8472980ef0012355c3d18005139630fa00cc0071ca615d407780031ca21cfc77e40118026005c67780071ca615d40018e51002200fa009ce4f0816005c67780071ca615d407781910006394400083c1003239342108e55098a1e8c3938fa10d7a1cfc00990448033000c72883c1000e394c2ba80ef08de)) (q (ReplayFast.packedGroup 6 0x14f4003800d03a614fc01c80410016052c2fa80271aed002e314850d093e00e401785cf0b62002c6b183cb0639002e0ea86290a1a127c01c849d03a617241a9800b0b96136400d8bff0d39006e28684e9005e045c41a801b005a17d46bb40418b9e003c17882ef130e0e741a881e705da0cb201cc4b7025e04b40f785b2806314ec2e9853d0072041c02080310a7e04bc92980692245010601c853b0ba6143429e8ceb0b5a052c29f812f007f003c97340398a76174c286802f001a173c002853d000e14fc8f3803902964894920803d0b924b3c0188a5b242e48640058ceb09b216ac068403d9ac60bcc2fa4039805e16c42d68ceb006237846b18dc1079605cc4334031860e1722017c339001e078a016c995130210b44bb40278dfa24d200dc9930c6a19343d486f30cae227c1718958802b219c47586191161004e047882b07f61f72006c5d3000e173c699821c800b15fc00a853d000e06a40068feb0b9e0cd40d380050ba6009c2a4801b234624c400984a50ed600b432d84a0805b37cc1d48eba8037005400681a91fd6173c0038335034e068c06a80050ba6009c29e8d650a9201844988229094a14ec0e78997003610046f98ed91cca371c6ce86dd01de07fc1008192802b00142e785d3001a009c2a4853d000e403c1e6801500c224c485a84a50a7615fc4cb801b08023b6476e80310832020c763401b803624c200ec2d10bb5006e5b08b410a322d52009cb39165a2ca40d28b20801b001c00980050472173c0064015879a184a009c013000a009c29e80071aca006c2e985cf225e136400a81a90c260ebc29d857f005a02d447b801d1a3d00b67538d071d463aac757844b0a0a152a00ac0130b9e24c401380070a7a0014114912f09b2006c2e9800f07660cbc00a83b5056a17140d18169008200bc5e640158a9219dc11380150b1200b402385df146a28fc1e78a40805b2c0c583931f15e9006e0028007079a173c19a40138ba6173c00280070092003630983350799001600685cf0026062400383b5000a184a00acb81178a2c544ca8a51012e055466440138a7a001c2e7802d00c224c4009857f007a009c003853d001a006c2e7802d20ca156c2ac912f09b2018401c803f008616cc891862b226a0bc47ef8014808700b4003800d003614ec29e80270ab615642e7912f09b241940308039007a00fc9208bcd0ba63c8400a829316fa199a00ac0070a7614f49208bcd0afe419402185d30ab6010414e8289002a47bc0328da0807f35942d885ad0d56012c8cc83451532351c1438eb4807b009c006801b000e173c016906500c200e42e9833d06a6058c47b40398ba634ca016c0070b9e174c8e680810c2614f400385cf0ab2183c14f853b0ba600b401c814b053a00fc2bf8743037e0bdc59f841708261eca01cc00d003614f42e7802d0296174c531917b0a7a052c3098559000e183c14f912f09b2174c01c86030afe085a01cc33d01b100b62ac853d000e003400d85cf0c26481489784d90ba6156c2d8853b005a3a1488f803902d211cc1c581a10aaa468c1d48968805b16b42d89205205a012c8d291a3153206848bd401b8ab2156c00389b70036173c8e6401b8ab2156c4db912f0a7a036c8d88ce8801b14f40038d65003600b404780c10ba601f4897800d107e14ec2bf83f70266195c048882c801b001c29e8d650ba6002c91e85cf001a184a005d12f0182024c156808f003600ac00781f10016210c41988590fd61fec3ee84710fe9009e01385f70c26173c2e9801b005614f4003803d0296468c0079126807b215442e85f910b1009e29e80071312018401e85cf12620114013806700d6004c031406b8b9e36b41488129039d018e4c4853d004e15642ad89b700c200f489780450b9e24c40038d650ad6018a033c98900c200f4013912f0ab2156c4db80450b9e24c429e80071aca15ac19e806700c717dc00085b91d3e378474e86dd00c619b2033c5cf0a7a0a4429d81ce80c702340778a211a02112c5c0882f12ee17ec0d58484804f173c2e980451312018401e89310a7a001c2a48595004e1294200853b0afe0bf403184ed067a3a82022c98900c200f42e789310ba6152429e8007008a16540328027094a15fc031c9310b2a1004031853b05fa0e8c27687530eaa09143a481c080cb14ec2e9853d1a660d442bf8649192a31fc73b81310121011601e835280870a440e7403d9312062400385f70ba6003c4c480610b9e24c402185950a7e0ae415a85490a7a011400e81a30079007629d82b9056a174c29e8007003a01042e280bd0eb500762e782bd05720ad42e9800f000e0ebc29d857f0712192c5a2824b00ca01f42cb801d0c561392032c1e30735018e77b889c808b011417c40618ba60122025c31b0ad1012629e814b1dee16c42bf809125bd011e50a8bc7133229548f78155137d01161628045170a2f945dc8bc713322c3c52a40458bf219441934043917217e454b401380260df2020c36b06de0b6471b40398ba638248bd4013853a02d4009833704022ce433680b680630b9476e40278c7619045dc401587360984260400d819a033c30740078a7a14cc2c7802700820174010800d250e10f485f80310086013c02c80550ba6005497b80f9027200e400387cd0b01001e07c912f25ee001c4d6865715be155423983eb0342) (ReplayFast.packedGroup 6 0x22cc94083492536049c606402d8cba2cbc00588d70cae281c0ed8171024202d412985a1197a1744118800f116607cc381819b02aa14dc3584021816a19346f386150fad007e8158428803b00cc2ce824100bd00268f880630069000e0018001009a002400e801f0c9212542e8879a803f140c32484950a7614d426f8f0d1f3210a200ec0030002007429d8055165e0ae42778fea803b14ec28b84950012192455480038a86000c00e85030a82002402680010c92125429d8535097e3334671801f047e00b42cf802106ee137a016c503092a1ef41d38f15085100762a08009009a0004324849500e62ea4671854307da01a46668aab00b5000e001827105722cca001cccd006e013467185c1092a134c00e853b0002000c555803904d20acc0168649064a3fac96740398a76000413b8d8300ae0294053819b007201c45d6403981c62cba001c649028a0464001832c806f00242ea401d803a192424a84bb09c5007e028822c803b150c29d8147000214d4104801d003e014c159802d1fed00760a28ccd0012013455585d4801301346718065199a00740a285911c2a00dc0048f55007100760268495068e338c032806b219600242c980010c92150c29a83530dc2149400e803c80d701340368ce280cb01343b040098ba601346718495068e164405a864902a2051429d854100ca00242e5813b0a860d0c74b807711ed01961618ccd0b5e019202dc59f0c86014600f82ce809b14ec5978e9706063faa01ccfeb06a50006026800105aa01ac71f8038809b150401c8059024a066c05a806b00b6014c29d804d1b8a0d4c0d78221097610a45d64039800200e431591cf0a82008429a805f00a2099c02e8ba911a24a1c21e4051800218ac01c80210a8214d402f85430a76066c028909300ae2ea45d68269016a0f2c181807188e60ed40d7405f8bde19a42f940518072000413b8051175234cc02f40518c9202d424a83ed00a212e45d684e3060e0e6a01cc00105a60b540388ccd006a00e450280730422234201cc00105a60b540388ccd006a01cc2a082110a7618ac03580b50a6a150c0cd8bad00ea01fc03c807b0072175203dc317060e0eca03cc35300ef06bc110407585a22eb416a816d03363c3405583eb10ed01c600082d30c56312c17f807100e70f8c5d44071800218ac16982d50a7601ac05a80350a8201c429a8073240211e403a82150aca01dc182828a80ef0f2c5d6407585a607da039c00105a60b54035813b03ed01c60008071060e0c5c29d83b3165d01c63248c2e80df0b7445940018002338c2c7859d00d601c486192e3000201c486184950c923334037806907da203a038c50300df0f9433d8ce2800301c4324806b19c61674037858f07ca02d424a81c30dc23334407805b009a014c29d81250a8209d42f5819b06a606bc0008ddf1b9e30846f18cd1043611344f5407180de19240358ce30b1e12540e18ccd101e014c6e2406f99c60514036c4bb226901ae03584951ce6166c2ce82c907ca00dc0918be701a6030406580cd199a1f441ce8d1b05d60e94862406b8a764a0c597406988423252033cfc311ad019604a808f15460f2c4124063838e07148fc8f1e808f011c0f940619dd24624190404fa31a0a52025c20106660002024c6591209011e7b3804f061d011600285d4808703a429d8bd48083236432b88da807b485419640398c8a04aa018c1cb120900be8c38ee90a4900b61c48b2e803b0e2400e402787ae077489c835a80370fbc0a5400d816a0c62005c0230631001e1e290dd212d00162998007000a2cec00385d30a76009c8978005001e003405a800a801b001c2e9853b004e44bc002800f11722714005c6f51172195c5d081cb16c50016897853d004e14ec2e785d3000a0034005801b2462052c0ea865703b200b45348a91150229e453986350f5d00b630c8b6d173a2e3431a8589085a19343d486f30f0a1acc2f18b671581006e00680050a7a009c0a581d50a76173c2e9800b2462195c00d8a7314d229845408a7902aa24e200dc619173a094457f4005800a006a006c2ab004d002e013853b225e4b84897853d004e052c2d8800b0a76173c00685d3000e00b43a687350f12128c017865712e6260c216845114fa115420a800f0de20a5a017c3d512e625b45e8896e805b00b425183d51fb900b632b86650e55009e29d85cf0ba6001429e8007126224dc897802f132a25dc4b8897d130200b41ea897b0f0e1d2c013402f800e14f42e985cf0a7624c449b802f006224d401c8b8b13e60a8455f4039807209141ea842d13c201c455a4039807a00e42a68ac9072e02dc32d877d0cda1bcc007839f14fd00e62fc8589085a00e201ec5f90b120a3c4fe803992f63b2c01c878b02ee483a018c53b121a00bc00385d30b9e14ec0058931126e44bc29e9175006217e42c4803d16aa0f44765815302aa3a2a01ec0070ba6173c29d800b126224dc897802f22ea00c41ea800f225e17d448f8039885a2e9c87f897a8063003c05a8bc516c22e7c45c840107aa04745a68bb7162a1924168921707122ff42c68b52805f14f447f4027a2b6006e2748580801700142c085d3005e14ec006853d09d2143400586490b9244bc6318e9f003635ac2d88077029600f200dc8f70c420052005c53b0ba61434018800509ce127c24e86292286))) (q (q (ReplayFast.packedGroup 6 0x32c0668cbb073a3334107832b0a8a00fc46a87a115ca334c86d837909f100fe00187a90e92456c3f3402d87c20fa42a0854500d204b408940258a7a150405d853706320f4c00187a90e9200bc8ad85410c9d004632b801123460c6400187a90de602d42d0802d14a6002c512803f004a3f0c50e403f8022468c0168a530632000c3d487710b424a0407881d5021a181486f8a4e805b00448d1831900061ea43b885a1005a00fc310928101e2075463a81f522da437c0e480410ba22f82020c53d0a66017a01fc02d0b4207cc22b4011a3460c6400187a90ee2168469281d52502004201ecbad0063197451180310af100ee01c8005223500e632b8319125d00d69408349078500be003865712410086379865d00dd007603388b2802b003c00c40138536476412f400f9d2e170c00991b7001e001a009c5c3069d003e0a18005225e004c0ea80b500061ea43798fc3001d004e15c85250336371422f82e7017e46ca008c6570049000e8d180110cae004c88d80211d2e000c00280b5069214f4050804f000a02d4050800304564c4c15c80470fa242d47f58391071e00bc5ab853f216a0ae400180b5113e14cc67480c9003a48142e8849709f60052017cf7504d6327a010c013223614f429f819b000a02d429d803b0281004e32e86571252010c05a80130cae193431b81830bca29ec01081dd13f1004e00292be8023468c88d8bdd069200141c480b51fd614f40a0400f8cba235a004c03d00120bac28b853d005d002601c8011009600fc020851709f6011416482f50a7a14ec299850d0afe05342398191001240c430885bf0c0a1f842aa8c8b19d609f49668ecf262e1b22004c517008200fc2bf853b0a1a296c02282c9219a14fc2998005009600440078613151e01340f48009006a45fc4118012809b09b40078f6906220dca022c0450a2d00fe01f803c809700f4007804a808300f400780410097085466792ce805f14fc01740418022024201fc00f259d00f600880b50796085484140118022173c01e4011807a004416486471f6a00fc164803d002212fc178403f97260bc2008c64705923ed4008403d801e00fc2ea8005225e0aac0d7803c80230174008403f8baa0b248a2403da46e3ffc0dc402f8336001a013c3d7095500660028b2e800f434429d802f121a14fc003853d11fe21dc00c8935236e009c521402f800a24b200cd0d10a7a0062013c1dd11290066002892d11fe291c4728007236e006405a80231a3a01040ee8fc30dee1dd48fe89310ba20adc5d64019800e46dc4668019126236b468e834f0095006646688ff000a24b400391b70ba234740138bac800f24dc8ba80070bca24c2003c04d125a001c0208d1d0b6a161400c9281119a0e0401e8dc5057200bc7b38219046a17dc85a403d809a24b400380192502233449b8d1d00820b1c31d88a9007a076c4868135091e196448f8533124d0066026892d0a2223fc0038041126e1f2c0ea90df0ede1ddc3bc87830e6e1b9401e890d07b600fc454833f18ea059411988770032214c9898659126a25d41318927085608c4299830902da0164266403f809a24b428888ff1a3a075486f803d121a0f6c3bb874f0b0a24dc31d8007008219644938533123e42d42478ba70bee182c08d9283119900ee00782c906921924194830a800f24dc003853d2451001e026892d1a3a001c45481db007a243447f83db059624dc32d88e5001e0cfc01d801915a60d2446685d1126201841008cdd0b3233c2003c03d121a23fc026892d07b624dc68e803f0cb6239415c86130ba217dc4988033000e2332026c937000a48a201ec53b21a100ee01d80b0807300e432f803900a6015401c803d00ae013432b885a807b015c01e805300c600e4044808b00d60c6400580b50cae203438187fd250203c41a4928300a2016a02bc0530072015c0ea803d0072195c940806b00ca1ff2035c0390cae014c428406583ba00e432b87ec80b7016c01c40638072195c01c853300b7197442640578632015632b885080a30224045853f18163a5c8b68dbc809b34941ff90ae807b00e432b882080731f3c028803d0072196c40d403d800a00f401c805500b6196c01c8089011a021c40e804d00ad016e01c865b0a7a205202bc0390a76205a02ac65b1031014601c8660807b014401c85330079014632d80390a66198440d404da1560f6c869403d8cc2213201cc039007a013442b8039215e1e2c028853b106d013602687f300721fa4043808b0a7620dc02886e304c6076c01e404d809a00e429d883700a21c1c02a880b0a7a14cc41887db01120234043884121561d9435a817b0ff2058425985830b1e075442783db0b4d015602680390112021c045835523360d741af87f906ea0b1c40285330692420c9418c0b076209b41338cb880a300e4044808d0ec60142029c0050071014685585331081013629f8038807b001442740398f8a19643e740378a7631cc49840338046438c1c48382805b00b48978578805b197432b8171024202d412985a1140e2cbc0168bd71a421dd43d680370066010c92a8bae806f197432b8a0702e200b45eb858704a6168445981f30406066c08e8541237d00ce94083492536049a016c65d0cae281c0ed8b2f02e2048405a82530b42002c46b802d17a618d469d87790eea1bec3d68fc30c9a) (ReplayFast.packedGroup 4 0xc2006c005144d002e0098543001614d4009400b80360074006803b00061ea4379800b002e05240a581d50021006e8d1800b001e006a00ec2ab0015006e01d80132346002c01982d121c6485c1c480851a8a479c196862300363a140e283e68027002c155800b001a005c89785d30079004632e801c801b0014005d2bf0013003418c8009001614ec598400b80061ea43b880130142002400580130012028400187a90ee2075429d85a50c3a0082005c1d50bca437c01b40098632002459280030f521dc400581d50012084c32f80131b51002e009819b0a7e2cc4004c0130142000c3d486f30ee2075469280090022195c5d0800b1489004600882b9003d00260ea80110572002400fd2c32505002600980030f52493c1ed87711a4a23f400980030f5200245d6924f07b61bcc3b8800b0ba2437c5798fc314dd002600187a90de6004c20580090142075400f800b249e009c7e18aee803f000c3d48013249e0f643b88d2516d2493a009c5450a82004c18c80030f52007c89981dd1945007e16d81fc802700a401283610c42004429e85410a16004c29e850f0631004e2e8801f005609ac23080130c2500ae3ae842880530d8429e83190b4200d4597402586c21884008853d0a820c6416485a107a600942e880350a6e00bc016802b0052)) (q (ReplayFast.packedGroup 3 0x2e644708618800300e400e8005001a002c00b8009000600043d486f3001e066c0ea88b505c5003e00580050002007400488b500061ea43a48001001214dc29e802f0ade31dc79c8048801b007400485770cae0074002865f001e2992002c01d000a00340048576800b007400680051445003600e8ca3001a07cc008801303ae007400b8009025e22d41718d4b0df60d3c3d880028027003400488a48023007400681f30a82066a006c0050026328c00681d7003a005c01d80110005004e00c800b01c200ea006c0050026066c0ea800d003a002c00b803b0006008c008c7a90de60042009c541003a174c5d68005002e) (ReplayFast.packedGroup 0 0x7225e000400a80048003000400680170012195c394898f0a76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29343 : (runProg 6 (evenMask 217) (s29343,get4 s29343 0) p29343).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h94 h99 h104 h110 h116 h120 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have good : Claims4 f s29343 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4350,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z926,(R Z5172 u84 84),Z926,Z926⟩,⟨Z1773,Z6738,Z1773,Z1773⟩,⟨(R Z2850 u56 56),Z7497,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4755 u12 12) u76 76) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),(R Z5396 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2052,(R Z6866 u99 99),Z2052,Z2052⟩,⟨Z3373,(R Z7714 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1363,Z5551,Z1363,Z1363⟩,⟨Z2269,(R Z6994 u99 99),Z2269,Z2269⟩,Z3585⟩,⟨⟨(R u110 Z685 110),(R Z5034 u124 124),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1566,(R Z5748 u124 124),Z1566,Z1566⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z7173 u80 80),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4467 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z978,Z5215,Z978,Z978⟩,⟨(R u116 Z1858 116),(R Z6783 u80 80),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7545,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z287,(R (R Z4775 u12 12) u76 76),Z287,Z287⟩,⟨(R u71 Z1175 71),Z5426,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),Z6892,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3428,(R Z7750 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4882 u12 12) u76 76) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1387,(R Z5606 u124 124),Z1387,Z1387⟩,⟨(R u110 Z2323 110),Z7056,(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3642⟩,⟨⟨(R u71 Z745 71),(R Z5062 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1605 u127 127),(R Z5785 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2560,(R Z7293 u80 80),Z2560,Z2560⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4643 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1056,(R Z5290 u124 124),Z1056,Z1056⟩,⟨Z1921,Z6810,Z1921,Z1921⟩,⟨(R u57 Z3032 57),Z7574,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4800 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,(R Z5472 u127 127),Z1235,Z1235⟩,⟨(R Z2186 u122 122),Z6924,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3475,(R (R Z7798 u99 99) u104 104),Z3475,Z3475⟩⟩,⟨⟨Z519,(R Z4913 u84 84),Z519,Z519⟩,⟨Z1409,(R Z5661 u124 124),Z1409,Z1409⟩,⟨(R u126 (R u110 Z2391 110) 126),(R (R Z7077 u80 80) u104 104),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3692⟩,⟨⟨(R u1 Z823 1),(R Z5091 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),(R Z5826 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2643 116),(R Z7355 u99 99),(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R (R Z3988 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4734 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5339 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6840,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R (R Z7613 u99 99) u104 104),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4831 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5511,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2237 u99 99),Z6948,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3531,(R Z7843 u104 104),Z3531,Z3531⟩⟩,⟨⟨Z631,(R Z4964 u124 124),Z631,Z631⟩,⟨(R Z1473 u61 61),(R Z5703 u124 124),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2449,Z7128,Z2449,Z2449⟩,Z3738⟩,⟨⟨Z889,(R (R Z5136 u84 84) u124 124),Z889,Z889⟩,⟨Z1739,(R Z5865 u127 127),Z1739,Z1739⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7446 u80 80) u99 99),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4408,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z943,(R Z5179 u84 84),Z943,Z943⟩,⟨Z1791,Z6744,Z1791,Z1791⟩,⟨(R u120 Z2855 120),Z7508,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5402 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2056 u56 56),(R Z6874 u104 104),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3380,Z7727,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4863 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1372,Z5566,Z1372,Z1372⟩,⟨(R Z2290 u76 76),Z7003,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3596⟩,⟨⟨Z705,(R Z5040 u124 124),Z705,Z705⟩,⟨Z1580,(R Z5759 u124 124),Z1580,Z1580⟩,⟨(R u57 Z2518 57),Z7203,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4500,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z987,(R Z5245 u124 124),Z987,Z987⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z6789 u80 80),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u121 Z2961 121),(R Z7551 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z294,(R (R (R Z4782 u12 12) u76 76) u124 124),Z294,Z294⟩,⟨Z1203,Z5434,Z1203,Z1203⟩,⟨Z2151,(R Z6896 u104 104),Z2151,Z2151⟩,⟨Z3445,(R Z7759 u104 104),Z3445,Z3445⟩⟩,⟨⟨Z486,(R (R (R Z4888 u12 12) u76 76) u127 127),Z486,Z486⟩,⟨Z1391,(R Z5623 u124 124),Z1391,Z1391⟩,⟨Z2332,(R Z7061 u99 99),Z2332,Z2332⟩,Z3649⟩,⟨⟨(R u71 Z751 71),(R Z5069 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1614,(R Z5795 u127 127),Z1614,Z1614⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7298 u80 80),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4660,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1070,(R Z5297 u127 127),Z1070,Z1070⟩,⟨Z1925,Z6814,Z1925,Z1925⟩,⟨(R u121 Z3060 121),Z7584,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4804 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1265 121),(R Z5486 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2198,Z6931,Z2198,Z2198⟩,⟨Z3501,(R Z7808 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4920 u84 84) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1421,(R Z5671 u127 127),Z1421,Z1421⟩,⟨Z2401,Z7082,Z2401,Z2401⟩,Z3708⟩,⟨⟨(R u65 Z847 65),(R (R Z5101 u84 84) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1694 65),Z5839,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2652,(R Z7388 u104 104),Z2652,Z2652⟩,(R (R (R Z4042 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4740 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,(R Z5362 u127 127),Z1105,Z1105⟩,⟨(R u7 Z1986 7),Z6847,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3321,(R Z7623 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4838 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1322,(R Z5519 u124 124),Z1322,Z1322⟩,⟨Z2242,Z6956,Z2242,Z2242⟩,Z3546⟩,⟨⟨Z647,(R Z4989 u124 124),Z647,Z647⟩,⟨Z1490,Z5713,Z1490,Z1490⟩,⟨(R Z2453 u127 127),Z7137,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3755⟩,⟨⟨Z907,(R Z5142 u84 84),Z907,Z907⟩,⟨Z1751,Z6715,Z1751,Z1751⟩,⟨Z2761,(R (R Z7461 u80 80) u99 99),Z2761,Z2761⟩,(R (R Z4183 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4423,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z967 u84 84),(R (R Z5188 u84 84) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1822,Z6756,Z1822,Z1822⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7518,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5411 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),Z6884,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3386,(R Z7736 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4868 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1376,(R Z5579 u124 124),Z1376,Z1376⟩,⟨(R (R Z2294 u76 76) u124 124),Z7012,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3611⟩,⟨⟨(R u7 Z714 7),(R Z5049 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1585,Z5770,Z1585,Z1585⟩,⟨(R u121 Z2541 121),Z7223,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4547 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5257 u127 127),Z1023,Z1023⟩,⟨Z1894,Z6796,Z1894,Z1894⟩,⟨Z3018,(R Z7560 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z298,(R (R Z4787 u12 12) u76 76),Z298,Z298⟩,⟨Z1210,Z5443,Z1210,Z1210⟩,⟨(R (R Z2162 u46 46) u58 58),Z6901,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3455,(R Z7769 u99 99),Z3455,Z3455⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4896 u12 12) u76 76) u124 124),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1395,(R Z5637 u127 127),Z1395,Z1395⟩,⟨(R Z2347 u125 125),Z7067,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3665⟩,⟨⟨(R Z779 u12 12),(R Z5078 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5805 u124 124),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2602 116),(R Z7303 u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4691 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1075,(R Z5308 u124 124),Z1075,Z1075⟩,⟨(R (R Z1945 u46 46) u54 54),Z6825,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u64 Z3220 64),Z7591,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4813 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1274 121),(R Z5497 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2210,(R Z6936 u80 80),Z2210,Z2210⟩,⟨Z3509,(R Z7820 u99 99),Z3509,Z3509⟩⟩,⟨⟨Z545,(R Z4935 u124 124),Z545,Z545⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5679 u127 127),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2408,Z7091,Z2408,Z2408⟩,Z3715⟩,⟨⟨(R u65 Z854 65),(R (R Z5114 u84 84) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1706 u99 99),(R Z5845 u124 124),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7408 u80 80),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨Z160,(R (R Z4745 u12 12) u76 76),Z160,Z160⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5371 u124 124),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1993 7),Z6852,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3339,Z7654,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4842 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5534,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2247,Z6963,Z2247,Z2247⟩,Z3563⟩,⟨⟨Z652,(R Z5000 u124 124),Z652,Z652⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5730 u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2461,Z7148,Z2461,Z2461⟩,Z3776⟩,⟨⟨(R Z911 u84 84),(R Z5151 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1757,Z6719,Z1757,Z1757⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z7470 u80 80) u99 99),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4439,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z972,Z5201,Z972,Z972⟩,⟨Z1829,(R Z6764 u80 80),Z1829,Z1829⟩,⟨(R u57 Z2941 57),Z7536,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z268,(R (R Z4768 u12 12) u76 76),Z268,Z268⟩,⟨(R u71 Z1169 71),Z5419,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),Z6888,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3415,Z7742,Z3415,Z3415⟩⟩,⟨⟨Z436,(R (R (R Z4875 u12 12) u76 76) u127 127),Z436,Z436⟩,⟨Z1381,Z5593,Z1381,Z1381⟩,⟨(R (R Z2316 u46 46) u61 61),Z7031,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3632⟩,⟨⟨(R u7 Z722 7),(R (R Z5056 u124 124) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1601 u127 127),(R Z5778 u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 Z2548 121),(R Z7267 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4584 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1049,Z5270,Z1049,Z1049⟩,⟨Z1911,Z6802,Z1911,Z1911⟩,⟨(R u57 Z3022 57),Z7568,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4795 u12 12) u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u120 Z1223 120),Z5457,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u110 Z2173 110),Z6920,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3470,(R Z7778 u99 99),Z3470,Z3470⟩⟩,⟨⟨Z506,(R Z4904 u84 84),Z506,Z506⟩,⟨Z1401,(R Z5648 u124 124),Z1401,Z1401⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z7072 u80 80),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3679⟩,⟨⟨(R Z784 u12 12),(R (R Z5086 u84 84) u124 124),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z5816 u124 124) u127 127),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2632,Z7320,Z2632,Z2632⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4716 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,Z5320,Z1082,Z1082⟩,⟨(R u110 Z1955 110),(R Z6832 u99 99),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7596,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4824 u12 12) u76 76) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1280 121),(R Z5504 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2225,(R (R Z6941 u80 80) u104 104),Z2225,Z2225⟩,⟨Z3521,(R (R Z7826 u99 99) u104 104),Z3521,Z3521⟩⟩,⟨⟨Z620,(R Z4951 u127 127),Z620,Z620⟩,⟨Z1461,(R Z5691 u124 124),Z1461,Z1461⟩,⟨Z2432,Z7103,Z2432,Z2432⟩,Z3729⟩,⟨⟨Z876,(R Z5127 u84 84),Z876,Z876⟩,⟨Z1726,(R (R Z5852 u124 124) u127 127),Z1726,Z1726⟩,⟨Z2735,(R (R Z7418 u80 80) u104 104),Z2735,Z2735⟩,Z4108⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z4750 u12 12) u76 76) u127 127),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1129,(R Z5381 u127 127),Z1129,Z1129⟩,⟨(R u71 Z2018 71),Z6859,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3355,(R Z7705 u99 99),Z3355,Z3355⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R (R Z4848 u12 12) u76 76) u127 127),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1349,Z5542,Z1349,Z1349⟩,⟨Z2254,Z6978,Z2254,Z2254⟩,Z3569⟩,⟨⟨Z663,(R Z5011 u127 127),Z663,Z663⟩,⟨Z1557,(R Z5737 u127 127),Z1557,Z1557⟩,⟨(R u64 Z2471 64),(R (R Z7153 u99 99) u104 104),(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3783⟩,⟨⟨Z915,(R (R Z5164 u84 84) u127 127),Z915,Z915⟩,⟨Z1761,(R Z6726 u104 104),Z1761,Z1761⟩,⟨Z2836,Z7489,Z2836,Z2836⟩,(R Z4307 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4356,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z938,(R Z5174 u84 84),Z938,Z938⟩,⟨Z1787,Z6740,Z1787,Z1787⟩,⟨Z2851,Z7498,Z2851,Z2851⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z4756 u12 12) u76 76) u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),Z5397,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2053 u56 56),(R Z6868 u99 99),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3375,(R Z7717 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4859 u12 12) u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1368,(R Z5557 u124 124),Z1368,Z1368⟩,⟨Z2270,Z6995,Z2270,Z2270⟩,Z3589⟩,⟨⟨(R u110 Z687 110),(R Z5035 u127 127),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1574,(R Z5749 u127 127),Z1574,Z1574⟩,⟨Z2507,Z7174,Z2507,Z2507⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4468 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z981,(R Z5221 u127 127),Z981,Z981⟩,⟨Z1859,(R Z6785 u80 80),Z1859,Z1859⟩,⟨(R u121 Z2955 121),(R (R Z7547 u99 99) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z289,(R (R Z4777 u12 12) u76 76),Z289,Z289⟩,⟨Z1182,(R Z5429 u124 124),Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z6893,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3430,(R Z7753 u99 99),Z3430,Z3430⟩⟩,⟨⟨Z476,(R (R Z4883 u12 12) u76 76),Z476,Z476⟩,⟨Z1388,(R Z5607 u127 127),Z1388,Z1388⟩,⟨(R u110 Z2325 110),Z7058,(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3644⟩,⟨⟨(R u71 Z746 71),(R Z5064 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1606,(R (R Z5788 u124 124) u127 127),Z1606,Z1606⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7294 u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4644 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1058,Z5292,Z1058,Z1058⟩,⟨Z1922,(R Z6811 u99 99),Z1922,Z1922⟩,⟨(R u57 Z3033 57),Z7577,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4801 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1239 57),Z5476,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,(R Z6925 u99 99),Z2189,Z2189⟩,⟨Z3491,(R Z7799 u99 99),Z3491,Z3491⟩⟩,⟨⟨Z531,(R Z4915 u84 84),Z531,Z531⟩,⟨Z1412,(R Z5662 u127 127),Z1412,Z1412⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z7078 u80 80),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3694⟩,⟨⟨(R u65 Z840 65),(R Z5095 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1674 1),(R Z5830 u124 124),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2644 116),Z7358,(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R (R Z3997 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4736 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5350 u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1977,(R Z6841 u99 99),Z1977,Z1977⟩,⟨Z3317,(R Z7614 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4832 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5512,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2239 u99 99),Z6953,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3533,Z7850,Z3533,Z3533⟩⟩,⟨⟨Z641,(R Z4965 u127 127),Z641,Z641⟩,⟨Z1484,(R Z5704 u127 127),Z1484,Z1484⟩,⟨(R Z2450 u127 127),(R Z7130 u99 99),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3739⟩,⟨⟨Z895,(R (R Z5137 u84 84) u127 127),Z895,Z895⟩,⟨Z1740,(R (R Z5868 u124 124) u127 127),Z1740,Z1740⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7447 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4143 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4415 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z958,(R (R Z5182 u84 84) u127 127),Z958,Z958⟩,⟨Z1818,Z6748,Z1818,Z1818⟩,⟨(R u120 Z2857 120),Z7511,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),Z5403,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R Z6875 u104 104),Z2083,Z2083⟩,⟨Z3382,Z7729,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4864 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1373,(R Z5571 u127 127),Z1373,Z1373⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z7004 u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3606⟩,⟨⟨(R u7 Z707 7),(R Z5041 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1581,(R Z5766 u124 124),Z1581,Z1581⟩,⟨(R u57 Z2522 57),Z7212,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4508 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z992 u52 52),(R Z5246 u127 127),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1871,Z6793,Z1871,Z1871⟩,⟨(R u121 Z2962 121),Z7556,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z295,(R (R (R Z4783 u12 12) u76 76) u127 127),Z295,Z295⟩,⟨(R Z1205 u56 56),Z5437,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6897,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3446,(R Z7762 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4890 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1392,(R Z5624 u127 127),Z1392,Z1392⟩,⟨Z2334,(R Z7063 u104 104),Z2334,Z2334⟩,Z3651⟩,⟨⟨Z761,(R (R Z5071 u84 84) u124 124),Z761,Z761⟩,⟨Z1623,Z5796,Z1623,Z1623⟩,⟨(R u116 Z2589 116),(R Z7299 u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4668 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1072,(R Z5301 u124 124),Z1072,Z1072⟩,⟨Z1928,Z6817,Z1928,Z1928⟩,⟨(R (R Z3069 u124 124) u127 127),Z7588,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4806 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1268 121),Z5489,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2200,(R Z6932 u80 80),Z2200,Z2200⟩,⟨Z3503,(R Z7809 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R Z541 u76 76),Z4921,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5672,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2402,Z7085,Z2402,Z2402⟩,Z3710⟩,⟨⟨(R u65 Z849 65),(R Z5102 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1695 65),(R Z5841 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2657,Z7392,Z2657,Z2657⟩,(R (R (R Z4044 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4741 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,Z5363,Z1108,Z1108⟩,⟨(R u7 Z1987 7),Z6848,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3322,Z7627,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4839 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1328,(R Z5530 u124 124),Z1328,Z1328⟩,⟨Z2243,Z6958,Z2243,Z2243⟩,Z3547⟩,⟨⟨Z649,(R Z4990 u127 127),Z649,Z649⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5715 u124 124),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2454,(R Z7145 u99 99),Z2454,Z2454⟩,Z3756⟩,⟨⟨Z908,(R (R Z5146 u84 84) u124 124),Z908,Z908⟩,⟨Z1752,(R Z6716 u80 80),Z1752,Z1752⟩,⟨Z2764,(R (R Z7463 u80 80) u104 104),Z2764,Z2764⟩,(R (R Z4184 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4425,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z968 u84 84),(R (R Z5189 u84 84) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1823,(R Z6757 u99 99),Z1823,Z1823⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z7522,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5413 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2099 57),Z6885,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3388,Z7737,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4869 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1377,(R Z5580 u127 127),Z1377,Z1377⟩,⟨Z2295,(R (R Z7017 u99 99) u104 104),Z2295,Z2295⟩,Z3612⟩,⟨⟨(R u7 Z716 7),(R Z5050 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1590,(R Z5772 u124 124),Z1590,Z1590⟩,⟨(R u121 Z2542 121),Z7232,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4548 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,Z5261,Z1032,Z1032⟩,⟨Z1897,Z6798,Z1897,Z1897⟩,⟨(R u57 Z3019 57),Z7561,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4792 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u120 Z1212 120),Z5445,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u110 Z2167 110),Z6913,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3456,(R Z7771 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z491,(R (R (R Z4897 u12 12) u76 76) u127 127),Z491,Z491⟩,⟨Z1396,(R Z5641 u124 124),Z1396,Z1396⟩,⟨(R u126 (R u110 Z2377 110) 126),(R Z7068 u80 80),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3670⟩,⟨⟨(R Z780 u12 12),(R Z5081 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5806 u127 127),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7308,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4692 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R Z5309 u127 127),Z1076,Z1076⟩,⟨(R (R Z1948 u46 46) u54 54),Z6828,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u64 Z3221 64),(R Z7592 u104 104),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4814 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1276 121),(R Z5498 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2212,(R Z6937 u80 80),Z2212,Z2212⟩,⟨Z3512,(R Z7822 u99 99),Z3512,Z3512⟩⟩,⟨⟨Z599,(R Z4936 u127 127),Z599,Z599⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),Z5680,(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨Z2413,Z7092,Z2413,Z2413⟩,Z3716⟩,⟨⟨(R u65 Z856 65),(R Z5115 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,(R Z5846 u127 127),Z1712,Z1712⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7410 u80 80),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z4064⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4746 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5372 u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1995 7),(R Z6856 u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3351,Z7682,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4844 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1340 u94 94) u122 122),Z5537,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2248,Z6967,Z2248,Z2248⟩,Z3564⟩,⟨⟨Z653,(R Z5001 u127 127),Z653,Z653⟩,⟨(R Z1499 u125 125),Z5732,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u64 Z2462 64),Z7149,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3778⟩,⟨⟨(R Z912 u84 84),(R (R Z5155 u84 84) u124 124),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1758,Z6720,Z1758,Z1758⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z7473 u80 80) u99 99),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z4247 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4443,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z973,(R Z5206 u124 124),Z973,Z973⟩,⟨Z1831,Z6767,Z1831,Z1831⟩,⟨(R u57 Z2945 57),(R Z7541 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z269,(R (R Z4769 u12 12) u76 76),Z269,Z269⟩,⟨(R u71 Z1171 71),Z5421,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2121 121),Z6889,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3422,(R Z7743 u104 104),Z3422,Z3422⟩⟩,⟨⟨Z440,(R (R Z4876 u12 12) u76 76),Z440,Z440⟩,⟨Z1384,Z5594,Z1384,Z1384⟩,⟨(R (R Z2318 u46 46) u61 61),Z7037,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3633⟩,⟨⟨(R u7 Z723 7),(R Z5058 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1602 u127 127),(R Z5781 u124 124),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 Z2550 121),(R (R Z7273 u99 99) u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4588 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1051,(R Z5275 u124 124),Z1051,Z1051⟩,⟨Z1914,Z6806,Z1914,Z1914⟩,⟨(R u57 Z3029 57),Z7569,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4797 u12 12) u76 76) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u120 Z1224 120),(R Z5462 u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u110 Z2175 110),Z6921,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3471,(R Z7781 u99 99),Z3471,Z3471⟩⟩,⟨⟨(R Z514 u12 12),(R Z4905 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1403,(R Z5649 u127 127),Z1403,Z1403⟩,⟨(R u126 (R u110 Z2386 110) 126),(R Z7073 u80 80),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3689⟩,⟨⟨Z811,(R (R Z5087 u84 84) u127 127),Z811,Z811⟩,⟨Z1659,Z5817,Z1659,Z1659⟩,⟨(R Z2634 u52 52),Z7322,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4719 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,Z5321,Z1088,Z1088⟩,⟨Z1957,(R Z6834 u104 104),Z1957,Z1957⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7605 u99 99),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4825 u12 12) u76 76) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1288,(R Z5505 u127 127),Z1288,Z1288⟩,⟨Z2228,(R Z6942 u80 80),Z2228,Z2228⟩,⟨Z3524,(R Z7827 u99 99),Z3524,Z3524⟩⟩,⟨⟨Z621,Z4954,Z621,Z621⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5692 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2434,Z7114,Z2434,Z2434⟩,Z3733⟩,⟨⟨Z877,(R Z5128 u84 84),Z877,Z877⟩,⟨Z1729,(R Z5858 u124 124),Z1729,Z1729⟩,⟨Z2738,(R Z7419 u80 80),Z2738,Z2738⟩,(R Z4115 u124 124)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4752 u12 12) u76 76) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R Z5389 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),Z6860,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3357,(R Z7707 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z387,(R (R Z4852 u12 12) u76 76),Z387,Z387⟩,⟨Z1352,Z5543,Z1352,Z1352⟩,⟨Z2256,Z6988,Z2256,Z2256⟩,Z3570⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5014,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1558,(R Z5741 u124 124),Z1558,Z1558⟩,⟨Z2472,(R Z7158 u104 104),Z2472,Z2472⟩,Z3784⟩,⟨⟨(R Z916 u84 84),(R Z5165 u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1762,Z6727,Z1762,Z1762⟩,⟨Z2838,Z7490,Z2838,Z2838⟩,(R Z4308 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4363 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z940,(R (R Z5176 u84 84) u124 124),Z940,Z940⟩,⟨Z1788,(R Z6741 u99 99),Z1788,Z1788⟩,⟨(R u120 Z2852 120),Z7501,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z194,(R (R (R Z4757 u12 12) u76 76) u84 84),Z194,Z194⟩,⟨(R u7 Z1143 7),Z5399,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2054 u56 56),Z6870,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3376,Z7719,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4861 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1369,(R Z5558 u127 127),Z1369,Z1369⟩,⟨Z2273,(R Z6996 u104 104),Z2273,Z2273⟩,Z3591⟩,⟨⟨(R u110 Z696 110),Z5036,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1578,(R (R Z5752 u124 124) u127 127),Z1578,Z1578⟩,⟨(R u57 Z2509 57),Z7175,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4472,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z982,(R Z5234 u127 127),Z982,Z982⟩,⟨(R u116 Z1860 116),(R (R Z6786 u80 80) u99 99),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2956 121),(R Z7548 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z290,(R (R Z4778 u12 12) u76 76),Z290,Z290⟩,⟨Z1184,Z5431,Z1184,Z1184⟩,⟨Z2131,(R Z6894 u99 99),Z2131,Z2131⟩,⟨Z3441,(R Z7754 u104 104),Z3441,Z3441⟩⟩,⟨⟨Z484,(R (R Z4885 u12 12) u76 76),Z484,Z484⟩,⟨Z1389,(R Z5615 u124 124),Z1389,Z1389⟩,⟨(R u110 Z2326 110),Z7059,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3645⟩,⟨⟨(R u71 Z748 71),(R Z5065 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1611,Z5790,Z1611,Z1611⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7295 u80 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4648 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1064,Z5294,Z1064,Z1064⟩,⟨Z1923,Z6812,Z1923,Z1923⟩,⟨(R u121 Z3058 121),Z7578,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4802 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1242 57),(R Z5479 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,(R Z6927 u104 104),Z2194,Z2194⟩,⟨Z3498,(R Z7800 u99 99),Z3498,Z3498⟩⟩,⟨⟨Z535,(R Z4917 u84 84),Z535,Z535⟩,⟨(R Z1415 u12 12),Z5665,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z7079 u80 80),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3696⟩,⟨⟨(R u65 Z843 65),(R Z5098 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1675 1),(R Z5833 u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2646 116),Z7373,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R (R Z4023 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4737 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5351 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R Z6843 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3318,(R Z7617 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4836 u12 12) u76 76) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1316,Z5515,Z1316,Z1316⟩,⟨(R Z2240 u99 99),(R Z6954 u104 104),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3534⟩,⟨⟨Z644,(R Z4978 u127 127),Z644,Z644⟩,⟨Z1485,(R (R Z5707 u124 124) u127 127),Z1485,Z1485⟩,⟨(R Z2451 u127 127),(R Z7132 u104 104),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3741⟩,⟨⟨Z897,(R Z5138 u84 84),Z897,Z897⟩,⟨Z1744,(R (R Z5871 u124 124) u127 127),Z1744,Z1744⟩,⟨Z2757,(R (R Z7448 u80 80) u104 104),Z2757,Z2757⟩,(R Z4148 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4419 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z964 u84 84),(R (R Z5185 u84 84) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1819,(R Z6749 u80 80),Z1819,Z1819⟩,⟨(R u120 Z2858 120),Z7512,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5407 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),(R Z6877 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3384,Z7733,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4866 u12 12) u76 76) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1374,(R Z5575 u124 124),Z1374,Z1374⟩,⟨(R (R Z2292 u76 76) u124 124),Z7005,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z3609⟩,⟨⟨(R u7 Z710 7),(R Z5045 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1582,(R Z5767 u127 127),Z1582,Z1582⟩,⟨(R u121 Z2535 121),Z7215,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4512 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z994 u52 52),Z5253,(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1879,Z6794,Z1879,Z1879⟩,⟨(R u121 Z2963 121),(R Z7557 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z296,(R (R Z4784 u12 12) u76 76),Z296,Z296⟩,⟨(R Z1206 u56 56),Z5438,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6898,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3447,Z7763,Z3447,Z3447⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4892 u12 12) u76 76) u124 124),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1393,(R Z5630 u124 124),Z1393,Z1393⟩,⟨Z2336,Z7064,Z2336,Z2336⟩,Z3661⟩,⟨⟨Z768,(R (R Z5072 u84 84) u127 127),Z768,Z768⟩,⟨(R u64 Z1626 64),(R Z5800 u124 124),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u116 Z2590 116),(R (R Z7300 u80 80) u99 99),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4671 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1073,(R Z5302 u127 127),Z1073,Z1073⟩,⟨Z1931,Z6818,Z1931,Z1931⟩,⟨(R (R Z3095 u52 52) u58 58),Z7589,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4811 u12 12) u76 76) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1270 121),(R Z5492 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2206,(R Z6933 u80 80),Z2206,Z2206⟩,⟨Z3505,Z7812,Z3505,Z3505⟩⟩,⟨⟨(R Z543 u76 76),Z4922,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1442 u84 84) u124 124),Z5673,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨Z2404,Z7086,Z2404,Z2404⟩,Z3712⟩,⟨⟨(R u65 Z851 65),(R Z5108 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),(R Z5842 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2665 u99 99),(R Z7399 u80 80),(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R (R (R Z4046 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4743 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,Z5366,Z1114,Z1114⟩,⟨(R u7 Z1990 7),(R Z6849 u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3326,Z7639,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4840 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5531 u127 127),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2244,Z6959,Z2244,Z2244⟩,Z3550⟩,⟨⟨Z650,Z4994,Z650,Z650⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5716 u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2459,Z7146,Z2459,Z2459⟩,Z3763⟩,⟨⟨Z909,(R (R Z5147 u84 84) u127 127),Z909,Z909⟩,⟨Z1753,Z6717,Z1753,Z1753⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7464 u80 80),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R (R Z4187 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4427,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z969,(R (R (R Z5192 u84 84) u124 124) u127 127),Z969,Z969⟩,⟨Z1825,(R Z6759 u104 104),Z1825,Z1825⟩,⟨(R u57 Z2939 57),Z7523,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R (R Z4766 u12 12) u76 76) u84 84) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5414 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),(R Z6886 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3390,Z7740,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4870 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1378,(R Z5582 u124 124),Z1378,Z1378⟩,⟨Z2308,(R Z7018 u99 99),Z2308,Z2308⟩,Z3613⟩,⟨⟨(R u7 Z719 7),(R Z5052 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1591,(R Z5773 u127 127),Z1591,Z1591⟩,⟨(R u121 Z2544 121),Z7247,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4552 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1044,(R Z5266 u124 124),Z1044,Z1044⟩,⟨Z1900,(R Z6799 u99 99),Z1900,Z1900⟩,⟨(R u57 Z3020 57),Z7565,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4793 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u120 Z1217 120),(R Z5452 u124 124),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u110 Z2169 110),Z6918,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3458,Z7775,Z3458,Z3458⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4899 u12 12) u76 76) u124 124),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1398,(R Z5642 u127 127),Z1398,Z1398⟩,⟨(R u126 (R u110 Z2380 110) 126),(R Z7069 u80 80),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3675⟩,⟨⟨Z782,(R Z5082 u84 84),Z782,Z782⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5810 u127 127),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2613,Z7309,Z2613,Z2613⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4704 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,(R (R Z5312 u124 124) u127 127),Z1077,Z1077⟩,⟨(R (R Z1949 u46 46) u54 54),Z6829,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3231,Z7593,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4816 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1277 121),(R Z5501 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2219,(R Z6938 u80 80),Z2219,Z2219⟩,⟨Z3517,(R (R Z7823 u99 99) u104 104),Z3517,Z3517⟩⟩,⟨⟨Z609,Z4946,Z609,Z609⟩,⟨Z1447,(R Z5685 u124 124),Z1447,Z1447⟩,⟨Z2423,Z7094,Z2423,Z2423⟩,Z3718⟩,⟨⟨Z864,(R (R Z5125 u84 84) u124 124),Z864,Z864⟩,⟨Z1723,(R Z5848 u124 124),Z1723,Z1723⟩,⟨(R (R u116 (R Z2716 u84 84) 116) u124 124),(R Z7411 u80 80),(R (R u116 (R Z2716 u84 84) 116) u124 124),(R (R u116 (R Z2716 u84 84) 116) u124 124)⟩,Z4076⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4747 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5375,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1996 7),Z6857,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3352,Z7688,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4845 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,(R Z5540 u124 124),Z1341,Z1341⟩,⟨Z2250,Z6970,Z2250,Z2250⟩,Z3566⟩,⟨⟨Z654,Z5005,Z654,Z654⟩,⟨Z1553,Z5734,Z1553,Z1553⟩,⟨Z2463,Z7151,Z2463,Z2463⟩,Z3780⟩,⟨⟨(R Z913 u84 84),(R (R Z5156 u84 84) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1759,Z6723,Z1759,Z1759⟩,⟨(R Z2771 u125 125),(R (R Z7479 u80 80) u104 104),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4248 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4447,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z975,(R Z5207 u127 127),Z975,Z975⟩,⟨Z1833,Z6778,Z1833,Z1833⟩,⟨(R u57 Z2946 57),Z7542,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z270,(R (R Z4772 u12 12) u76 76),Z270,Z270⟩,⟨(R u71 Z1172 71),Z5422,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2123 121),Z6890,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3425,(R Z7748 u99 99),Z3425,Z3425⟩⟩,⟨⟨Z459,(R (R Z4879 u12 12) u76 76),Z459,Z459⟩,⟨Z1385,(R Z5596 u124 124),Z1385,Z1385⟩,⟨(R (R Z2319 u46 46) u61 61),Z7054,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3635⟩,⟨⟨(R u7 Z725 7),(R Z5059 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1603 u127 127),(R Z5782 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2551 121),(R Z7277 u99 99),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4628,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1053,(R Z5276 u127 127),Z1053,Z1053⟩,⟨Z1919,Z6807,Z1919,Z1919⟩,⟨(R u57 Z3030 57),Z7572,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4798 u12 12) u76 76) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 Z1228 120),(R Z5463 u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2177,Z6922,Z2177,Z2177⟩,⟨Z3472,(R Z7782 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R Z515 u12 12),(R Z4906 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1405,(R (R Z5652 u124 124) u127 127),Z1405,Z1405⟩,⟨(R u126 (R u110 Z2388 110) 126),(R Z7074 u80 80),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3690⟩,⟨⟨(R u1 Z814 1),(R Z5088 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R Z5821 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2635 u52 52),Z7333,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4732 u124 124) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1097 u30 30),(R Z5326 u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u110 Z1959 110),Z6835,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7607 u104 104),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z334,(R (R Z4826 u12 12) u76 76),Z334,Z334⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5508 u124 124) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2234,Z6946,Z2234,Z2234⟩,⟨Z3525,(R Z7829 u99 99),Z3525,Z3525⟩⟩,⟨⟨Z625,Z4955,Z625,Z625⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5700 u124 124),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2438,(R Z7123 u104 104),Z2438,Z2438⟩,Z3735⟩,⟨⟨Z879,(R Z5132 u84 84),Z879,Z879⟩,⟨Z1734,(R Z5859 u127 127),Z1734,Z1734⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7444 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4753 u12 12) u76 76) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1135 7),Z5391,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),(R (R Z6864 u99 99) u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3359,Z7708,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4855 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,Z5546,Z1358,Z1358⟩,⟨Z2259,Z6992,Z2259,Z2259⟩,Z3574⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5019 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1560,(R Z5742 u127 127),Z1560,Z1560⟩,⟨(R u64 Z2474 64),(R Z7163 u104 104),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3786⟩,⟨⟨Z917,(R (R Z5170 u84 84) u124 124),Z917,Z917⟩,⟨Z1763,Z6732,Z1763,Z1763⟩,⟨(R Z2848 u56 56),Z7491,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4311 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4376,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z942,(R (R Z5177 u84 84) u127 127),Z942,Z942⟩,⟨Z1790,(R Z6743 u104 104),Z1790,Z1790⟩,⟨(R u120 Z2854 120),Z7503,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5401 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2055 u56 56),Z6873,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3378,(R Z7723 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4862 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1370,(R Z5564 u124 124),Z1370,Z1370⟩,⟨(R Z2289 u124 124),Z7000,(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3595⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5038,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1579,Z5754,Z1579,Z1579⟩,⟨(R u57 Z2512 57),(R Z7189 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4484,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z984,Z5240,Z984,Z984⟩,⟨(R u116 Z1864 116),(R (R Z6788 u80 80) u104 104),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u121 Z2957 121),(R Z7549 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z292,(R (R Z4779 u12 12) u76 76),Z292,Z292⟩,⟨Z1187,Z5433,Z1187,Z1187⟩,⟨Z2136,Z6895,Z2136,Z2136⟩,⟨Z3443,Z7758,Z3443,Z3443⟩⟩,⟨⟨Z485,(R (R (R Z4887 u12 12) u76 76) u124 124),Z485,Z485⟩,⟨Z1390,(R Z5616 u127 127),Z1390,Z1390⟩,⟨(R u110 Z2330 110),Z7060,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3647⟩,⟨⟨(R u71 Z749 71),(R Z5066 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1612,(R Z5794 u124 124),Z1612,Z1612⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7297 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4650,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1067,(R Z5296 u124 124),Z1067,Z1067⟩,⟨Z1924,(R Z6813 u104 104),Z1924,Z1924⟩,⟨(R u121 Z3059 121),(R Z7581 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4803 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),(R Z5480 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,Z6928,Z2196,Z2196⟩,⟨Z3500,(R Z7802 u99 99),Z3500,Z3500⟩⟩,⟨⟨Z538,(R (R Z4919 u84 84) u124 124),Z538,Z538⟩,⟨(R Z1419 u12 12),(R Z5670 u124 124),(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨(R u110 Z2396 110),(R Z7081 u80 80),(R u110 Z2396 110),(R u110 Z2396 110)⟩,Z3707⟩,⟨⟨(R u65 Z845 65),(R (R Z5100 u84 84) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),(R (R Z5837 u124 124) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2648 116),(R Z7382 u99 99),(R u116 Z2648 116),(R u116 Z2648 116)⟩,(R (R Z4024 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4739 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R Z5361 u124 124),Z1103,Z1103⟩,⟨(R u7 Z1984 7),Z6844,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3319,Z7619,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4837 u12 12) u76 76) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1317,Z5516,Z1317,Z1317⟩,⟨(R Z2241 u99 99),Z6955,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3545⟩,⟨⟨Z646,Z4979,Z646,Z646⟩,⟨Z1487,Z5710,Z1487,Z1487⟩,⟨(R Z2452 u127 127),Z7133,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3754⟩,⟨⟨Z899,(R Z5141 u84 84),Z899,Z899⟩,⟨Z1746,Z6713,Z1746,Z1746⟩,⟨Z2758,(R Z7449 u80 80),Z2758,Z2758⟩,(R Z4160 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4420 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z966 u84 84),(R (R Z5186 u84 84) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1820,Z6752,Z1820,Z1820⟩,⟨(R Z2877 u127 127),(R Z7515 u99 99),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5410 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),Z6878,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3385,(R Z7734 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1375,(R Z5576 u127 127),Z1375,Z1375⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z7009 u99 99),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3610⟩,⟨⟨(R u7 Z713 7),(R Z5046 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1584,Z5768,Z1584,Z1584⟩,⟨(R u121 Z2538 121),Z7217,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4545 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z995 u52 52),(R Z5256 u124 124),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z1893,Z6795,Z1893,Z1893⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7558 u104 104),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z297,(R (R Z4786 u12 12) u76 76),Z297,Z297⟩,⟨(R Z1207 u56 56),(R Z5441 u124 124),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6900,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3449,Z7765,Z3449,Z3449⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R Z4893 u12 12) u76 76) u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1394,(R Z5636 u124 124),Z1394,Z1394⟩,⟨Z2339,Z7065,Z2339,Z2339⟩,Z3663⟩,⟨⟨Z774,(R Z5077 u84 84),Z774,Z774⟩,⟨Z1637,(R Z5801 u127 127),Z1637,Z1637⟩,⟨Z2596,(R (R Z7302 u80 80) u104 104),Z2596,Z2596⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4687 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1074,(R Z5306 u127 127),Z1074,Z1074⟩,⟨Z1937,Z6820,Z1937,Z1937⟩,⟨(R u64 Z3219 64),(R Z7590 u99 99),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4812 u12 12) u76 76) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1271 121),(R Z5493 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,(R Z6934 u80 80),Z2207,Z2207⟩,⟨Z3506,(R (R Z7818 u99 99) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R Z544 u76 76),Z4931,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5678 u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2407,(R Z7088 u99 99),Z2407,Z2407⟩,Z3713⟩,⟨⟨(R u65 Z853 65),(R (R Z5113 u84 84) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),Z5843,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7401 u80 80),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,(R (R (R Z4047 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z4744 u12 12) u76 76),Z141,Z141⟩,⟨(R Z1123 u94 94),Z5368,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1992 7),(R Z6851 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3328,Z7643,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4841 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5532,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2245,Z6961,Z2245,Z2245⟩,Z3551⟩,⟨⟨Z651,Z4997,Z651,Z651⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5723 u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u64 Z2460 64),(R Z7147 u104 104),(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3775⟩,⟨⟨Z910,(R Z5150 u84 84),Z910,Z910⟩,⟨Z1755,Z6718,Z1755,Z1755⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R (R Z7469 u80 80) u99 99) u104 104),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R (R Z4188 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4431,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z971,Z5193,Z971,Z971⟩,⟨Z1827,Z6760,Z1827,Z1827⟩,⟨(R u57 Z2940 57),(R Z7526 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z267,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),Z267,Z267⟩,⟨(R u71 Z1167 71),(R (R Z5417 u124 124) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),Z6887,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3413,(R Z7741 u99 99),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4874 u12 12) u76 76) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,(R (R Z5586 u124 124) u127 127),Z1379,Z1379⟩,⟨Z2310,(R Z7027 u104 104),Z2310,Z2310⟩,Z3620⟩,⟨⟨(R u7 Z720 7),(R Z5053 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1600,(R Z5777 u124 124),Z1600,Z1600⟩,⟨(R u121 Z2547 121),(R Z7265 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3824⟩⟩,⟨⟨⟨Z35,(R Z4583 u124 124),Z35,Z35⟩,⟨Z1046,(R Z5267 u127 127),Z1046,Z1046⟩,⟨Z1905,(R Z6801 u104 104),Z1905,Z1905⟩,⟨(R u57 Z3021 57),Z7567,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4794 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1222,(R Z5453 u127 127),Z1222,Z1222⟩,⟨Z2171,Z6919,Z2171,Z2171⟩,⟨Z3469,(R (R Z7777 u99 99) u104 104),Z3469,Z3469⟩⟩,⟨⟨Z493,(R (R (R (R Z4903 u12 12) u76 76) u124 124) u127 127),Z493,Z493⟩,⟨Z1399,(R Z5646 u127 127),Z1399,Z1399⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z7070 u80 80),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3677⟩,⟨⟨(R Z783 u12 12),(R Z5084 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5812 u124 124),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2625,Z7319,Z2625,Z2625⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4715 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,Z5316,Z1079,Z1079⟩,⟨(R (R Z1950 u46 46) u54 54),Z6831,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7594,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4819 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1279 121),(R Z5502 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,(R (R Z6939 u80 80) u99 99),Z2222,Z2222⟩,⟨Z3519,(R (R Z7824 u99 99) u104 104),Z3519,Z3519⟩⟩,⟨⟨Z615,(R Z4950 u124 124),Z615,Z615⟩,⟨Z1458,(R Z5686 u127 127),Z1458,Z1458⟩,⟨Z2427,Z7097,Z2427,Z2427⟩,Z3722⟩,⟨⟨Z875,(R (R Z5126 u84 84) u127 127),Z875,Z875⟩,⟨Z1724,(R Z5849 u127 127),Z1724,Z1724⟩,⟨Z2719,(R Z7413 u80 80),Z2719,Z2719⟩,Z4100⟩⟩,⟨⟨⟨Z164,(R (R (R Z4749 u12 12) u76 76) u124 124),Z164,Z164⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5380 u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1997 7),(R Z6858 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3353,Z7693,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4847 u12 12) u76 76) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1346,(R Z5541 u127 127),Z1346,Z1346⟩,⟨Z2253,Z6976,Z2253,Z2253⟩,Z3568⟩,⟨⟨Z657,(R Z5010 u124 124),Z657,Z657⟩,⟨Z1554,(R Z5736 u124 124),Z1554,Z1554⟩,⟨(R u64 Z2464 64),(R Z7152 u99 99),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3782⟩,⟨⟨(R Z914 u84 84),(R (R Z5163 u84 84) u124 124),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1760,(R Z6724 u99 99),Z1760,Z1760⟩,⟨Z2825,(R Z7483 u80 80),Z2825,Z2825⟩,(R Z4252 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4464 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z976,Z5210,Z976,Z976⟩,⟨Z1836,(R Z6781 u80 80),Z1836,Z1836⟩,⟨(R u57 Z2947 57),Z7543,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z271,(R (R Z4774 u12 12) u76 76),Z271,Z271⟩,⟨(R u71 Z1174 71),Z5425,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2125 121),Z6891,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3427,(R (R Z7749 u99 99) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4881 u12 12) u76 76) u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1386,(R Z5597 u127 127),Z1386,Z1386⟩,⟨(R (R Z2320 u46 46) u61 61),Z7055,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3641⟩,⟨⟨(R u71 Z742 71),(R Z5060 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1604 u127 127),(R Z5784 u124 124),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2556,Z7287,Z2556,Z2556⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4636,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1054,(R Z5283 u124 124),Z1054,Z1054⟩,⟨Z1920,Z6808,Z1920,Z1920⟩,⟨(R u57 Z3031 57),(R Z7573 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4799 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1229 u84 84),(R Z5471 u124 124),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u110 Z2180 110),Z6923,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3473,(R Z7787 u104 104),Z3473,Z3473⟩⟩,⟨⟨(R Z518 u12 12),(R Z4911 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1407,Z5658,Z1407,Z1407⟩,⟨(R u126 (R u110 Z2390 110) 126),(R (R Z7075 u80 80) u99 99),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3691⟩,⟨⟨(R u1 Z817 1),(R Z5089 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),(R Z5822 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2640 116),Z7353,(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z87,(R (R (R Z4733 u12 12) u76 76) u84 84),Z87,Z87⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5338 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u110 Z1968 110),Z6839,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7608,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4828 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5509,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2236 u99 99),Z6947,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3528,(R Z7834 u104 104),Z3528,Z3528⟩⟩,⟨⟨Z628,Z4961,Z628,Z628⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5701 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2448 u127 127),Z7124,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3737⟩,⟨⟨Z882,(R Z5134 u84 84),Z882,Z882⟩,⟨Z1735,(R (R Z5862 u124 124) u127 127),Z1735,Z1735⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7445 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4120 u127 127)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4754 u12 12) u76 76) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),(R Z5395 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2041,(R Z6865 u99 99),Z2041,Z2041⟩,⟨Z3372,(R (R Z7713 u99 99) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4857 u12 12) u76 76) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1359,(R Z5550 u127 127),Z1359,Z1359⟩,⟨(R Z2264 u12 12),Z6993,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3579⟩,⟨⟨Z683,(R Z5020 u127 127),Z683,Z683⟩,⟨Z1564,(R Z5746 u127 127),Z1564,Z1564⟩,⟨(R u110 Z2481 110),Z7167,(R u110 Z2481 110),(R u110 Z2481 110)⟩,Z3787⟩,⟨⟨Z924,(R (R Z5171 u84 84) u127 127),Z924,Z924⟩,⟨Z1764,(R Z6733 u80 80),Z1764,Z1764⟩,⟨(R Z2849 u56 56),(R Z7494 u99 99),(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z4348⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29343 ok29343)
