import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s38215 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391845) (lf 57349) (lf 57349)) (node (lf 125906229436549) (lf 1080958476085624876) (lf 125906229436549) (lf 125906229436549)) (node (lf 127556839309448) (lf 1130507969201946632) (lf 127556839309448) (lf 127556839309448)) (node (lf 15906726093) (lf 138003608223832) (lf 15906726093) (lf 15906726093))) (node (node (lf 1400971) (lf 123151745286151) (lf 1400971) (lf 1400971)) (node (lf 11879678096) (lf 900819985864589366) (lf 11879678096) (lf 11879678096)) (node (lf 6107603027) (lf 134700107235348) (lf 6107603027) (lf 6107603027)) (node (lf 9224480056518695862450) (lf 675616915288408076) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12147925125) (lf 8265042150715703230492) (lf 12147925125) (lf 12147925125)) (node (lf 66524816023607) (lf 8855491099955487916090) (lf 66524816023607) (lf 66524816023607)) (node (lf 1126020317460381850) (lf 1130500274231050272) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260681) (lf 7010591492808599076886) (lf 3260681) (lf 3260681))) (node (node (lf 1279038238836817932) (lf 14362001472) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1728707) (lf 9150593979034708475980) (lf 1728707) (lf 1728707)) (node (lf 9003074083391570215076) (lf 134701583630378) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375413) (lf 7010591501604692099110) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 126456052375714) (lf 819754092523339828) (lf 126456052375714) (lf 126456052375714)) (node (lf 129207314800843) (lf 1103464381473275916) (lf 129207314800843) (lf 129207314800843)) (node (lf 61030076833871) (lf 6051198663690790535176) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 112711552966797) (lf 1117012563684425818) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550824099) (lf 8265060179407863906358) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 1103475377260806166) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 792710506137124876) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615985488019) (lf 1053928083168247836) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015911276715) (lf 1117009263874179136) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245099727) (lf 1130534359092019232) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195157) (lf 8560027925209495666714) (lf 3195157) (lf 3195157))) (node (node (lf 12819112095) (lf 13422805064) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289283) (lf 1117009264277127252) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526567) (lf 1130525564072607792) (lf 131407143526567) (lf 131407143526567)) (node (lf 3309887) (lf 882802289357127728) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630618117) (lf 918820095219302428) (lf 4630618117) (lf 4630618117)) (node (lf 1053944578863022218) (lf 1116991671687970868) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 129756131049668) (lf 1103489670241091596) (lf 129756131049668) (lf 129756131049668)) (node (lf 62129856913457) (lf 7231871349203642138632) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10805715085) (lf 10470015004) (lf 10805715085) (lf 10805715085)) (node (lf 9002857884217955877012) (lf 1080963974583681078) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16577716439) (lf 1103509462121775126) (lf 16577716439) (lf 16577716439)) (node (lf 2056381) (lf 720657309608706068) (lf 2056381) (lf 2056381))) (node (node (lf 101165808402580) (lf 136350985551916) (lf 101165808402580) (lf 101165808402580)) (node (lf 1564735) (lf 1080989262411497536) (lf 1564735) (lf 1564735)) (node (lf 6510288929) (lf 1103503965503078436) (lf 6510288929) (lf 6510288929)) (node (lf 3375389) (lf 765699903489130528) (lf 3375389) (lf 3375389))) (node (node (lf 15100813471) (lf 14362329174) (lf 15100813471) (lf 15100813471)) (node (lf 8412670170696942895236) (lf 1026943868799320160) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642313) (lf 1103492972131467326) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490125) (lf 107758045757508) (lf 3490125) (lf 3490125)))) (node (node (node (lf 319495) (lf 100059853537291) (lf 319495) (lf 319495)) (node (lf 103915460010125) (lf 1026919679543509044) (lf 103915460010125) (lf 103915460010125)) (node (lf 1958095) (lf 1130491477332590612) (lf 1958095) (lf 1958095)) (node (lf 1666396739890462770) (lf 5903624713299868942348) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161207443) (lf 819740902544556060) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 8633995063081749282874) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691900407449987498068) (lf 1103489671180615706) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 925793) (lf 999880487445594132) (lf 925793) (lf 925793))) (node (node (lf 120409073885339) (lf 112162400469046) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356228129) (lf 8043744296414825070664) (lf 35738356228129) (lf 35738356228129)) (node (lf 15504007331) (lf 134701315194918) (lf 15504007331) (lf 15504007331)) (node (lf 3227943) (lf 7231916400593078714404) (lf 3227943) (lf 3227943))) (node (node (lf 11476983971) (lf 136354877866086) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 1103464381204840456) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 1103512763743715396) (lf 1925227) (lf 1925227)) (lf 3211609)))) (node (node (node (node (lf 548869) (lf 3539301) (lf 548869) (lf 548869)) (node (lf 1026919682161262724) (lf 918828890439909420) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 58829979639883) (lf 1130514566271811592) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177901) (lf 1103509466953613406) (lf 16175177901) (lf 16175177901))) (node (node (lf 9887652997285959254020) (lf 8456241163) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131953275011216) (lf 1008906378532094006) (lf 131953275011216) (lf 131953275011216)) (node (lf 14430150867) (lf 1103509461987557396) (lf 14430150867) (lf 14430150867)) (node (lf 2007221) (lf 693631313797922828) (lf 2007221) (lf 2007221))) (node (node (lf 1237015) (lf 8265096193911231774748) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 954873077803057216) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701915) (lf 1130507970812559392) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195149) (lf 882787995705966614) (lf 3195149) (lf 3195149))) (node (node (lf 86322065875085) (lf 15435874368) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 9150611993433217990732) (lf 1613893) (lf 1613893)) (node (lf 13208400242012188368994) (lf 1130534359763107882) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3506485) (lf 828753596807315494) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597579) (lf 3359091) (lf 1597579) (lf 1597579)) (node (lf 58827831877675) (lf 837768491032854580) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478226456714) (lf 1103469879031496716) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13503584177088541540430) (lf 8191020976244990836744) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 7527046286980976582794) (lf 1117021359777448042) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 31339638464533) (lf 9150539923744552026166) (lf 31339638464533) (lf 31339638464533)) (node (lf 1531272257522401300) (lf 1130504671606538262) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8121032761) (lf 828739302619283468) (lf 8121032761) (lf 8121032761))) (node (node (lf 10805764245) (lf 98967589650476) (lf 10805764245) (lf 10805764245)) (node (lf 9224227824150620029098) (lf 117656200593472) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1008928926708973726) (lf 1130496975964553252) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3162391) (lf 828746999737548826) (lf 3162391) (lf 3162391))) (node (node (lf 14966579355) (lf 136353133035596) (lf 14966579355) (lf 14966579355)) (node (lf 125907840344261) (lf 1008923972731666518) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911015) (lf 1103489673193881656) (lf 16040911015) (lf 16040911015)) (node (lf 3195205) (lf 855785089639366712) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 524299) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 9150485879449511854132) (lf 24741897609229) (lf 24741897609229)) (node (lf 129756131000460) (lf 137998105182220) (lf 129756131000460) (lf 129756131000460)) (node (lf 62129454063665) (lf 792708307113869320) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879587985) (lf 9150359765465805717532) (lf 11879587985) (lf 11879587985)) (node (lf 34638441930775) (lf 954865381221597242) (lf 34638441930775) (lf 34638441930775)) (node (lf 1108007568553951382) (lf 1130491477735243802) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 137455329968316) (lf 8560027921910960783380) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 1269787) (lf 109963242962996) (lf 1269787) (lf 1269787)) (node (lf 69823216705591) (lf 1080990361923141696) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101313184) (lf 1130534359360454692) (lf 15101313184) (lf 15101313184)) (node (lf 3178785) (lf 828750298272432160) (lf 3178785) (lf 3178785))) (node (node (lf 15100813457) (lf 136354072559706) (lf 15100813457) (lf 15100813457)) (node (lf 15503794371) (lf 1117015861346893920) (lf 15503794371) (lf 15503794371)) (node (lf 136904835916005) (lf 134702925807678) (lf 136904835916005) (lf 136904835916005)) (node (lf 3244369) (lf 999910174259544138) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1188989884648439812) (lf 1053942377691824182) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8707655931444491223180) (lf 1116991672091082804) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395977) (lf 1130494775867523092) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007251) (lf 6493920523659648335884) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 8412553052910864777244) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 8265105217603160948794) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 134700509823002) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 1071938082557329428) (lf 3187075) (lf 3187075))) (node (node (lf 6862900449933387776138) (lf 136351656640566) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362592289) (lf 8265123239698251857992) (lf 4362592289) (lf 4362592289)) (node (lf 1876069) (lf 1130531060959739942) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 8191147092427720228900) (lf 3162411) (lf 3162411))) (node (node (lf 15235113123) (lf 15704506474) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745221) (lf 1103469878763061256) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407546245323) (lf 134703731114058) (lf 131407546245323) (lf 131407546245323)) (lf 3359067)))) (node (node (node (node (lf 155659) (lf 3228009) (lf 155659) (lf 155659)) (node (lf 56628540137507) (lf 8486511174787770613804) (lf 56628540137507) (lf 56628540137507)) (node (lf 99740291233317385855918090) (lf 137997836812296) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8855504637150434525356) (lf 5460866824533992112136) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9887797121271134789636) (lf 1008916274136809479) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 3959873587) (lf 1116992771199598646) (lf 3959873587) (lf 3959873587)) (node (lf 14698602707) (lf 1103466581167652886) (lf 14698602707) (lf 14698602707)) (node (lf 8523800631) (lf 720652911562194956) (lf 8523800631) (lf 8523800631))) (node (node (lf 1252047979033059334) (lf 8265123215508996046876) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 1531963) (lf 1117002666804314176) (lf 1531963) (lf 1531963)) (node (lf 12913288357932669026382) (lf 134700912476192) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3326221) (lf 1071939182068957206) (lf 3326221) (lf 3326221))) (node (node (lf 103914654638221) (lf 1032256) (lf 103914654638221) (lf 103914654638221)) (node (lf 55531042054213) (lf 1053954471447314508) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643239) (lf 1103489672657010736) (lf 128108608643239) (lf 128108608643239)) (node (lf 3522871) (lf 855775194571587622) (lf 3522871) (lf 3522871)))) (node (node (node (lf 873787397950750852) (lf 3506547) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 10994736881380117200906) (lf 837768495193604148) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 44535388921925) (lf 1103473177566429196) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192058063) (lf 6051225685288554807304) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1187979) (lf 100066027552796) (lf 1187979) (lf 1187979)) (node (lf 1387139475112755220) (lf 8634058111277509328950) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1098995421161226388) (lf 1103492969447112726) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905708437736) (lf 675621313871790100) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12416458903) (lf 116559775957036) (lf 12416458903) (lf 12416458903)) (node (lf 9224227823600260169882) (lf 1117012562409111616) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843297) (lf 1103486373316771876) (lf 1843297) (lf 1843297)) (node (lf 3293463) (lf 1044919782925336602) (lf 3293463) (lf 3293463))) (node (node (lf 8191210140627843104918) (lf 125358553464916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907571875973) (lf 9150593986731289870426) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129454243941) (lf 138001057972280) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162443) (lf 882806687403638840) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000375941) (lf 16644137080) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 8265105214304626065460) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 1130531059214909452) (lf 7449747535) (lf 7449747535)) (node (lf 132507124990184) (lf 8560172030501967134728) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1812111379) (lf 8264952078723155656732) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 1053944574500143162) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348809) (lf 1130494776270176282) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826438225983) (lf 792714903646765076) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10404224881745549475850) (lf 125356405981236) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1432213954964701238) (lf 1117024657037197376) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 6913040483) (lf 1103483074916057126) (lf 6913040483) (lf 6913040483)) (node (lf 3293473) (lf 1071944679627096096) (lf 3293473) (lf 3293473))) (node (node (lf 2885984291) (lf 136354475212896) (lf 2885984291) (lf 2885984291)) (node (lf 15503843523) (lf 1080990362862747750) (lf 15503843523) (lf 15503843523)) (node (lf 136904835915977) (lf 1130531062570352702) (lf 136904835915977) (lf 136904835915977)) (lf 3375445))) (node (node (node (lf 13490069641) (lf 918836587893719098) (lf 13490069641) (lf 13490069641)) (node (lf 1450033) (lf 8043618185729653817398) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298487368) (lf 1103483073708097556) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 2023635) (lf 7453151215494289850380) (lf 2023635) (lf 2023635))) (node (node (lf 10182981046450943836164) (lf 981870486714056732) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651925158) (lf 8855419042361449857082) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558295504352788506) (lf 1130531060154433562) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3252619) (lf 8560009908611962896406) (lf 3252619) (lf 3252619))) (node (node (lf 8043618172539877081226) (lf 123157785346106) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1597507) (lf 8634112164368642523208) (lf 1597507) (lf 1597507)) (node (lf 13134550210374361710628) (lf 1103483075184492586) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3309867) (lf 8781478931584518651940) (lf 3309867) (lf 3309867))) (node (node (lf 55528894275589) (lf 9150395803058917769260) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933703852041) (lf 1103473177297993736) (lf 48933703852041) (lf 48933703852041)) (node (lf 129207851638955) (lf 1130534361910591562) (lf 129207851638955) (lf 129207851638955)) (lf 3162463)))) (node (node (node (node (lf 548899) (lf 3441003) (lf 548899) (lf 548899)) (node (lf 10847144912192639614982) (lf 1026915281496997932) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120410282221763) (lf 1103512759717183496) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856929871) (lf 6272523563778688778248) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 112711552868493) (lf 1008922871206674443) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148170899) (lf 9150485880549023481910) (lf 12148170899) (lf 12148170899)) (node (lf 14698569875) (lf 1103472078725873686) (lf 14698569875) (lf 14698569875)) (node (lf 16712130791) (lf 738667310608580620) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642899) (lf 1026906485403975708) (lf 14429642899) (lf 14429642899)) (node (lf 105016045559979) (lf 112158642372672) (lf 105016045559979) (lf 105016045559979)) (node (lf 123710025195727) (lf 1103503965234642976) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260687) (lf 720660608680460314) (lf 3260687) (lf 3260687))) (node (node (lf 846763051944411276) (lf 123158724870216) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 97926681115943860034904068) (lf 9150593983432754987092) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16577798375) (lf 138000521101360) (lf 16577798375) (lf 16577798375)) (node (lf 3506491) (lf 855777393594843178) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 837764100167843978) (lf 981883680853590068) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1495239061920104516) (lf 1130500272888872972) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131957436235982) (lf 6493992579054663139336) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1695883) (lf 123155772080156) (lf 1695883) (lf 1695883)) (node (lf 103915996881045) (lf 1008906380545622070) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232775720983) (lf 134700241453078) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056427) (lf 693635711844433940) (lf 2056427) (lf 2056427))) (node (node (lf 12416360585) (lf 125355869110316) (lf 12416360585) (lf 12416360585)) (node (lf 12685058221) (lf 1053965465221333056) (lf 12685058221) (lf 12685058221)) (node (lf 53332689952801) (lf 1130514568150859812) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244315) (lf 738678305724858400) (lf 3244315) (lf 3244315))) (node (node (lf 158336117121052) (lf 123159664394326) (lf 158336117121052) (lf 158336117121052)) (node (lf 125908377182341) (lf 1053962168028708954) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454243913) (lf 1103509464403476536) (lf 62129454243913) (lf 62129454243913)) (node (lf 3293515) (lf 104459510874174) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221666949) (lf 918828891312324652) (lf 13221666949) (lf 13221666949)) (node (lf 103915728511141) (lf 8412724202890844700724) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695947) (lf 1130485979774369812) (lf 1695947) (lf 1695947)) (node (lf 132506990739632) (lf 999873890375893000) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 12013707411) (lf 7527091322972686172188) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 8043681238323460374586) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769429) (lf 1103483074110750746) (lf 66526963769429) (lf 66526963769429)) (node (lf 1040449) (lf 882786896194338836) (lf 1040449) (lf 1040449))) (node (node (lf 10404369013426299748362) (lf 12080627764) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12819316894) (lf 8043699260418551283784) (lf 12819316894) (lf 12819316894)) (node (lf 15772459235) (lf 1103492970520854566) (lf 15772459235) (lf 15772459235)) (node (lf 3260709) (lf 765702101975515172) (lf 3260709) (lf 3260709))) (node (node (lf 11208532131) (lf 136354743648356) (lf 11208532131) (lf 11208532131)) (node (lf 126457663258818) (lf 1103458883646619656) (lf 126457663258818) (lf 126457663258818)) (node (lf 136905372803273) (lf 134703328395332) (lf 136905372803273) (lf 136905372803273)) (lf 3490133))) (node (node (node (lf 352267) (lf 1053944576715079738) (lf 352267) (lf 352267)) (node (lf 167133284016172) (lf 8633913996089433210934) (lf 167133284016172) (lf 167133284016172)) (node (lf 12396716473473078771784) (lf 1103492969312894996) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2056371) (lf 8559955859918876213260) (lf 2056371) (lf 2056371))) (node (node (lf 14295408787) (lf 1080949679992602652) (lf 14295408787) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 1008908579568877626) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 1130494776672829472) (lf 120410684874907) (lf 120410684874907)) (node (lf 3547567) (lf 6789149499130388987926) (lf 3547567) (lf 3547567))) (node (node (lf 15944730714125) (lf 12483280954) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 1117002667207360584) (lf 13624713411) (lf 13624713411)) (node (lf 128108474179749) (lf 1103492970789290026) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244337) (lf 90165859713060) (lf 3244337) (lf 3244337))) (node (node (lf 125905692565667) (lf 918828887084367916) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638012101) (lf 1103478674856214536) (lf 15638012101) (lf 15638012101)) (node (lf 9224435015574619766954) (lf 134705744511056) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3318163))))) (node (node (node (node (node (lf 90117) (lf 3424613) (lf 90117) (lf 90117)) (node (lf 810742502000967812) (lf 1116987273641459756) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1663051) (lf 1103489669972656136) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 134705744511064) (lf 15906726061) (lf 15906726061))) (node (node (lf 1663115) (lf 123151745286155) (lf 1663115) (lf 1663115)) (node (lf 16107577516) (lf 918834384642506806) (lf 16107577516) (lf 16107577516)) (node (lf 5704933443) (lf 137998642118676) (lf 5704933443) (lf 5704933443)) (node (lf 2040053) (lf 8559964867118130970636) (lf 2040053) (lf 2040053))) (node (node (lf 14295408773) (lf 9150485866255372320796) (lf 14295408773) (lf 14295408773)) (node (lf 66524816023605) (lf 1053944575842664506) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956382669815962) (lf 1103483074513403936) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293449) (lf 828744800714293270) (lf 3293449) (lf 3293449))) (node (node (lf 1279039888305586188) (lf 14630469696) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1859779) (lf 1008918475173527628) (lf 1859779) (lf 1859779)) (node (lf 9003074085041038983332) (lf 138000118513706) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391797) (lf 7231952430489609371686) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597573) (lf 3309935) (lf 1597573) (lf 1597573)) (node (lf 15436529831) (lf 8043600170231632674868) (lf 15436529831) (lf 15436529831)) (node (lf 129207314768067) (lf 1130485979237498892) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826438324303) (lf 7010429355525432049672) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 6346382602072256233604) (lf 119856096591962) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550824083) (lf 8486421108292781178934) (lf 12550824083) (lf 12550824083)) (node (lf 1531272257522516036) (lf 1130496975025029142) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16577650871) (lf 7010591487311040937996) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782145171) (lf 9150666010240467468316) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911276699) (lf 116556688949312) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245099679) (lf 1103473179177041956) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227925) (lf 6789149501329412243482) (lf 3227925) (lf 3227925))) (node (node (lf 14966595743) (lf 116561923440716) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311491) (lf 8855419057754612645974) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007335) (lf 1130534360165761072) (lf 15504007335) (lf 15504007335)) (node (lf 3350935) (lf 882802289893998640) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 85771236130844) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 98964502741044) (lf 1417261) (lf 1417261)) (node (lf 112713499443340) (lf 1103492968776024076) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584210993) (lf 6494019600652427411464) (lf 7584210993) (lf 7584210993))) (node (node (lf 11879456909) (lf 774704902110019612) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424645268) (lf 1116992771602710582) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14967038103) (lf 1103512760656707606) (lf 14967038103) (lf 14967038103)) (node (lf 2007277) (lf 720657310145576980) (lf 2007277) (lf 2007277))) (node (node (lf 101165137297544) (lf 11543756844) (lf 101165137297544) (lf 101165137297544)) (node (lf 35738356244535) (lf 1117018059967332416) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510223393) (lf 1130525563267301412) (lf 6510223393) (lf 6510223393)) (node (lf 3440925) (lf 6789194540624220913696) (lf 3440925) (lf 3440925))) (node (node (lf 10805813393) (lf 123159932829786) (lf 10805813393) (lf 10805813393)) (node (lf 8412670172895966150788) (lf 1035951068054077536) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282196226605860044872) (lf 1130514569895690302) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3539277) (lf 1044942872669454404) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1122313) (lf 100064886784054) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 1053941277307781172) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 1103472078591655956) (lf 16040845519) (lf 16040845519)) (node (lf 2023669) (lf 6051198665889813790732) (lf 2023669) (lf 2023669))) (node (node (lf 12013756563) (lf 837755296893321244) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841255) (lf 918836587021303866) (lf 105015642841255) (lf 105015642841255)) (node (lf 12691900403601495457864) (lf 1130511268944838682) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 925761) (lf 1044916484390387732) (lf 925761) (lf 925761))) (node (node (lf 120407194820755) (lf 119858981978166) (lf 120407194820755) (lf 120407194820755)) (node (lf 4362592313) (lf 8265105225299742343240) (lf 4362592313) (lf 4362592313)) (node (lf 15772442819) (lf 137999850078246) (lf 15772442819) (lf 15772442819)) (node (lf 3260711) (lf 7453277329477995986980) (lf 3260711) (lf 3260711))) (node (node (lf 12013854883) (lf 15436071014) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852101) (lf 1130485978969063432) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076604459) (lf 1130534361507938372) (lf 61030076604459) (lf 61030076604459)) (lf 3227993)))) (node (node (node (node (lf 155655) (lf 3359079) (lf 155655) (lf 155655)) (node (lf 8412526040113556504708) (lf 9150539918246993887276) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979607107) (lf 134699301863432) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906676941) (lf 1130531064717836382) (lf 15906676941) (lf 15906676941))) (node (node (lf 9887797112474035109892) (lf 9329164352) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1466419) (lf 1035927976698970166) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 1130531059751780372) (lf 14698586323) (lf 14698586323)) (node (lf 8121147479) (lf 693631314334793740) (lf 8121147479) (lf 8121147479))) (node (node (lf 1252030384766599174) (lf 9150539909450900865052) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 16711622839) (lf 963880277192015936) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701911) (lf 1103489671583268896) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244301) (lf 909809593470238742) (lf 3244301) (lf 3244301))) (node (node (lf 103914386186389) (lf 15704342592) (lf 103914386186389) (lf 103914386186389)) (node (lf 55530236715075) (lf 8855473095452583051340) (lf 55530236715075) (lf 55530236715075)) (node (lf 13208400238713586335782) (lf 1103483075587145776) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3522869) (lf 8191183122324250886182) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (node (lf 10994520700901422022666) (lf 8264979113515059462196) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8634058123378647646346) (lf 1130491476795719692) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13503584176538450182222) (lf 8781316786604770230280) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 7527046286980775231620) (lf 136348771008632) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1387139475112869924) (lf 954863185017077814) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 117112149942421) (lf 1103486372377247766) (lf 117112149942421) (lf 117112149942421)) (node (lf 8120901689) (lf 855760900920426508) (lf 8120901689) (lf 8120901689))) (node (node (lf 10134659209) (lf 100067101294636) (lf 10134659209) (lf 10134659209)) (node (lf 9224227824150620029082) (lf 1008926169741606976) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008928926708908190) (lf 1103478676735262756) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211543) (lf 7231979445490303877146) (lf 3211543) (lf 3211543))) (node (node (lf 12819095703) (lf 13691240524) (lf 12819095703) (lf 12819095703)) (node (lf 112713432342661) (lf 1080981566769725526) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781927) (lf 1103492971728814136) (lf 16577781927) (lf 16577781927)) (node (lf 3227973) (lf 855785090176237624) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000343173) (lf 14362435670) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 7896161325630509187124) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 134699570364428) (lf 1695823) (lf 1695823)) (node (lf 132507192107185) (lf 855758701897170952) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 792721505079361672) (lf 774704906270769180) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 31339772698647) (lf 981886979388473402) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 1103472078994309146) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523735135) (lf 6789149498030877360148) (lf 8523735135) (lf 8523735135))) (node (node (lf 50029725442067) (lf 112162266251316) (lf 50029725442067) (lf 50029725442067)) (node (lf 1432179870104240182) (lf 1117019159478976576) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 15101313184) (lf 1103475378334548006) (lf 15101313184) (lf 15101313184)) (node (lf 3211553) (lf 855771895499833376) (lf 3211553) (lf 3211553))) (node (node (lf 1008894837821505680) (lf 14630764634) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14430101705) (lf 1053967665586847844) (lf 14430101705) (lf 14430101705)) (node (lf 128108608659657) (lf 138001460691006) (lf 128108608659657) (lf 128108608659657)) (node (lf 3260753) (lf 127550328864848) (lf 3260753) (lf 3260753)))) (node (node (node (lf 145140366778374) (lf 102258876825607) (lf 145140366778374) (lf 145140366778374)) (node (lf 8707709976289488486540) (lf 837769590544482358) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418185) (lf 1103475377126588436) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007219) (lf 6789068428839538032652) (lf 2007219) (lf 2007219))) (node (node (lf 29139004465157) (lf 8633913981795782049820) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802505322663) (lf 8265123232001670463546) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909840411) (lf 137999044706330) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 7010456384819777716246) (lf 3195139) (lf 3195139))) (node (node (lf 8043492070650799079562) (lf 12214845494) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35737953509409) (lf 981894678385999944) (lf 35737953509409) (lf 35737953509409)) (node (lf 57731139018789) (lf 1103512761730449446) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195179) (lf 8781442902787499622436) (lf 3195179) (lf 3195179))) (node (node (lf 8338730055520019054755) (lf 136355548954736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166948361) (lf 1130491476527284232) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411962059) (lf 138002265997386) (lf 131407411962059) (lf 131407411962059)) (lf 3440987)))) (node (node (node (node (lf 286731) (lf 3309929) (lf 286731) (lf 286731)) (node (lf 1324087979878400006) (lf 9150593961442522431532) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 99740291233317385788735498) (lf 1103503963624030216) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 5682227753418909384712) (lf 1957999) (lf 1957999))) (node (node (lf 112709673787525) (lf 981896878281670732) (lf 112709673787525) (lf 112709673787525)) (node (lf 12282405043) (lf 100064014368822) (lf 12282405043) (lf 12282405043)) (node (lf 14430134467) (lf 1130488178931875862) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 720652912099065868) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777044238822162438) (lf 981870489130188828) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638576050203) (lf 109959619084352) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913288357932668993614) (lf 137999447359520) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3162383) (lf 6051252716781923729434) (lf 3162383) (lf 3162383))) (node (node (lf 103914386137229) (lf 112163608428616) (lf 103914386137229) (lf 103914386137229)) (node (lf 55531042086981) (lf 9150666036628746534988) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726957799) (lf 1103492971191943216) (lf 135805726957799) (lf 135805726957799)) (node (lf 3277113) (lf 882796791798988838) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 102815948431523) (lf 900818886352961588) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921869) (lf 1130494775330652172) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411994831) (lf 7010456377123196321800) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1302673) (lf 10469507100) (lf 1302673) (lf 1302673)) (node (lf 99517816152213) (lf 9150566945342316298294) (lf 99517816152213) (lf 99517816152213)) (node (lf 134154714382484) (lf 1130514567211335702) (lf 134154714382484) (lf 134154714382484)) (node (lf 136905708437688) (lf 6051225691885624573972) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12416376969) (lf 117659287601196) (lf 12416376969) (lf 12416376969)) (node (lf 12685107381) (lf 119855223881792) (lf 12685107381) (lf 12685107381)) (node (lf 53332690018385) (lf 1130507971080994852) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326231) (lf 7231862355198526914592) (lf 3326231) (lf 3326231))) (node (node (lf 1318945) (lf 126458065109076) (lf 1318945) (lf 1318945)) (node (lf 125908377247941) (lf 1008926171754922074) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500755045) (lf 134702523154488) (lf 66527500755045) (lf 66527500755045)) (node (lf 3195211) (lf 909828285167910968) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074117765) (lf 1032203) (lf 11074117765) (lf 11074117765)) (node (lf 103915460059301) (lf 9150548929844295155764) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989323) (lf 1103512759985618956) (lf 6375989323) (lf 6375989323)) (node (lf 1085498367919587504) (lf 8781532959386884407304) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1812127763) (lf 9150395794262824747036) (lf 1812127763) (lf 1812127763)) (node (lf 93696104703966975552176150) (lf 1080966172667019322) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 66526963769431) (lf 1103475377529241626) (lf 66526963769431) (lf 66526963769431)) (node (lf 1040505) (lf 855765298430066708) (lf 1040505) (lf 1040505))) (node (node (lf 10404368996933625331722) (lf 126455917625396) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 105015911309471) (lf 131949851967552) (lf 105015911309471) (lf 105015911309471)) (node (lf 7181475939) (lf 1130504672680280102) (lf 7181475939) (lf 7181475939)) (node (lf 3326241) (lf 6789149506826970382372) (lf 3326241) (lf 3326241))) (node (node (lf 3422855203) (lf 15033417824) (lf 3422855203) (lf 3422855203)) (node (lf 15503909059) (lf 1117019159881777254) (lf 15503909059) (lf 15503909059)) (node (lf 136905372803301) (lf 1130534361105285182) (lf 136905372803301) (lf 136905372803301)) (lf 3391829))) (node (node (node (lf 109960827576452) (lf 981886982677020730) (lf 109960827576452) (lf 109960827576452)) (node (lf 62126769446957) (lf 8264979114614571089974) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396644407632502292552) (lf 1103486372243030036) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2023603) (lf 666609716033650700) (lf 2023603) (lf 2023603))) (node (node (lf 10182981059645083369476) (lf 1008892084880932892) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651925142) (lf 981886981804605498) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066955) (lf 1130534358689366042) (lf 122610245066955) (lf 122610245066955)) (node (lf 3285391) (lf 6125057705276382412822) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 126456320278586) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 1035937873914544200) (lf 5033730115) (lf 5033730115)) (node (lf 1603336999258325028) (lf 1130504672948715562) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3326251) (lf 855774095059959844) (lf 3326251) (lf 3326251))) (node (node (lf 10773132750418740527108) (lf 837764092986343468) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729796874249) (lf 1130494775062216712) (lf 57729796874249) (lf 57729796874249)) (node (lf 9224444023324234498250) (lf 16442392656) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3244383)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 1053936879261270060) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206375243971) (lf 1130534357481406472) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826572574823) (lf 6493884492663606050824) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 95118293049477) (lf 116557561708628) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550856883) (lf 900819989488533558) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 1130493676490096662) (lf 1744981) (lf 1744981)) (node (lf 16712130775) (lf 8560027917512914272268) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282224791) (lf 1035913684658733084) (lf 12282224791) (lf 12282224791)) (node (lf 103916399648939) (lf 981901273039798336) (lf 103916399648939) (lf 103916399648939)) (node (lf 123710025195679) (lf 1130525562998865952) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293455) (lf 6789140494130157486106) (lf 3293455) (lf 3293455))) (node (node (lf 846764701413179532) (lf 125357748158536) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 112713432342723) (lf 1008922873220038740) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805324288167) (lf 134701986283568) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522875) (lf 1044928579018358826) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 1053936882281627786) (lf 1008905279020466228) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1495237412451287052) (lf 1103483073171226636) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407344877774) (lf 6789140484234552836104) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1695903) (lf 125354795368476) (lf 1695903) (lf 1695903)) (node (lf 9002857885867424759972) (lf 8634112154473037873206) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856315822162) (lf 137998776336406) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2056411) (lf 693635712381304852) (lf 2056411) (lf 2056411))) (node (node (lf 12416458889) (lf 126455380754476) (lf 12416458889) (lf 12416458889)) (node (lf 12685058205) (lf 1080987063388209216) (lf 12685058205) (lf 12685058205)) (node (lf 6510338081) (lf 134701180911652) (lf 6510338081) (lf 6510338081)) (node (lf 3277083) (lf 8560027928508030550048) (lf 3277083) (lf 3277083))) (node (node (lf 158336117375009) (lf 125358687682646) (lf 158336117375009) (lf 158336117375009)) (node (lf 8412670172896167502018) (lf 1080983765792981082) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66528037642341) (lf 1103512762938409016) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342667) (lf 999903577189777470) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221798021) (lf 1116987274916986924) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 8855446060660679245876) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 1103466581033435156) (lf 14966972619) (lf 14966972619)) (node (lf 811091) (lf 1044909887320686600) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 8264961085922410414108) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 900822188511789114) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865737) (lf 1130504671874973722) (lf 66526426865737) (lf 66526426865737)) (node (lf 991345) (lf 882786896731209748) (lf 991345) (lf 991345))) (node (node (lf 120407194837147) (lf 102266795671606) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819284126) (lf 7896161336625625464904) (lf 12819284126) (lf 12819284126)) (node (lf 15369789635) (lf 1130514568285077542) (lf 15369789635) (lf 15369789635)) (node (lf 3309861) (lf 765702102512386084) (lf 3309861) (lf 3309861))) (node (node (lf 11476967587) (lf 15301853284) (lf 11476967587) (lf 11476967587)) (node (lf 126458200129730) (lf 1130480481410842632) (lf 126458200129730) (lf 126458200129730)) (node (lf 1080992019110461640) (lf 134703328460868) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3539285))) (node (node (node (lf 614411) (lf 1116994971498381370) (lf 614411) (lf 614411)) (node (lf 1369155863667154988) (lf 8855274924974350483510) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 12396716473473078755400) (lf 1130514567077117972) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1859795) (lf 8781316788803793485836) (lf 1859795) (lf 1859795))) (node (node (lf 10537312389) (lf 1116978477548437532) (lf 10537312389) (lf 10537312389)) (node (lf 1515577) (lf 8634112156672061128762) (lf 1515577) (lf 1515577)) (node (lf 1126021967331868874) (lf 1103475377931894816) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3178761) (lf 747680007421476886) (lf 3178761) (lf 3178761))) (node (node (lf 18143888187405) (lf 13422362688) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161584323) (lf 9150539935839179931724) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229124) (lf 1130514568553513002) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260721) (lf 6789167522324991524902) (lf 3260721) (lf 3260721))) (node (node (lf 125906229436579) (lf 954857684640202796) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490495625) (lf 1130500272620437512) (lf 13490495625) (lf 13490495625)) (node (lf 9224444022773874507946) (lf 134706147213392) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3342687))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 155653) (lf 155653)) (node (lf 1026919682631049378) (lf 94566456229932) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 50032947060803) (lf 1130511267736879112) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175177957) (lf 134706147213400) (lf 16175177957) (lf 16175177957))) (node (node (lf 1155085) (lf 128649974513671) (lf 1155085) (lf 1155085)) (node (lf 131953275011216) (lf 954863182198341686) (lf 131953275011216) (lf 131953275011216)) (node (lf 5704933395) (lf 1103503964429336596) (lf 5704933395) (lf 5704933395)) (node (lf 2007269) (lf 6051225687487578062860) (lf 2007269) (lf 2007269))) (node (node (lf 14295670933) (lf 8633995046589074866204) (lf 14295670933) (lf 14295670933)) (node (lf 1405158271937331252) (lf 1080966173606936634) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1826911) (lf 1130504672277626912) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 855766398478565398) (lf 3326217) (lf 3326217))) (node (node (lf 88521223397525) (lf 15033172032) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161633475) (lf 8486529206778466173004) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 1130525563669954602) (lf 1892455) (lf 1892455)) (node (lf 3424565) (lf 7453313359374526644262) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204363) (lf 3342703) (lf 1204363) (lf 1204363)) (node (lf 126456052375714) (lf 8264961099116549947444) (lf 126456052375714) (lf 126456052375714)) (node (lf 8043708269824413548682) (lf 1103466580496564236) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13503521126143666995278) (lf 666607517010395144) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 7526974222789667537028) (lf 1117018061242564708) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 6863008549520194945170) (lf 918834387998048310) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1531272257522515988) (lf 1130500273559961622) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2039929) (lf 7231952416195958210572) (lf 2039929) (lf 2039929))) (node (node (lf 118209782210711) (lf 1080949680932519964) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015911211163) (lf 1008923970718318656) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008928926708973774) (lf 1130494776941264932) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3277077) (lf 7010555466210603302938) (lf 3277077) (lf 3277077))) (node (node (lf 10671579287) (lf 123158993305676) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182403) (lf 8855446079352376918102) (lf 125908377182403) (lf 125908377182403)) (node (lf 16577847527) (lf 1103486374658949176) (lf 16577847527) (lf 16577847527)) (node (lf 3547567) (lf 1071953475720118320) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 11543863340) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 7822320306140008218676) (lf 26941055131685) (lf 26941055131685)) (node (lf 129756131049612) (lf 1130514566540247052) (lf 129756131049612) (lf 129756131049612)) (node (lf 62129856716849) (lf 765686709349597192) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805715081) (lf 8043555121041219354652) (lf 10805715081) (lf 10805715081)) (node (lf 1499191) (lf 900822184887844922) (lf 1499191) (lf 1499191)) (node (lf 135804653068439) (lf 1130534358420930582) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007229) (lf 738671708118220820) (lf 2007229) (lf 2007229))) (node (node (lf 101165808402568) (lf 100067638165556) (lf 101165808402568) (lf 101165808402568)) (node (lf 69823350956091) (lf 125352782102592) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843422) (lf 1103509463061299236) (lf 1843422) (lf 1843422)) (node (lf 3490077) (lf 792721501253402656) (lf 3490077) (lf 3490077))) (node (node (lf 15100813469) (lf 128657491050586) (lf 15100813469) (lf 15100813469)) (node (lf 8412670172896167501956) (lf 1053965466563592288) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13282196226605860028488) (lf 134702925742142) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3178833) (lf 1044942872669519940) (lf 3178833) (lf 3178833)))) (node (node (node (lf 145136138895364) (lf 918834388870463542) (lf 145136138895364) (lf 145136138895364)) (node (lf 6936768500368374268044) (lf 9150666023434607001652) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750412365) (lf 1130493676355878932) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056437) (lf 6124985642184786214924) (lf 2056437) (lf 2056437))) (node (node (lf 14161240211) (lf 7527109337371195686940) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 954865384040333370) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691900407449987498056) (lf 1103492969715548186) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 794689) (lf 1071938082557263892) (lf 794689) (lf 794689))) (node (node (lf 120409073901723) (lf 123157516910646) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356162593) (lf 9150548940839411433544) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772442787) (lf 1103503965637296166) (lf 15772442787) (lf 15772442787)) (node (lf 3309863) (lf 792723699739787300) (lf 3309863) (lf 3309863))) (node (node (lf 15235080355) (lf 131957099724906) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874309) (lf 1103466580228128776) (lf 57729796874309) (lf 57729796874309)) (node (lf 1630363545429098570) (lf 134703731048522) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3277145)))) (node (node (node (node (lf 286727) (lf 3408231) (lf 286727) (lf 286727)) (node (lf 1026919682631049348) (lf 8634058105779951190060) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 99739700883462732043010058) (lf 137997836746760) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676909) (lf 1130534363252768862) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887797121270128132100) (lf 918844280247222279) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3691421747) (lf 1053942375476887606) (lf 3691421747) (lf 3691421747)) (node (lf 14295916739) (lf 1103512760522489876) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 6051252709085342334988) (lf 8523800679) (lf 8523800679))) (node (node (lf 1252047976952643590) (lf 8265105201110486532124) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 16711622837) (lf 1008916274136809536) (lf 16711622837) (lf 16711622837)) (node (lf 69825364451415) (lf 1103492970118201376) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260685) (lf 82469278318614) (lf 3260685) (lf 3260685))) (node (node (lf 103914386186381) (lf 16107044928) (lf 103914386186381) (lf 103914386186381)) (node (lf 46734412161093) (lf 9150621000632472748108) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777123) (lf 1130504673351368752) (lf 131407277777123) (lf 131407277777123)) (node (lf 3359031) (lf 8560118003799113007142) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 3424627) (lf 1597587) (lf 1597587)) (node (lf 10994736873683535806474) (lf 8633913994989921583156) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8634058124478159274122) (lf 1103472078054785036) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192090855) (lf 675614716802023432) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 647179) (lf 94568469331996) (lf 647179) (lf 647179)) (node (lf 1387139475112869908) (lf 8265123229802647207990) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 134154714497220) (lf 1130507970141470742) (lf 134154714497220) (lf 134154714497220)) (node (lf 66527500640313) (lf 7010438369321756573716) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12416376981) (lf 11543248940) (lf 12416376981) (lf 12416376981)) (node (lf 9224227824150619963546) (lf 1053962166686400576) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1008928926440472734) (lf 1130500274499485732) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227927) (lf 855768596964950042) (lf 3227927) (lf 3227927))) (node (node (lf 14966579351) (lf 117661971955796) (lf 14966579351) (lf 14966579351)) (node (lf 125908377215173) (lf 8634085152666482901082) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870068535266394278) (lf 1130514569493037112) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342661) (lf 8191210153817619808312) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074084997) (lf 16107044871) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 8265096207105371308084) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 1103503963892465676) (lf 5436465227) (lf 5436465227)) (node (lf 132507192074417) (lf 882780299124572168) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1204243) (lf 6715425576528734748700) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 1008908577555349562) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 1130493676758532122) (lf 48934106603593) (lf 48934106603593)) (node (lf 8523735103) (lf 747678907372978196) (lf 8523735103) (lf 8523735103))) (node (node (lf 50031738724379) (lf 117659824472116) (lf 50031738724379) (lf 50031738724379)) (node (lf 1432213955031851066) (lf 1080992560946430016) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1843360) (lf 1130496976098770982) (lf 1843360) (lf 1843360)) (node (lf 3244321) (lf 855771896036704288) (lf 3244321) (lf 3244321))) (node (node (lf 1335331) (lf 125359358771296) (lf 1335331) (lf 1335331)) (node (lf 15503843529) (lf 9150666049822886068324) (lf 15503843529) (lf 15503843529)) (node (lf 136905372803303) (lf 1103503967247908926) (lf 136905372803303) (lf 136905372803303)) (lf 3293521))) (node (node (node (lf 9731907717) (lf 102258876825611) (lf 9731907717) (lf 9731907717)) (node (lf 8707709974640019669132) (lf 7379535399074901999670) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192781) (lf 1130496974890811412) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056439) (lf 7010429357724455305228) (lf 2056439) (lf 2056439))) (node (node (lf 46732801187861) (lf 837755301054070812) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322647) (lf 8486484160886587736122) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558297154224275530) (lf 134700509888538) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3219847) (lf 8559982887014198624278) (lf 3219847) (lf 3219847))) (node (node (lf 8043618172539944263818) (lf 12482773050) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362543153) (lf 9150593976835685220424) (lf 4362543153) (lf 4362543153)) (node (lf 1603338648727339076) (lf 1130534359494672422) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3244331) (lf 7010591500505180471332) (lf 3244331) (lf 3244331))) (node (node (lf 1351717) (lf 16107159664) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 1103472077786349576) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411962027) (lf 1130525565817438282) (lf 131407411962027) (lf 131407411962027)) (lf 3490139)))) (node (node (node (node (lf 286739) (lf 3342697) (lf 286739) (lf 286739)) (node (lf 1324114368157466630) (lf 1008900882987483180) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 120410416455883) (lf 1130525561388253192) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856929895) (lf 5903588682303826657288) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 95118293082253) (lf 1008918476045942860) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550840499) (lf 7822320307239519846454) (lf 12550840499) (lf 12550840499)) (node (lf 14430134419) (lf 1103469879702585366) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 6789140486433576091660) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671546515) (lf 9150593952646429409308) (lf 10671546515) (lf 10671546515)) (node (lf 1414164371814629418) (lf 1008918473160097856) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12913288357382577635406) (lf 134700912541728) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3211535) (lf 6789122479731647971354) (lf 3211535) (lf 3211535))) (node (node (lf 846764701413228692) (lf 116561655005256) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 97926090784102505085681668) (lf 8265105231896812109908) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040927463) (lf 1130514568956166192) (lf 16040927463) (lf 16040927463)) (node (lf 3359035) (lf 1071947978161979430) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 129205167038635) (lf 954862082686713908) (lf 129205167038635) (lf 129205167038635)) (node (lf 42336231399437) (lf 1103475376589717516) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080995317913796814) (lf 6051252706886319079432) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1695889) (lf 109961632350236) (lf 1695889) (lf 1695889)) (node (lf 103916265447589) (lf 981884782781349942) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 134700241387542) (lf 1761367) (lf 1761367)) (node (lf 1121531563521933496) (lf 6789095454835348815892) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10805747849) (lf 119858310889516) (lf 10805747849) (lf 10805747849)) (node (lf 12685107373) (lf 1026943867054456896) (lf 12685107373) (lf 12685107373)) (node (lf 53332690018337) (lf 1103489671851704356) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162395) (lf 7453223284083444187168) (lf 3162395) (lf 3162395))) (node (node (lf 53330676293661) (lf 136353669906516) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289221) (lf 8855473103149164445786) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273498697) (lf 1103503966845255736) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244363) (lf 882809985938522174) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221601413) (lf 1138814) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 8265123228703135580212) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 1130534357749841932) (lf 7449731147) (lf 7449731147)) (node (lf 132507124990128) (lf 74772696924168) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10134659219) (lf 6863008536317934354460) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 1116994970222854202) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882121) (lf 1130496975293464602) (lf 66526426882121) (lf 66526426882121)) (node (lf 1040497) (lf 855765298966937620) (lf 1040497) (lf 1040497))) (node (node (lf 10404369013426366930954) (lf 131953475846196) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 105015844192414) (lf 136347898544192) (lf 105015844192414) (lf 105015844192414)) (node (lf 7181492323) (lf 1130507971215212582) (lf 7181492323) (lf 7181492323)) (node (lf 3178789) (lf 7010510435711887654948) (lf 3178789) (lf 3178789))) (node (node (lf 6644080675) (lf 126459138850916) (lf 6644080675) (lf 6644080675)) (node (lf 15503909071) (lf 9150666053121420951658) (lf 15503909071) (lf 15503909071)) (node (lf 132506789388489) (lf 1103492972534120516) (lf 132506789388489) (lf 132506789388489)) (lf 3424597))) (node (node (node (lf 106507) (lf 1008908580441292858) (lf 106507) (lf 106507)) (node (lf 167130062790700) (lf 8412553067204515938358) (lf 167130062790700) (lf 167130062790700)) (node (lf 12396716465226540220488) (lf 1130507970007253012) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2056419) (lf 666609716570521612) (lf 2056419) (lf 2056419))) (node (node (lf 10537312403) (lf 1026906483658850332) (lf 10537312403) (lf 10537312403)) (node (lf 9076626847213796245654) (lf 8412724206189379584058) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 1103472079396962336) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 6789140491931134230550) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236565) (lf 131953878499386) (lf 18143888236565) (lf 18143888236565)) (node (lf 11880144581317376901187) (lf 1053952272424058952) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 1603338648727093284) (lf 1130507971483648042) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3178801) (lf 7453367401470543560740) (lf 3178801) (lf 3178801))) (node (node (lf 10773348923200854310916) (lf 7527109346167288709164) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333745161) (lf 1103475376321282056) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224444023324234498218) (lf 134705073340496) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3277151)))) (node (node (node (node (lf 1138821) (lf 3162479) (lf 1138821) (lf 1138821)) (node (lf 12215181474) (lf 1116987274044571692) (lf 12215181474) (lf 12215181474)) (node (lf 129207314784459) (lf 1103463281961631756) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826572574799) (lf 5682263782215928414216) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112710479093893) (lf 1008926172627337306) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388643) (lf 7822338321638029361206) (lf 12282388643) (lf 12282388643)) (node (lf 48933972369429) (lf 1103473178237517846) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130743) (lf 6789149493632830849036) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429708439) (lf 8855491083462813499420) (lf 14429708439) (lf 14429708439)) (node (lf 103916399648923) (lf 1008922871206674496) (lf 103916399648923) (lf 103916399648923)) (node (lf 123710025162959) (lf 1103509462792863776) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326223) (lf 738675006653104154) (lf 3326223) (lf 3326223))) (node (node (lf 10805829787) (lf 131954818023496) (lf 10805829787) (lf 10805829787)) (node (lf 117111478853827) (lf 9150611997831264501844) (lf 117111478853827) (lf 117111478853827)) (node (lf 15638257831) (lf 138000521166896) (lf 15638257831) (lf 15638257831)) (node (lf 3244351) (lf 828759094365454384) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 1053944578930204810) (lf 1053941275965259828) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 112713566560397) (lf 1103486371706159116) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 738665111585325064) (lf 1974385) (lf 1974385))) (node (node (lf 113260302041226) (lf 126454307012636) (lf 113260302041226) (lf 113260302041226)) (node (lf 9002857885867424759956) (lf 8855491097756464660534) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967038163) (lf 1103503964563554326) (lf 14967038163) (lf 14967038163)) (node (lf 2056379) (lf 6051252713483388846100) (lf 2056379) (lf 2056379))) (node (node (lf 828750302433935496) (lf 128654404042796) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12684992669) (lf 1117015860944044096) (lf 12684992669) (lf 12684992669)) (node (lf 6510288977) (lf 137999715794980) (lf 6510288977) (lf 6510288977)) (node (lf 3293467) (lf 6789149504627947126816) (lf 3293467) (lf 3293467))) (node (node (lf 10805829789) (lf 131955757547606) (lf 10805829789) (lf 10805829789)) (node (lf 7822338331541218279556) (lf 1117012562812010586) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454227529) (lf 1130534360702631992) (lf 62129454227529) (lf 62129454227529)) (node (lf 3440973) (lf 999903577189843006) (lf 3440973) (lf 3440973)))) (node (node (node (lf 73735) (lf 98965375664180) (lf 73735) (lf 73735)) (node (lf 130304007577765) (lf 9150593965840568942644) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714443) (lf 1130488178797658132) (lf 16040714443) (lf 16040714443)) (node (lf 811059) (lf 5534689831825006821388) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 8633895967397272535068) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 8043699252721969889338) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769417) (lf 1103486372645683226) (lf 66526963769417) (lf 66526963769417)) (node (lf 991329) (lf 909808493958610964) (lf 991329) (lf 991329))) (node (node (lf 102814874558611) (lf 12214337590) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015844192414) (lf 8265096218100487585864) (lf 105015844192414) (lf 105015844192414)) (node (lf 15369789603) (lf 134701315129382) (lf 15369789603) (lf 15369789603)) (node (lf 3162407) (lf 6789194542823244169252) (lf 3162407) (lf 3162407))) (node (node (lf 12013838499) (lf 128658296356966) (lf 12013838499) (lf 12013838499)) (node (lf 126458200178888) (lf 1103463281693196296) (lf 126458200178888) (lf 126458200178888)) (node (lf 1117020816129425608) (lf 1130525565414785092) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3408215))) (node (node (node (lf 1155211) (lf 102263910547514) (lf 1155211) (lf 1155211)) (node (lf 167133284139057) (lf 9150422830154240180278) (lf 167133284139057) (lf 167133284139057)) (node (lf 1728595) (lf 134700107169812) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 7231799293808627335180) (lf 1859763) (lf 1859763))) (node (node (lf 12147990677) (lf 85770363207708) (lf 12147990677) (lf 12147990677)) (node (lf 35737953558581) (lf 8855473085556978401338) (lf 35737953558581) (lf 35737953558581)) (node (lf 1126021967331868826) (lf 1130496975696117792) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3211529) (lf 765694405930991638) (lf 3211529) (lf 3211529))) (node (node (lf 10477894764999764770828) (lf 13690830912) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15235326147) (lf 981896877409255500) (lf 15235326147) (lf 15235326147)) (node (lf 9003074085041039229092) (lf 134701583564842) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309873) (lf 6789194543922755797030) (lf 3309873) (lf 3309873))) (node (node (lf 125906229502117) (lf 1008900880973955116) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012041) (lf 1103483072902791176) (lf 15638012041) (lf 15638012041)) (node (lf 16175177963) (lf 138004682096720) (lf 16175177963) (lf 16175177963)) (lf 3514795))))) (node (node (node (node (node (lf 286725) (lf 3506533) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 8265060173910305767468) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979623499) (lf 1103492968507588616) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177933) (lf 138004682096728) (lf 16175177933) (lf 16175177933))) (node (node (lf 42334217805837) (lf 136348770959424) (lf 42334217805837) (lf 42334217805837)) (node (lf 16107577488) (lf 981884780365217846) (lf 16107577488) (lf 16107577488)) (node (lf 6107619411) (lf 1130525562193559572) (lf 6107619411) (lf 6107619411)) (node (lf 2007253) (lf 6789095450437302304780) (lf 2007253) (lf 2007253))) (node (node (lf 7822230220957683957892) (lf 7896161312436369653788) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1405189058262908980) (lf 1116994970625966138) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 53332690034775) (lf 1103486373048336416) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178765) (lf 7453367393773962166294) (lf 3178765) (lf 3178765))) (node (node (lf 88521223397517) (lf 15301640256) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235375299) (lf 8855464088253328293964) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 1130531061228175402) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473717) (lf 828753596270444582) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 819754096684089396) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 1130488178260787212) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13503584177088541573198) (lf 666607517547266056) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 7527046280383705464964) (lf 1117019160754192486) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1482805) (lf 8265096208204882935862) (lf 1482805) (lf 1482805)) (node (lf 1531270608053633044) (lf 1103483073842315286) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121032793) (lf 7453313345080875483148) (lf 8121032793) (lf 8121032793))) (node (node (lf 963870386419851410) (lf 1116978477951549468) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 102816351084699) (lf 1117010363385823296) (lf 102816351084699) (lf 102816351084699)) (node (lf 8265145767599913156766) (lf 1103475378200330276) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326229) (lf 7010591495007622332442) (lf 3326229) (lf 3326229))) (node (node (lf 12819095707) (lf 125358016593996) (lf 12819095707) (lf 12819095707)) (node (lf 117111747322053) (lf 9150593984532266614870) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805726941351) (lf 1130507972423172152) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457347) (lf 7453340390867895566392) (lf 3457347) (lf 3457347)))) (node (node (node (lf 4630814725) (lf 12214255627) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 8265042163909842763828) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062962225558880396) (lf 134699570298892) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584161873) (lf 7231916385199915925512) (lf 7584161873) (lf 7584161873))) (node (node (lf 11879456905) (lf 8486276978811053899804) (lf 11879456905) (lf 11879456905)) (node (lf 34638441930791) (lf 918836583665762362) (lf 34638441930791) (lf 34638441930791)) (node (lf 16577650839) (lf 1103469879971020826) (lf 16577650839) (lf 16577650839)) (node (lf 1941693) (lf 738671708655091732) (lf 1941693) (lf 1941693))) (node (node (lf 101165808386184) (lf 12080119860) (lf 101165808386184) (lf 101165808386184)) (node (lf 69823350956087) (lf 1053968763756265536) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101313184) (lf 1103512761596231716) (lf 15101313184) (lf 15101313184)) (node (lf 3522845) (lf 7010591498306157215776) (lf 3522845) (lf 3522845))) (node (node (lf 123705863938193) (lf 131956025983066) (lf 123705863938193) (lf 123705863938193)) (node (lf 14430052547) (lf 1080987064327864416) (lf 14430052547) (lf 14430052547)) (node (lf 132506789404901) (lf 138001460625470) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211601) (lf 1071964470836396100) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1188989884648439812) (lf 981884783653765174) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8707709976289488486564) (lf 1080962875072053300) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192783) (lf 1103473178103300116) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007267) (lf 6272559594774731063308) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 8043618171436002656284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 8043744288718243676218) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691900407449987481672) (lf 1130514567479771162) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3162371) (lf 999880487445659668) (lf 3162371) (lf 3162371))) (node (node (lf 120409073868947) (lf 131953610063926) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362592305) (lf 963880279876485192) (lf 4362592305) (lf 4362592305)) (node (lf 8634112179769926238370) (lf 1130525563401519142) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326247) (lf 792723700276658212) (lf 3326247) (lf 3326247))) (node (node (lf 12013887651) (lf 136355146301546) (lf 12013887651) (lf 12013887651)) (node (lf 44535120437257) (lf 1130488177992351752) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630361895557480490) (lf 138002265931850) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3342681)))) (node (node (node (node (lf 548871) (lf 3539303) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 8412724198492798189612) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 134699301928968) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906480301) (lf 1130534363923857512) (lf 15906480301) (lf 15906480301))) (node (node (lf 9887797121271134789642) (lf 918844284475113544) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 3959857203) (lf 1080963973643763766) (lf 3959857203) (lf 3959857203)) (node (lf 14295916691) (lf 1130534358286712852) (lf 14295916691) (lf 14295916691)) (node (lf 8523800663) (lf 6789122472035066576908) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256777044238822162438) (lf 9150548916650155622428) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 136351858475188) (lf 1080973869248479296) (lf 136351858475188) (lf 136351858475188)) (node (lf 12913153249393756520526) (lf 1130514567882424352) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3293453) (lf 999881586957287446) (lf 3293453) (lf 3293453))) (node (node (lf 88521223348365) (lf 16643981376) (lf 88521223348365) (lf 88521223348365)) (node (lf 55530505183301) (lf 1035940072937799756) (lf 55530505183301) (lf 55530505183301)) (node (lf 15638257891) (lf 1130507971886301232) (lf 15638257891) (lf 15638257891)) (node (lf 3408183) (lf 8781478932684030279718) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597603) (lf 3473779) (lf 1597603) (lf 1597603)) (node (lf 10994736881380184383498) (lf 9150422829054728552500) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1679437) (lf 1130493675819008012) (lf 1679437) (lf 1679437)) (node (lf 132507192090831) (lf 5903651732698609958920) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 148439304323078) (lf 98966515908636) (lf 148439304323078) (lf 148439304323078)) (node (lf 1387137825643986964) (lf 8486484158687564480566) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 134154714497172) (lf 1103489670912180246) (lf 134154714497172) (lf 134154714497172)) (node (lf 136905775456441) (lf 675621313334919188) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805764233) (lf 109962706092076) (lf 10805764233) (lf 10805764233)) (node (lf 9224218816401005428890) (lf 1080983764853276736) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1004422578034032798) (lf 1103483074781839396) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3277079) (lf 855768597501820954) (lf 3277079) (lf 3277079))) (node (node (lf 14966841503) (lf 123159530176596) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853765) (lf 8855446081551400173658) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908841) (lf 134702523088952) (lf 1908841) (lf 1908841)) (node (lf 3490121) (lf 7453367412465659838520) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13221568645) (lf 16107044875) (lf 13221568645) (lf 13221568645)) (node (lf 103915728511147) (lf 9150539922645040398388) (lf 103915728511147) (lf 103915728511147)) (node (lf 6376005711) (lf 1130525561656688652) (lf 6376005711) (lf 6376005711)) (node (lf 132507057856689) (lf 882780299661443080) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1543675923) (lf 810733699129049116) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 1035930175722225722) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882133) (lf 1103473178505953306) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523604031) (lf 765693306419363860) (lf 8523604031) (lf 8523604031))) (node (node (lf 50031738707987) (lf 123157382692916) (lf 50031738707987) (lf 50031738707987)) (node (lf 1432213955031851062) (lf 128651317035072) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 1859683) (lf 1130500274633703462) (lf 1859683) (lf 1859683)) (node (lf 3277089) (lf 8191210140623480274976) (lf 3277089) (lf 3277089))) (node (node (lf 2617548835) (lf 126458870415456) (lf 2617548835) (lf 2617548835)) (node (lf 15503909065) (lf 1117018060370149476) (lf 15503909065) (lf 15503909065)) (node (lf 132506789404873) (lf 1130525565012131902) (lf 132506789404873) (lf 132506789404873)) (lf 3342673))) (node (node (node (lf 13490004101) (lf 102263910039610) (lf 13490004101) (lf 13490004101)) (node (lf 8707709976289488437388) (lf 7527109351664846848054) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192777) (lf 1103478675661520916) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023651) (lf 7231790286609372577804) (lf 2023651) (lf 2023651))) (node (node (lf 10182836931262867980292) (lf 900805692213428252) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7010591510958326464662) (lf 8634058113476532584506) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224275482) (lf 1130525562596212762) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227907) (lf 6789122477532624715798) (lf 3227907) (lf 3227907))) (node (node (lf 8043618171440365453450) (lf 119859250413626) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362477601) (lf 1008916276150272072) (lf 4362477601) (lf 4362477601)) (node (lf 1603338648727339044) (lf 1130500274902138922) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3260715) (lf 828752496758816804) (lf 3260715) (lf 3260715))) (node (node (lf 55528894341157) (lf 16644030584) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333810761) (lf 1130493675550572552) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407411765419) (lf 1130531063375659082) (lf 131407411765419) (lf 131407411765419)) (lf 3539291)))) (node (node (node (node (lf 548883) (lf 3359083) (lf 548883) (lf 548883)) (node (lf 1324114369164140550) (lf 9150611975841031946284) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 129206509478091) (lf 1103509461182251016) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826572574827) (lf 6051162634893771505672) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112710479126669) (lf 1117004867103031372) (lf 112710479126669) (lf 112710479126669)) (node (lf 12148170915) (lf 8265042165009354391606) (lf 12148170915) (lf 12148170915)) (node (lf 14698569923) (lf 1130491477466808342) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 738667310071709708) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159251) (lf 1008892086894460956) (lf 12282159251) (lf 12282159251)) (node (lf 1414164371814629402) (lf 1053954470104891456) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195735) (lf 137999447425056) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244303) (lf 720660608143589402) (lf 3244303) (lf 3244303))) (node (node (lf 846764701413228684) (lf 117661166649416) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 97926681079912863791333380) (lf 9150548947436481200212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777063) (lf 134701986218032) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440955) (lf 792726998811541546) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 129205167022243) (lf 963869282075672628) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388872717) (lf 1130496974353940492) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957436268750) (lf 6272631650169745866760) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1302667) (lf 117658213859356) (lf 1302667) (lf 1302667)) (node (lf 101716973625493) (lf 9150593966940080570422) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106587159) (lf 137998776270870) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905574121656) (lf 7010456383720266088468) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 12416458901) (lf 123156845821996) (lf 12416458901) (lf 12416458901)) (node (lf 12685107357) (lf 1035951066443415616) (lf 12685107357) (lf 12685107357)) (node (lf 6510338129) (lf 1103492970386636836) (lf 6510338129) (lf 6510338129)) (node (lf 3195163) (lf 738678305187987488) (lf 3195163) (lf 3195163))) (node (node (lf 158333969637404) (lf 14228111444) (lf 158333969637404) (lf 158333969637404)) (node (lf 125907840311429) (lf 8855491117547673960538) (lf 125907840311429) (lf 125907840311429)) (node (lf 66528037642343) (lf 1130525564609478712) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260747) (lf 882809986475393086) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11074183301) (lf 94562295316487) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125925) (lf 9150566944242804670516) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449862223) (lf 1103464382010146836) (lf 7449862223) (lf 7449862223)) (node (lf 132507124957360) (lf 1044909887320621064) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 10403094675) (lf 819740898383806492) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957911) (lf 102263037624378) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332425) (lf 1130500273828397082) (lf 53332287332425) (lf 53332287332425)) (node (lf 1040481) (lf 7453367392674450538516) (lf 1040481) (lf 1040481))) (node (node (lf 85232590957988797898440714) (lf 136351522422836) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12819316918) (lf 7822338331533634011208) (lf 12819316918) (lf 12819316918)) (node (lf 15504023779) (lf 1103489671985922086) (lf 15504023779) (lf 15504023779)) (node (lf 3195173) (lf 6789167521225479897124) (lf 3195173) (lf 3195173))) (node (node (lf 2886000675) (lf 131956697071716) (lf 2886000675) (lf 2886000675)) (node (lf 117661570236610) (lf 1117024657439916144) (lf 117661570236610) (lf 117661570236610)) (node (lf 136904835899593) (lf 1130514570298343492) (lf 136904835899593) (lf 136904835899593)) (lf 3473749))) (node (node (node (lf 221195) (lf 1053944574500093959) (lf 221195) (lf 221195)) (node (lf 1369155863667154988) (lf 8486340043499488362550) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 12396716473473078771788) (lf 1103489670777962516) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 2056403) (lf 8191020978444014092300) (lf 2056403) (lf 2056403))) (node (node (lf 12147925139) (lf 1053928081825726492) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651826838) (lf 9150593969139103825978) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 1130493677161185312) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 7010501420816051503126) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236557) (lf 136351925076026) (lf 18143888236557) (lf 18143888236557)) (node (lf 1614019) (lf 1080973870188331080) (lf 1614019) (lf 1614019)) (node (lf 128108474425509) (lf 1103489672254357546) (lf 128108474425509) (lf 128108474425509)) (node (lf 3211569) (lf 8191264186018032074788) (lf 3211569) (lf 3211569))) (node (node (lf 99517413499043) (lf 8043618180232095678508) (lf 99517413499043) (lf 99517413499043)) (node (lf 12101532535098123517960) (lf 1130496974085505032) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 9224444023324234301610) (lf 138003608223824) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293535)))) (node (node (node (node (lf 1204357) (lf 3260783) (lf 1204357) (lf 1204357)) (node (lf 15436406946) (lf 6863008549512073887796) (lf 15436406946) (lf 15436406946)) (node (lf 120410416439491) (lf 1130484879725854732) (lf 120410416439491) (lf 120410416439491)) (node (lf 69826438324327) (lf 5903624711100845686792) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 112711552835717) (lf 1053962168901124186) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388627) (lf 8043699250522946633782) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 1130494776001740822) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 765688908372852748) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429905047) (lf 9150638988642703196188) (lf 14429905047) (lf 14429905047)) (node (lf 103916399583387) (lf 1080980466318344256) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025162911) (lf 1130531060557086752) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178773) (lf 738675007189975066) (lf 3178773) (lf 3178773))) (node (node (lf 10805829783) (lf 136352864600136) (lf 10805829783) (lf 10805829783)) (node (lf 125907571876035) (lf 9150666041026793046100) (lf 125907571876035) (lf 125907571876035)) (node (lf 16040911075) (lf 1103503966308384816) (lf 16040911075) (lf 16040911075)) (node (lf 3277119) (lf 855780692129726512) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483134469) (lf 85771235622940) (lf 2483134469) (lf 2483134469)) (node (lf 8633913990596238000266) (lf 1080962874132135988) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130305886871693) (lf 1130507969470382092) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856913489) (lf 6789149491433807593480) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731940489) (lf 136349911810076) (lf 9731940489) (lf 9731940489)) (node (lf 9002839869819446395028) (lf 1053942376819408950) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134423) (lf 1130525562327777302) (lf 14430134423) (lf 14430134423)) (node (lf 2056429) (lf 6789122476433113088020) (lf 2056429) (lf 2056429))) (node (node (lf 87970997764232) (lf 131952938975276) (lf 87970997764232) (lf 87970997764232)) (node (lf 851282596235411612) (lf 123153758814272) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 53332287299617) (lf 134701180977188) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326235) (lf 6789167519026456641568) (lf 3326235) (lf 3326235))) (node (node (lf 123705863954589) (lf 136353804124246) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412634141899923931268) (lf 8634103170363527299168) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500738633) (lf 1130511271360757822) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457357) (lf 1044939574134636606) (lf 3457357) (lf 3457357)))) (node (node (node (lf 188423) (lf 837769595577647158) (lf 188423) (lf 188423)) (node (lf 103915728511117) (lf 1008905281033994292) (lf 103915728511117) (lf 103915728511117)) (node (lf 1827023) (lf 1103469879568367636) (lf 1827023) (lf 1827023)) (node (lf 679987) (lf 5682263784414951669772) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 9150404801462079504412) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 8486421110491804434490) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691792317210438565960) (lf 1130507970409906202) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 991297) (lf 81369766690836) (lf 991297) (lf 991297))) (node (node (lf 120407060603027) (lf 109963377180726) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356228145) (lf 9150539933640156676168) (lf 35738356228145) (lf 35738356228145)) (node (lf 15772475619) (lf 137999850012710) (lf 15772475619) (lf 15772475619)) (node (lf 3211559) (lf 7010555471708161441828) (lf 3211559) (lf 3211559))) (node (node (lf 15235063971) (lf 131956831289446) (lf 15235063971) (lf 15235063971)) (node (lf 126458200178882) (lf 1130484879457419272) (lf 126458200178882) (lf 126458200178882)) (node (lf 1117024664621449416) (lf 1103509465208782916) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3178841))) (node (node (node (lf 1269899) (lf 109955995140103) (lf 1269899) (lf 1269899)) (node (lf 132503030833297) (lf 837769594705231926) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839167571) (lf 137998642053140) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 7453160222693544607756) (lf 1728691) (lf 1728691))) (node (node (lf 14295474325) (lf 7822320292945868685340) (lf 14295474325) (lf 14295474325)) (node (lf 66524279136309) (lf 1035930177333149754) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126021967331803290) (lf 1103478676466827296) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3227913) (lf 792716003695263766) (lf 3227913) (lf 3227913))) (node (node (lf 1279039888305635348) (lf 14227767360) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1663171) (lf 8634085144969901506636) (lf 1663171) (lf 1663171)) (node (lf 9003056068993060733092) (lf 138000118448170) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326257) (lf 792724799788285990) (lf 3326257) (lf 3326257))) (node (node (lf 125905692565637) (lf 1053936877918748716) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595131529) (lf 1103486371437723656) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726117) (lf 134705073340504) (lf 15906726117) (lf 15906726117)) (lf 3375461))))))
set_option maxRecDepth 524288 in
private def p38215 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cc0d781ab034e0684842807910ae3192871c3c90061319664d8ccd19ee350c22b909300fa05cc0ba80a300a2319242bd09500fa42b484280790342069c0d581af01661b0435f826710ae340466b8ca51b42115c8708bfb0092028c0b9909380be424a870c05f21bf00e486ec06520cb02bc4b9d0650df5215e84a807d215a25cc84281d1034206ac0d786c10d7e099c12290cb0d761ae442b8c9700be410486ccb871a1d215e03c90d90eea1ba43898769045a436c1b58857140a188c05750db995236dc02f8457015d436613a827906d619146d85085834e06ac0d786bd19aa328c6c2807701a6017c22b80af0e2e1bc4396908506ad432e16c821ca11f208439d504180f211542f1822d0ddb1dac376903d8e2a02ba506c02b211e00bc35d86b9017606bc0d5842d194a326c6498cb3197e09142f184eb141925ce01086c10d7e01f48568267212a1af482082e90436435486c897319464144053842f207a01f401786bb0d7210b4015908f215a008405180bd02e606bc86550d98d7e1ae44ee89e90c3619544f249738d7a08a44bc861f12e5435635c893d1286187c49d50cb99aa36146bd807701a6115c27586f2a15b1af435c90d8a12b1b0435f86bd0d7242b484a807d2196433c86a826721b3078412050d58d7a0d5c16290cf05d2331402f90d502161cb43788717215a42541288d8900f21af41ac81af1c1a417405750d7834e0d6286ac0cd01a6423c67950d387fa01ca867cd6d0d7a434c6d18359215a42541288d8900f2018435e81af1c1a417405787170de21d8486750d3a19635246b681cf212a01f485686c10d7e1af435c827104ce0904015908f19e601dc869909500fa4144225905d017a06bc70650d380c21af405787170de20d5c3b090d1858a084a865d095215a1af412a8d8900f242440d781ab1c1a331482e805f015e1c5c3788761219635b4867d06d219b0b141ab50cba122425485682551b1201e40d78e0d20ba06ac662805f015e1c5c378872d034e33cc06981d921930874842c2c502151d76842875ca18f061c84f50c5806e0192861c065006e323a860c8370eb9425662a90991a4201d484881af0356069c7068cc519e605dc02f9094a17f20e439b50bd8d821afc35e86b904d609bc85cc0812171414635e9050a17709bc85cc1db048142de8598df1216b11346fe50ada13242b2859c6bb21631ae45c347b7815e1cdc41c87148de7054c39b873b0dda1bcc38a87b7015e003c20650af858a0d72856d07d1b12348484880b3035e06ac0d38e0d198a33cc82e906100be01e484950ab8dd242a63a481b8a14f01e41b590a5836e02bc851d0650e9142860958194a13f1af435d909d80fe05b2830d06102ee01f462a509b81660a0284cc6bd212f06841ac508d81a6075c8465095a0ba424e06980af0e261c5438b86e90dda1bc43a487370e5a06e40a985070219424635e8358a11f069c825508d80c2042c109908b8e5e20843b1508982160194843c729210b20dc37d50838e96420641c8720a0ff20f4414507d8d7a1ae483dc08104793fc60418ff0a0f30aa402181f2a0ef1cc40eb821320eb1bd43b2507389d6416a838c765015e1bd438d506b8d7a1aec835420da0c637f2102c20500420832837c6bd05b60d5a836c1d7042541ae06e8170a0d309d4833c0af0eea419641b8712a0c71aec35c82750eea1ba438980af089a416a830c17302ea05dc6478c5520bf0144051505d8d761ae4229905b970e37c249ad0551a9124ce35d86770cda250c49a850d099224ca82cc6bd20af02cc1ae505583b20872829c1d9043d41460598358a09f013c039504d804600bc101504b8d7a1aec824c07f02e1411e22f852ea08b117c264504388be1512820c6bd06ad40fe35e86b90c7640f605d83588f231a1c1d384ac8df31be43c8503b8d0e1aca81cc1e303ca1a0281bc6830ba21ac281ac11f05e940ce0a6817e8f0720ec3c150318d120a4c15e502f83be00c2816c33701fa40b23c6c83d0f1940b63418295061a0af2815c5d90ca140a6343848901fe12ba813c481094920b641686608fab20d43ea502581c61a02811c4ef062e40863f687fd0f311fa641e87e8a03f1a0c2e686b0a03b0324140501b8d06176435850198392153280bc6bd06560cb4150823aa02b1d0c3c2c8350f09404e32686b0838f025c0e38196a02307a411d500f8c021074220500d8d0a12b2805c47f09453f568028b8d8102076c11d425383b6094c11c4b8b898612f40734b8986fe3f525c3c08308b20dfc2164b85970a2e1c2d885bb17192e1e5c985b317152e165c48b870b6e2e12804c279200f1d7441b8774865f1af419a832ea00b1af4197500388be06b42618526a0030f6434f83d69fff20843974ffd88b23fee1ec858f0b321a027fcc333052a0aea7fbc0b90061077e0ee81df0d013fd634f845907b13fce22c83d69fe3116c2164fef8d621a6434d83de9fdb19447f5c46301793fa6337867b09913f9e0d185269fcb113423b47f1906e1fc27f1ca05066a2b5a7f0ca03066a2b5235bc6830d6d3f7e35c86bd16053f7606380729fb70ffc0394fd981920a1a7ebc8370f893f560418459084914a660484eb1829149629480bb0a49080610081fb00613f4e19e86c8900320ec4004fd181ca05aa247c48d091e00c27e7c507090e13b27e6c30112cd) (ReplayFast.packedGroup 6 0x69c0d48dcf00ba1aec35c8b871b8601ec8d3c453015d4696229914ca347363c1668ca4a343075c03c86b90e321d8c05782190b0a188431d905d1c19467e87d8738a33b2afc56850b98ff21dc2696c6b90d7a34b485c8d6ea337466c67950cb83b6432a8cdc3131b111eae41987aaa333076c13551978c9a0a1a8cac07d0d721af4128823ca327193431b5191a1fe02ba8c7c1db04053f5e0578fd708e5463605784791faf3f5c389518b81a2033c6688857193d44ce35d86bd2266042c03f80cd02dd46266b783131b1d461e04090aca1971ae435e8081049a08fa48cd129036d23d60ec90ca91d31af448c88f5068a23a28c2c05d0112019c8c1d1270e154606069810aa2ff0c4c115517d8dba2dba531c0c914c545ee35e90d694c70674825802b10ae01fc33c866d21320be410f80bd14c60a1a8bcc0790455298e31886bf0ca105b603f86c10d761af414080b3018605b450dd04b01ae066a4ffca1b0db227fa51eca630db228f28bbc05d036e042c8bad0fb0e991dbe410876ea2e71aec8b651718f9e1e8c388470f8ee21fe4387516f8186096c140516d8a9a149248fc8f70dbe247a886c07d221945ae36081950d7222a448f9139221b030c12d910c8def1bdc3e7516990ae1ae405d81a90c6e32fc3688cc492e725cc0335167803e01240cd816ea2cb07142a651638b3a088a5e2c6e51789458687d876ca2b71ae48ad89e8a2bf1c6c057515d99be215c656515b8db2262a3e9c83b0fa5456614782aca2a30a3c18b4fdf848235d255fc6b90d7a2afc8a88fdea2ab1ae435e9154a2af19145805155957e2b428a9c0610d721af4836821321de335255fc6b9157e0d0c1a48b4e957f1ae455f8345151945461a38a78a29f0a3c155514da166370a8a5cdc308aa374a8a4c07f0d721af411e5147834e0d728a2c1cd047d215e0d28856a27f01fc35d86bd227d450e03f86bb0d7a00d401b8c3f18ea44fe06b818902dd42161488349062d41ae06090848e431c8441c86fc927f09c483590950de2250c49f913ea28333542f18ce6a0d71af483583588a5314a45f3513f8da6250289bc6bf0d72118c32c8636a0d744dc35c80bb035618ec2d4906aa27b114c890513b817e2bfa89bd0990d8244d484881a7035606bc89b819501fe151c4988941126624dc26c8e00a26f44dc05d80b3016e44ec82f913d227e05dc4998d1aa27f24cc677513d9266313a82fc0b3016e417a89dc6bb0d7e1ae489c80a30152008c02a842d088144e689c913b183e05d4613513b82f605dc62e513998c233240bc8c2aa26f232c36988c8a26b1af41858356a267042c06980cf18b91da641b8768a263115422890b31bcd44be35d86b9170e35ea896c8330ec143560858ca2927f1ae433a866d1286435449e85ad0b9a185c49f512b8496091c69451298e9a449e41986fea24b0184862512382e606da890cb871ab5447e2288d5ea23b017c05790f50225446e09d8bf28f2b20f43ca4b478d722d1c5a4861b169d446609d8bf68eef1dac3bb8278a22f1ae455f8abd0c362aea88ac8390e11419e8338278a2271c4c0575111918637da83fc66120fe1ffa887c6cb1771443602980a2a143428457f510b90721daa879d0f30ec1442603090da9187117c461510782ee02bc04590ff8e2620dc3834aff80fa01240514afb8d7a1ae457f861715f54286360812f214143f636080490096066237bc0af0dee1c72877c1cd0481436e0eb8214a0d71af433c866d05ea0d5a461c6bb118541060158240941b1af486648c3898614ba42bc07f20d51bc642b90bd20fa425435e86f1186e425c46148c580be43b2461c0750d7a33f41ab835905d206bc0d38ca31b0a43fc66a46f1a12a215c46290bd0d821af403c8a0d21320d5c1ac82c505d206bc0d3819721de091c820845721b6091c3788c9719260dac46150419a3633bc87e88c382ee230a378c05f00f202bc38b86f10e5a017c35d86b9021600540699041220b2e1c67350ef9846313c8778c2692eb279411489748dd3017c05787130e2e1ba437886fb0e5a440e0328005021509ee13d80ae8eef20e43bb4a0da12a215c35e8c39212e2832880c72d021543c602f810a941b01e435e8d0106ae0d6417481af034e32946d090ff19ad231685e907d0d821af435d86b905b242641ae821d016e02ec0d781a7005e07340ec8197085a28348788d0119ae30e46968d6f1b4236540bb84eb04922312878c05f21ca43c48809041048a091c61751019a1e31146738ded21ff05dc22b9092a1e31b040cb86bb186e34a466a8cfd1af63614125817709d62312506c1ab016e41f45068ca290af215c0ec90cb10ae425435e9091035e06ac0d381a106ae0b1487850fb90661cb25a4c6b916a62d3430f8b48a1e301f485681d9043e43c42ce90faa1fb346c1b58db6a1f7439435f86bb0d72194c5c390db21f20dac67e8d1f1a1e190487450f98d72262c4c88617131943de35f85cf0ca5436e6548cdb00be034c08590db21eb1cb4879c8330e2d43c68728cd7194a3684877c05f01a6115c876c10b21d71cb4378877d8e2e02ba13dc71b04f61bd637a877ca1d3178c4f2400d8d761ae413a90690eea003402f86e919461da45c3822d21cf178c65950e580ee01e466a48578d7a215c1ac508580fa063c82f4c65906e1ca242bc6c10d7e01f48568267212a)) (q (ReplayFast.packedGroup 6 0x31a486691bf18d228340d78d6710c2334402e91810e5220dc3a481bb0a72357a506ca0d2111349602e91bc98d3473c84491cf0366042443081b1237e01746688d5501a646048f191770e5a30cc0b98175106631a43ce905f1a4a35348f6c3130695473e0d9810910c206c48df91cf19a235548f18c3323da05cc0ba8c6920be34944308cd11aaa353418986bd12d93496121805d232a09546a78d25007209d403291f1a24e1de28f6d1e31866218466891bf016e017435c86bd036e47743a78313104235343bd823d232a090c13a8d4ea3c721846688077237e02dc02e86b90d7a05dc0db91dd0e9e0c4c4108d4d0e1a08f4121803501114776069807723ba05428e7d1e310c20b3466f8077021202cc05b805d23d2371c8f68033006a00e401d8c3f1a6636fc05180a5221a090c21e91a31b86113483451bf90c202cc05b805d0d7a46fc1628357239e0b3466f807723c647a46e391ed006600d401d8c3f1b7e029421e8dc3089a47be832806aa3db218466f80d3036604240d8805d0d76019c37d88370e5204348f5c4b522d93f7e05b86b90d7a07340eb8fdea3d3371c8f3c3f11b95478e43086bd058a0d5c1668cdf01a601740b991e303721d3441986ff0e5a477c08684b51b8e0f8405d83e71b7e47961bb83d6a3c71af41628357059a372c29f8dc6a3bf017403551dd8d761ce439b883310721cb43a5810d23a706e425a85310a49473e35e91bf058a0d5c0d9886100ba1b046688d5500ee034c1a18347239e05cc0ca815101fe1ce439b8ae51ac620cc41c872d0e96043426581b8a39f06cc35e88ed036a153457c51bf8212218402e908919a201dc8c0872f10421c648d5d1ab015d46f601c8064a20300d488051ab8d7619e433686b9227a359c0d782f91aaa46c455f84092241462e2c2863aa20305dc04450c59b12432c6a44861817602dc35d86790cda1ae435e8857034e06a40ce8861237a46fc86282f91aaa359c67c91d123a635348a48241048600ac017816f085a05cc6ad807b22020d948d88d4f235646544108c330e1a0222880d1d1036e45dc3a7918b104231a4386913f011230ca862c0bb0d72461c8ee9101239e4312880c07900f644ba862d1bf237a01748ef80af0e2e43144198005220143168de819d230e33f40d38d75237e02cc05b805d0d761af43898717106e20cc38387490e5a042c86280cd06ca05bc6b781730502478c1218088a3bf46fc8de805d23be001487651dfa37e46f405b805d0d761af48ef816f019a43b28f0c719015d477e0d391e102e647748df91bd22b6067402e80af0e261c5c38c91e3106e20cc41091df0e921cb43cf8247045204446808d8f0372142c1a851e182e601748f080af23c746fc8de819d00ba1c4c38b883710661d24396810b019e478c86286e50371478e615913f18c147860b9819d23be090c0b651df80ba464404451dda30e46fc8de819d0352069c05980b700ba1aec35e8dcf1a36361403c91dd015e1c4c38b883710661c1c3a4872d218a042c1b280cd000a033c6d0816f190e0a040b9913f0486022462751dd83521aec35c91daa37f46f443081a90d761ae416291bf1ace461c6c2807920aa350c87091dba35a47665c38deca35b02ec35c8455235a38328ebc5e31bd946fe430819d034e02ec05b805d0d761ae435e91bf1aaa33e489e91d123a635348a48241048600ac017816f085a05cc6ad807b207a20e43848089186646546a791d586ca41a28e9c86123a244f48ad80bb00ba1ae403c80af0e2620dc37d90b31ab6178c6b6863b0b2a35a403383f31abd474601a8037186644fc634513d8d761ae489e51bf81761ae48df91cf88ae46b482e51cd9aea0b246b951cb86ca09f28e1cdc3059236b28dfc2c5237e470c82a91c98d761ae45c38d38a38f461c82a8d28a38746fc8e151c5970e370a8e1d187058a46f405d80b70d761ae410e802f085a35ec03c90e0a37f461c16291bd22b601ec8df85e320aa47068708d28a37f0b148df91c10b5224d61628934a38302ec35c82250c7607646a451bf80f643848dec86122b6215c64f9187194642cc65985e3198a46ee05d91b98d7246b62d4863aa2d314e423c50ef81661b44314863d050d21b605d86b90b2e18ea430c1a910ae017443691b9197e46a443091ad015e1c5c4198761016e1ae435e906d042643bc651486190ae069c8dc8cad033a325c43686790cda083c17c915b00ba32941b2886122d146e64369088a36f02dc35c86bd20da084c8778cfca113017488187f90eca084c00a8007211146d68778d84a20701743818731220546ce22b905ca1e743cc10b4d1f9a3e193469051b18d761af455a834514e146ae3a7872f016e017435d86bd02160444066850702de05cc0dc514399fa432c67b50c5816e017435d86bd021606dc06691aa90db450c43650a3815e428c0dd486da2b606740d3885700ba1af464b8cad218a468c1b2916910da0d24444516990ae067464b81a7195a0d940d48cbf23521af405790690e26090c41b91490eea328c13e82290c7a45a456b50c590ae43146118035035232fc8d4805d235a43728d7c2430501431642b81a9197e46a402e91ad015e1c4c41b86fb227e431462c51ad80f201d46519195184546a635d86b908a62e1c6595143834e0174166914300ca1bec41b8713235146ae0b9816ea353) (q (ReplayFast.packedGroup 6 0x461c872805d20cd222635f88890ca927ce6e781ad1959222631086bf107521b61b2831313e520ee43686588c43218405d80b700ba1ae435e8621107606ac0cf88890c6e18f46348cd119f235546b3913d00ee450c6a7836504f6090c11e8d4d0a92357c18985391599450e41d819f18d233e44308cd100ee01743108d67227a02bc38988370f8a02ec35c88890c6e18f48908d691abe14e41f9847898d302ec35c88890c761614310886100ba31a46778077228647fe35c86bb1bee46d65c3844d1bd9450e057871710661d8405b86b90d7a482486d91b498d302ec35c88890c76161443080b700ba1aec35e8c691a5a4414120802f039a10b4904807b19cd44168728cd520e7075c9044d2d8d761ae4229910498d301dc05d86b9111218ec2c280b700ba1aec35e8b8718d2073400381d7048244bc22990dc98d348242278c2f88a6379a5a3c31315d5222641d819f0356188443080b700ba1ae435e88891ada33cc6908dd31c1a417403b80af0e2620dc37d8b471b1209040ed8d251a912d1e4308cf300ee017482e80af0e2a20e43b5873701661aec35c831303ae08ac121906120e60552444c83b0356188443086bb0d7222246b38dcf19de2d1c6c28313185e11548ec4c2f968e36140eb886119de01dc02e86bb0d7202bc38a88390ed608c42f191d8968f21846778077017602dc02e86bb0d721af4120802f039a076c2168d431bda00e422a9142911320ec0cf81ab0d7630bc8ff8889242a2d1c67c8d551ab6353c3688c68968f2d1c0d5819f016e1aec35c86bd039a073c7ef82411a5a1b4467e8d7b18d30d946344b4788ae017403b80af0e3220843fa871710661d8438988370eea06ac0cf920904260b1490b86d124262d1c68784eb2361485e2c28457017602dc35c86bd1b8635d46c784eb048208f4017824307be09e425a861b0a29484e3688b4706ca484c8d84b4780ee115c35d8b33168e484e2758d94911320ec0d5819f08ae218405b86b90d7a334466f8cc919ae33543688365048222240e68b46a3ff20ec0d5819f185e115c43080792426334466f8cc919ae075c1b28b46985f115c43086bb0d7230bc8ad8cd123fe2e1c8a051ff90c202ec05b805d0d721af41209195005e07346138075006a450e0579101a4121c4c2c288370df647fa617c4571076067c02e8077015e1c4c41b86fb242630bc6929142985f115c02e8077015e484c90a871910421fd438988370df61c1c41d81ab016e1ae435e92170da230bc2758d7b047a465412191011889485e03b80b70d721af46ba823d232a090c8808c3e985f20ec0cf85110a7235fc43086c10d7646548658197122605dc6928c2ea42b02ec05b86bb0d721af4201842d005e0904897521388ae017403b80af0e3220843cf883b033e06ac35d86b9170e1aec35c91a92422464c6e152118da20c4c1b4834ca3531aec35c86bd23523422902c5e315dd46a668783130bc613ac577483b8c4220ec43080b700ba1ae435e8c93193e32fc03b9207235248146518241005e482405d866d0cee161426483dea41f14e44e152059076188465f91a9193e481c4308c9300ee02ec02e86b9240a3314906c63b24171614904d0710429481641d8621197e218464986bb0d7242cc659919389d6443e2f1910ea24302ec35c91928c4320ec0d68c9f035e32b433c866d05f2188455f91b1240e2184649807700ba44843b287f90e3602bc20490b31965448635e821306860d1c4bc4621907606b464f920710c2324c03b81af195a19e433682f90176017435d86b9240a08542c286210c7632946628b871966115405787130e2a20dc41c87070ed6448465183130bc608c2310d20710c2324c03b8cad00ba45548038cc50c422d1a903c0b70d721af40e681d70482328a902c1ad10762184649807700ba1d943fc871b015e1aec35c8cb7170e1134659512190c206b464980770346325c05b86b90d7a08f48ca82432202308a41dd12123ee20ea8fcc7650ec21fe441987310f3a044c1a7850d239d47de1669088a36f1aec35c845521b12836121823c907721848db8cdf141a48048fc883b23ed480e2f18d74a3ef1aec35c8b871b8613ac4c14b4780ba02bc3898717106e20cc3ba876104fa085431e86150b0a2d1a803c0bb0d7218ec31b85850c7a0854803827ca36f28344309099236e332241dca0d10c247dc900883b19be42646645201834606bc684483b941a47dc8fc9121236e3f7c06980770176017435d86b91b8e113c05787130e2a1c5c41b883910661bec37587370f661d8410a8585170e370c275815302e620ec1b8800923ff0f648fec3e100d120ee05980b700ba006c2068033006a10bc0528c3e905720ec4158660a3f710cc4b051b7a242283435e909906ae0b1402e91b6a3f3373c84c8d1aa3ef448408486790cda0d0416682f923eb1af44b591f3868a256a8dbd1810e5e20843b191b6a3c7090c11551bf99de068c6645121941a042443086bb0cf219b435c8cd119f242640d182f91aaa359c8df912123631aec35e91b106860d1c57951bf941a33e40d18d67021242646aa86790cda0be44308cd1017602dc35d86b90d7a46fc6a68241005e10b46ad84eb239f1aec35e8a8716660d2456551bf941a33e40d18d67213235544308cd10d761ae435e831315964486275912098d313ac5994a0d8d7a) (ReplayFast.packedGroup 6 0x1c5441c87b30ed61cdc87286bb0d7235240aa8153002e46fc1898dd3170e45346e151bf8e3220843fa8d7519fa36146c486d10a2214e46bf4d49816602dc35d86b902e6352483091bf1a122e1c0ba81771b8631d461f85e300a2104421780a4a37f1aec35c86bd06262bcc5778b8723531b448eb50619a42374c83083130486056400a822a9a931aec6ba8cfd1b0a36243688511036a2cca38ec71d015d053e4308621230e439402e86bb0d72053c0d081a323a647248ed80af0e321c6c41087f90f3e208c8dd8b870dfe0c4c30c8ded0da20d341a882c50dc6088c2c286288c330c4c35c86bd0c312cbe65f84eb19651bfe70684eb20b5053e31080bb0d761ae46a481af035a1bfc0a789f3170e46e48a58313227a439c597513d998a115465950e780ba47724f9d1872372450a0a7c6ff1a9206b44308621230e439405d805d0d761ae4057871510721cdc3b58b8723722afc0a78151002a034c11890e71989053e6a486ff157e1c5c419872d0e2620dc3a481af0a0a1aec0a7831313e6342255fc71710661cb438988370e9206bc31091871aea44f467e46ff9a9206b455f91bb0dfe2cbe5978d208dff18848c39143029605340b9800d10c2439405d805d02ea05dc85b8455216632cc63d8c45221a417c69c824300720744115876d10661bbc37f872d0036019c8ec837107c212d41eb5143a25e11546c44abf9a9206bc0d691bb029a05cc4308621230e439405980b700ba1aec35c80af0e261c5438b8837107220cc37d87490e6e1dac3d9872d219a2e1c55f8d212402343c20585e3081e08bc2178087048602a46154abf829605340b981ad035e00344308621230e439402e86bb02ea05dc8a191d9230212d416285250a6206ec8d48abf0bc60da46e14abf90c218848c390e500ba08c455f800723d2019a8d4c3691ba5450e62c8c23221a478a866c8610c42461c872805d015e1c5c419872d0e2620dc3a4800d1aea44bc6518d892286424e88691c09a932184310918721ca017435e91db235206c4057871710661cb46a490cd197d35266a48621230e21848d491db21ca1aec35c84eb170e343c8498cb29a932184310918721ca476c02e91c9235206c48dd9095015e1c5441c876b0d761ae40b9814d242a05340b988610c42461c872800d23b601748e491bb015e1c5441c876b0d761ae42758b871a1e05d40bb8c7b188a443482f82431a9146a631091db230e472443090e500ba06ac8e98313015e46a438a88390e6e1dac8df51db81761aec35c91b92366476a8d4c1730c42461c8e481ab23a60c4c43090e500ba1aec35c80af0e2a1c6441c88210ed61e7c8dd91a91c1a485668d8b8702ea05dc6f68c87189e178c82f8243045d46a68e983130d761ae4275905b0da20d3490a8b872351485635e81b50a8e2be282dc6bb0d72416a8ddd1bb0c41474e35d86b91b9e2e1c2758dc2a39344bc2758d8493e727cc8e991d8a19b43348c051bd80ba308c88691bd193535264308621230e4394115822f03a235242f191c8a37f46fc0a8521399fa05d463651bf802a08ac12191bea3c7328c6118c9b20be07448f151d980ba04328e3c0bb016602dc35d86b90852029462284eb189d46fe84d800ca32718848c3886122ef456c8a08cf2a29b178c209513d90c218848c38cd500ba44f28a1c621230e33f44308cd500ba1b0461b819702ee43e46c2913d835a328c8c091dd068606da87cc6bb0da213ac48950d9896a4176069810c92eb14e48c64935a402373c0d08d1a9077449c3e4400d8c4202ec006883b1b1e46e4378483b8c42461c0068d6f10c2335c18980bb0d761ae435e8b871b2a46e46d186198bc61b34581440b8626005c00c8159081608c2006c62101761afc35c800d107618da006c61910c218848c386bb0d721bc4006920119be374c6ba8dcf23264532006c9750c42461c30c88610d721af449a8b2f001a332467e831315ae2b442f190d8965f1154597400d83461864310918712ea24d443090e500ba02bc3898719106e20843ba879f001a1b448df8d8506260d2c162905521f2350a006c8610c42461c872805d015e1c64410879f12ea0d3c162834d0e2620dc37d819f0c3224d400691bd238d00364308621230e43948ad8229001924d64308621230e439402e8d211b12466c0d18e0d20ba02bc3898719106e20843ba879f069624d487cc24504e925d643086210c321bc41b38974a1b31aec35c86d118d2068c86c4c698d761ae48ec4b2f8d761ae48db8457034647624bad1870d761ae49008cdf1ba635d46e7914d0bc613ac444c6d9177118663109187017602dc36086bb0d7e1ae444486370de225d4597861906ca374c6ba86411ba231a401781d9085a099c6e185e3127931a6310861d8b3a087a30cc8890c4202ec35c86370de225d4597918710c2439402e820d10c218848c390e500ba41a435c86190c3a2d3a597c0bb0d7218dc1398b2f21f2374a597c2730d7a25b413980bb0d7218dc4308621230e43e48cd49758c4202ec35c88890c6e1bc48c388610d761af4634897516a62cbc5698b4d0452362466a8d750da2053c0a683491b0a06b48bb8ca292eb461c35c86bd06ca25d46ba4c698c42461c05d86b9111218dc378886100ba31a487286b90d7a09ec5a98ad3169a188c8cd8dd298d30d946e98c6908aa4532634c8610c42)))) (q (q (ReplayFast.packedGroup 6 0x1af45708ae30c3e2b7a90fc2cd243b178c53c521b989246546bf51bd9b12465462a50b18d7e1ae422891fd20b50d3635d90b1069943661f38472a12b020c35d86b9085a0de421486bf212a02f21a6c34d001a436422591bd118648648dc8df108a2379a90cccb323ee356a8dec34d237a4364225831308aa11342049219237237f290cc341001a19e433686b90d7a230c17c919ca4170d94568406b80d644a40dd50d9a37a0d3403b800d00ba1aec057871710661cb490586191186117c86c8cb2a41701dc02e80af0e2e20cc396834d001a1aec22f852f096a485c8dc91e9241610144618cb2a42f1aec006845f0a5e12d402e905d2429482e35d834d001a117c29585310a5e12d48de807700ba02bc38b88330e5a1c5441c876b0e2620dc3e283130a0a1ae48f481d70462101c2029215241618d431e8fe52223444465b520b80ba482a90ac8c31989101603b8404a41b017435c920ca42302d414050cd80ba43328fec6370c76165c32c51dd88c637f28ded0b32379475e1b288eea37b46f48eb845108aa379a8ebc34d00ee003402e86bb015e1c5c419872d23ae461c461845f21b2328a8ebc34d2376475c8ee834ca3d3003402e86bb1186117c64f90d9a1b214ba8f1c05d2346044465251dd8102003436086bb0d7e1ae435e823d0482076c137845f0a5602f4060854ca3b7001c03251d781020d3400691c18d76117c29580bd019215328ddc077001a1aec6a688c308be46ec65151bd869a458c6f890b51b1202048568d6d00ee003435d88c308be33148ddc52f01a60b3425a911ca18b1c4c41b86fb1a4a43128b1c4632372003423186eb10c141ce23188618d7e1ae431b863b0b2a1962375c6bb08c614bc25a852b00ee230c2a680c9017a02046bd8d4d1afe328c226840581a60b3488e434d8d761ae45c3834d1bda10148488dce880b21841a68e0d080a461c30c8d84880b21841a68e0d08aa01dc02e80af0e2a20e43b58d67080a36142f1831303ae08c2202c34d10c2383422a807700ba02bc2028da10c8602bc389883720e51016040871510721bac38988370e0e0d3403b805d0d721af48ca823d0482313c12181cd006a249404484050296006a880d181196d439e1bc9095818611226e9d0951ba5246e35c891a869b1ae435d8b870699249601a808c92372494490861512350d4617c813105e10d3627588611be246cc03b805d06a22c146bd80af0e3220843cf834ca1bf379c35e85491a1e14e457c434d801a1af487386bd06261b44908887d069a343c05e80c906ce3652582c05d0d721af404090ad0482356c01781cd03b634e4057803922010d462758861236601dc006805d0d7a02d486f8d7b015e1c64410879f06a20d648e9435189d637c46f386bf06261b441a882c523762c148b18650960b1af45828645050e36528ddc3130da20d442758d5b24220b341638d0f165e04c46d650df8172218427591b300ee017435c86bd0482076c86f8d3890c31aec35c8b8710c1450e893876ca0e71dd48a1486190c237b46fb844d08c246ec6c286b90c7616144308ded089a01dc02e91b920e6359a8ddc6b90c6e18f44308077001a017435e8081047a090c05e827f20ce3682310c05d0d721af412081db0c42350a4b9c973015d464e3e28474a2870d9c13e48758a7221d2873c3591b85436e622826b10db091c43648618d761ae44308b8709d601dc02e86b91bce113c057871710661d84230863b0b0a46e486d8d5a957f0014033486189d601dc4308abf225d218635c86bd1af602048568241039a2182848c00d212135262c284610c752afe35e80810d72090401786bb08ba10b2430c05d0d72379c6ad8461089e4832310c0af007225ca0a7d1871afd003631080bb0d761ae40068b872372464a006c8610c42461c87280bb00ba053c006819f0342068c8ed80af0e2a1c6441c88210e6e1dac3d987f523721ae435d8b871a922afc84980d302b20c4c85bcdcf20c3443c6e14abf998a2afc6e94d498d7635d46c28d890da214443728b32957f034c1898158801b053c4308621230e439402e86bb0d721af400681af035a46ec6a48b87157e418439b88390e2a02bc89e914b06262bcc57790e70c463482830c15302aa034c1898cac957f1884430918721ca01748a18abf015d35268dd800d035e053c35d86b90d7a05cc6a49061170e452c1898af315de188c85b506182e635248dd8621001a06bc0d6814f10c2461c87280b300ba1aec35c80af0e261c5441b88390df61cdc3b587b320c22e1c84980d302b20c4c6e191e9229a43360048066a12732b4659840b229935268dd8621001a06bc0d6918722864332006d1bb0c42476c0a78861230e439402e86bb0d7202bc38a88390e6e1ecc6a481ab212a00340a9801701a6328c5c391c0801b2184310918721ca0174057871510721ecc0a7800d0d761ae48498b87237a005c06991c1a29a32ca8dec6b90d762e1c006909310c218848c390e500ba02bc38b88330e5a1c5441c87b30e2620dc37d814f237a325c687914d021a12d48e051bd8d721aec5c3817310c218848c390e500ba02bc38b88330e5a1c5441c87b30e2620dc37d814f001a05dc8de91d9096a47048a68c45221a438469c51c1817601741b8800923fa0f5a849c17310c218848c390e519fa328c0bb9093186d352638c88210fea) (ReplayFast.packedGroup 6 0x2eda55fc34d00ee017455f4b478d761ae435e91891b462bbc57989f38c2e2bc24b7c6bb0d722eec5db861f1769227e189896e8a2b003428a9187113e112c5a389f3237241846e98455212941868d9834d001a1aec35e90611bc5425684a8de6968f112c228844d2372416a44fc89f0a2a01dc006805d0d7a2d1c1ae82c505d202bc38b88330e5a01748804b47913e14548c3834d00ee01748d491b9015e1c5c419872d1b8e42dc6bf86bb0d7a2d1a8d4c45f08c235fc8798dc71bc6444635d86bd06261b4457950f388c237f25a3c31315e61b446fe4aed8a72227244fd09115da14541a68077001a017435d86b9015e1c5c419872d168e46e485b8dd31b9e2e1c8e0889f1b8542de8c3834d001a1aec35e8de30a5e4174830c31310e6470282ec4b500ba130c82e8ca29bc71aec35c86bd1b0a38345c38313240a37b25a3c07700ba14540579187069a1aec35c8de3168e35d46e98b8720c1378e57691b90a292d1e5768515230e0d340a4800d0d761af45a380c9017a21cc45186d123352d1e38c88210fea141428a9187069a1aec35e8b470da22bcc28883130a7233f2449c43311252bb600686bd06b22bb2617d17503752b9e35d86bd15e62bac2858ae695db14548c38461069a1aec35c8aed1aea374c5c3845f216d2bb628a918708c201dc02e80af0e3220843fa834d0d761afc35c86bd1bc614dc617831315de2bcc30b861f15e22bb4862c59d0ca130be22f8d848a2b003435e83590a292c1687980ae960714e40dd45158a2a2c0c6e3489f8d761ae40409203113d2c0e28a834d001a1aec33c866d0d722c0c58290c5170e230c17c913d1bfa447c1668ab50c462ac2582c6bb0d722e1c6178df6960701dc02e8b03015e1c5c419872d23d22c0c28a845f001a1aec29784b50a0a10148884b0380ee145458191e7069a1aec35c86bd170e37f4582831315de46a45794b058d721aec5c380771bee486c582912ea4370d3400686bb0da2228c05e81490d82030c064921b1a26065c906c17721f1479e00686b90c6e48b46af8d7f03ae4832581c515069a01dc02e86bb0d7a11840578713106e1bec6fb8dfd0da22bcc1898d7f2196349469e462186261b3c57945158a2a18848f3844b08a21134581905aa3cf188428a8077001a017435d845f0a5e12d491051b590721eca310c515069a00343108451089a431482d46218a2a0d3403b800d00ba1aec35c86210a5e14ac25a90c5015e1c5438b883910661cdc3b587b30e5a485c8f48b8711861014849854d237603248a6c0810179443e0418428a18b1aec35c86bd170e47043758e01862621ca310c45f0a2b0d3403b805d0d761ae43108ad90a2a35545c38dc3218a374c05787130e2a20dc41c86fb0f6638048f390cca18b1ae431b863b0c9a16146e88c5187e648ba56cc6bb0d72113c8da45158c422b6435c86bb170e01dc02e80af0e2a20e43d9834d0d7a31441f88515218a0c4c579910f1c0d431638c88210fea1c5441c87b3069a01dc91390c48a2b0f8403b805d015e1c6441087f50e2a20e439b834d06e2005c1eb8159096a0c4c28a90c498a31c5441c87370e2620dc37d834d00ee01749118c5106262afe55f8158a21f45349144c518d721aec5c3871910421fd438a88390f660d3403b800d218a489436885110a66360c582922d081a11b45dd4ad9869a01dc006805d0d761ae435e86370c762e1c31e864d0b0a48b48878c511ace35a46a683f3062602bc5798ad90e260f3c41b8ae70f8a142c23c4c51869a01dc006805d0d761af4057871510721ecc91783f31bde361c20684330626314443980c3017948be02e80af0e2620dc37d8069000e4822887c07700ba00248878d6907e625ca916c6b90d7a020411e922b84fe02f2887c01900ee01749044621869a01dc02e86bb0d7202e422586211b9e2e1c2308dc31ba602bc3898715106e20e438387b31c020024915910f1ae948ae35c86bd232a08f461f824308660232700d14d081a35d42199195187d1886225834d00ee017435d86b90d7a118405787150e3220e441087b30fea2e1c3108de31c02489c189914d15e648a63688deca44f1aec35f92250da21444234840d16fa44bc8ca8444a44b37b46c2840d232a10cc6274e0180ba0d34230844b00ee02bc6f1871510721cdc38c88210fea489431083f107c21c5c419876106e2005c00c81591c0212d41ed858504320b141a191ce9c03112c28ac5151c01378e38a88390ed61cdc03b905b218a102c6f152258896359c29b8d6c8c431ae435d8b870e3220843fa871510721ecc225834d2446378c31085378da214dc2884621889602e41a680770c41378e38a88390f661cdc22580b501720d3403b905b218a1034189842f086210cc0aa8de318aa05cc02a80a48c4318846f6914d1b0914563688514a4471c4c41b86fb219947be6a6919518652d1e2a4834d0d761af47068d21218a14e45a3434da1220d348f78dc6a443230c65680d323fb02bc87a810ca3df0d3435d86b9212247bc5c3844d1b8547be1a6807700ba372c1f891ee96071aec006852b0a5e1afc35c8b87238218dc31d854d00fa19341e79099187e11146e88dc308660fcc4474afd8d7e1ae48fe4afb8d761ae4571c083085927964ef89e50c3e27b2570cae11606186c5804ae18d7a2bec57e4adf8d7e021421984450d72)) (q (ReplayFast.packedGroup 6 0x4252216c2cd022510a68ad86bb0d7227cc2148dd3085a178c8e2442d90c210a64f9800d0d761afc35c846b15e6461c44f871b010610a421690e701792bce35d86b9170e27cc235800d113e2bca68fc05d198a36246b682cd20ee31425dcc6bb0d7a01fc0068171019a215c8ad805d00f611542f18d4d19460b348764af380d2456c006805d19e63344673871b00f6115404090cb245a47046668cef039e1b44904861513d9227e36086bb0d7a2bca38dc06922ed11ae8ad86bb0d721c6c44f918721e611ac6bf489f80d21c6c05c89f3001a1aec35c86bd113e33aa38dc0b913e6003435d86b90d7a117c68f8bb902e200ac06b821f170e16148c3844b22b601742ce83cd1a7a01e405787130e3620dc3fc86fb1046361c2f18c691bde1b4431f86289b0f01746478e0f006e0fcc0334d3d8d7e19446c48d851b0e1b4431f83f316ed347e4f980b9001a1aec35c86bd1772227e42b8171005603341208b870896456c02e889f00f202bc38b88330e5a31442f18d5b15e232ca628c05d198a2bc46b6489f889602e402e889f1a9a328c03d82cd015e43d486a4bb9889602e4034915b00ba1aec35c86bd19e62e1c8a08ce72196465411e807b199a309c12180af007210cc87f808c968f178c6514af1859a042a4f9c069001a1b0435d86bd15e201a400686c10d761af42308b4708c227cc034800d176a46e45dc91c115b12ee635c84610c6e18ec2c289f300d2003402e86790cda48b40a782f910ae44146684bb58d761afc03f807d0106309c222889319cd2bc65788cde93e701a400686c10d761af423089f3168f33ac579c07f213e05c406b8abe93e711848dc86b908c218ec2c289f3044e01a402e86bb170e2bcc03f8cd119ce11348824af38d721aec2308b870c6e193431d858513e601e4006805d238202f456c80c9015e1c4c41b87c515e6356c6288dee95e7193431e861322b6101c7f2847507e6382c29c8d1e93e701a400686c10d761af44f9918719aa2bc603f909f02e2035c2308abf817a030c064819a90c301a400686bb0d721af466f8d7500fe21824f9c00d0d72118431d86370b0a1654916912f1afe35346c389c780f61134628489f80d2003435d86b90d7a339c6bd8861a08205c2235c5e308d5145623080bc88df0d94565414fa362473a034d0b7029e01a435d86b91bfa1154235cb871bcd0d362258860829f42440348dc7029e11ac0348515069a0c4c35e86bb15e61ae457786bf0caa27cc6fe414f80d2053c237446b80d201dc02e846b08de02bc38a88390ed61cdc0a78dc700d214541a680770d761af4189887302b2055400a80d102e608ac1218247048a31fc6248d3d15fa015c05a80a28de301740324537847e1446121906688df11bc034834d0d761af444f8dc688df11ac03486b90d7a357c6bf8dc70102090411e81cd04862afa235c0690a2a3662034c515069a003435d86790cda1ae435e8069089611442268ad920b642c48488b871186370c6ad916305f232cc205c313059a29c2034c515069a1aec35f90b70caa01a437890cf081619144e3440b8a2a42dc03486f1219e01dc02e8d4f015e003402e86b90d7a1c5c4198761081635bc040824106ba0734868440b8d721aec5c38d95069a178c4e240698a2a1afc85b8655069a01dc006805d0d761af4237853700d2461c5da80af0e2e20cc396840b0c8a14445788de306264174297440ba16e01a48c3807700ba0d3428a86bf0caa11bc5da80af0e2a20e43d9876b0e6e1c4c41b86fb02921aec35e840a80d342dc23785150d7e19541a6807700ba1ae435e80691ba635545da864520c202042c29067241202ae121914480d342dc03b805d015e1c4c41b877508de145435f8655069a1aec35e80690c8a2eec578834504f901a62358081216e01dc02e80af0e2620dc37d846f20b635b4055806907e2381a055c07700ba02bc38a88390f661cdc1a68033001200140038035081a054c55f8c55085e05cc12180aa88d742dc03b805d015e1c5c419872d0e2a20e43d9876b0e6e1ae435d834d08de2e1c29b800d08d614bc8f492172376130c25a8405212514de23785150d7e42dc32a834d168e461c29b8bb58d761ae46e98d750c8a2e1c5da453780ee0174057871910421fd438a88390f661dac39b8713106e1bec8c385150d7e42dc32a834d02921aec35e845f1bc614dc2054b478d721aec1a690b70a2a1afc32a846f170e02e403b805d0d7a2d1c6e98dc30c8a2edc83385e3048608f46ba4b47869a42dc28a86bf0caa117c05c86b90d7a11ac120823d039a090c55f8d6d0a22359a55fc07700ba02bc38b88330ec20d348348213058a46c2235c07700ba02bc38a88390f661dac39b8713106e1bec28a86bf216e19541a681490d761af46f185110817416c6c4919b08162afc578846b0819144635d86450da22eea237c5150d7e42dc32a834d00ee017435d86b91b1e368c5a38b87010242b46ca80af1a9e1c5c419872d23ce14446d086d1177211ba288c00d0d7614bc26184b523c511be03b805d015e1c6c3fc88230e3220843fa871510721ecc38988370df60d3436885110c5211bc23690cd0819479e28a8081215a353c1a6807700ba1aec35c86bd08be09046d081cd0da248245dccbb90c2a2eea880c5891056203285bc515212b118443050618c8a25ba5dacdc30bc6) (q (ReplayFast.packedGroup 6 0x339c5f38cd119e6309c06380bd23822abc5518ceb19de111467884330da2161c5c7489390ce1af408986b901020904010800d0d7e224c6008dd3018e02f48e08aaf1546474c6e386511ba218fc4b7489380ee219c35e81130d7202041208021047a090c8ca90cb044e19e433686bf238223540638893017a0be45518aaf0ca223746f78d5b1be2379c634863f0b0e1b445e848dd8d7e1944222876311ba223c43c82cd12de357c31f8d68911f223c88b861f0c2a2b0246ecd6d059a2372557c0c70042434a551c0c7079a01ca46ec6bb1bfa46f437f8433153d235600686211811224e08980810d7a1ae4120802b004219e433680c7026602f41788127079601ca310c00d183611545f980610c41223e35d86b9155e2aec2038aa290d31af447088d5068a235a433c11308c21ae491686368ec71afc22286bb0d7a2cbc65b8c2308662b745be8349153d18860068c0d17de2f6c01f84330a6f46440464113801a1aec33c866d0a6e0be4310917710d2219c6008dc31aaa374c65680c70bc6044c1658da702761d8c5778875a3a62eb23b1c45f10e9044e06981d700c2003460086bb0d721af453c8ab1029a474c46e845f0a5e43f425a81130e5e20843b182190b0e01cc1fe8dd090cf19e433682f90d761ae435e831310ce356c6598df100c2075c06982cd14fe29e4368861f1bda086422f852f0eca12d4438c7f90e62044a433c6790cda0be44338871059a1864662487d829e21e62758b2f059a359a433c3130d761ae435e8a7114f21024275889f0bc635b44338e0c90e7178c8ce48718c3235b2437c00d0d721af45f98be3243e306a434c62122ee19e4336853705f21aec6ba8d7b1a9a328c6c482cd08aa1bac433c45f0a5e12d4202485f88820fec03946eb8d7636148e486d11569188633c866d0a6e0be400686bf0dd6456c66f8ce717ce33446498ceb018e0b3423080bd00fa18845da46eb8cf219b429b82f90d761afc35c86eb08c218ec2ca8867238214bc03e83cf088a217c6e18dc71ba230fc6e5843307de223a42fc6bd0626217c43e834710dd219e33c866d05f21aec35f840b018e02f403e844510ce370c8e98dc7112630fa433c6bb0d721af4189885f10e621e44388b2f080e0b346ad4865993e0b1c654440b8cf219b417c800d0d761af45f98be3180214a420546eb8cf219b417c800d0d761afc35c8bf71aea35ec6a68ca3018e0b3423080bd00fa21a44338621888a101c43245378a6e18848bb86eb025e14dc310917711862bcc6e191d31773374c2f18bad9b9e342435d86b90a92371c29c8bac95e7230c8bb831315e6186444e8c6895e7230c37f87258e4a3832577c54d0a551c962a487251bf92b862f18ae095db35b41638dbc90eb21d46e18ded1be20c4c44ec6d121bd21d62a488751b9e225630c8e0c90eb1aec35c84eb23521c946848dd30a72178c5d647258d761af4189911115d614e469046eb801a1aec35c86bd1802302460d83130bc62bbc46185288c4314dc00686eb0192188405e88c3025e2f9c00686bb0d7a14a47008c008c431bac0068621025e2f9a310c4630dd600343928621025e3052392c00d025e3022310c6eb0a6e04bc275800d0d761af43108c008dd7003435f86eb22b6339c5f38ceb1992031c23080bd118601f45da854919de1114203853911291bae29b90e50d72118431d88c30b0a1bac6b38ded1bee01840eb844d24111bae4618549001a1af4375852923a613ac06383131bce343c43a80bc8dd7230c2a4800d0d761bac1898c011b8e34240638539113a02f2375c00d0d761af44398aeb017a031c6088533181914de0068bf7025e35ec29b8d8908aa35340308cd521ca02bc4618d8908aa361427591be8a6f00345fb812f1afe00345fb80c719aa35ec6ba86bb19fa118437580bd0a9236142758aec88d7356c1638dac885320843924069889a33aa006d0910d761ae421491c500d210a48ae8cdf0d761af403f800d02e20334015915b00f611ac6aa91871aea178c6e985370e352bc62318afc8e37017457980ae8a6f112c8dc446b885201a48ae8cdf0d761af403f800d02e2035c63a91250df620dc394871300f6033402e80af021a112c22984b50a5e373a214c6bb0d722e1c2358537230e1c6c35d86bd00fe00340b880cd005610a442b805d15e232cc6bd807915e602bc22590b11bcd2bce02e871710661cb48644af188d614dc8c3871b0d761af403f800d02e2035c066802b10ae017403d8af1168e02ba578d15b230e017438b88330e5a2bc42f190d5058a0872578c713106e1bec02e90c28a6f10a4235853710ae486423584290a6e215c33c866d05f22bcc5788b4788aa42d2578d14900f61aec35e807f001a05c4066885700ba02bc3898717106e20cc37d872d18a22bc45a391d100c92d1e03d805d015e1c5c41987610e2620dc3ba87070486456c13c90690c2a46c49048217080e001c0e782cd011a326c12a8c2295e301746528af11a9d2bce35d86bd00fe00340b880cd10ae2ee468f453780d233cc38d8cd719ce334403d8455010201a48ad805d0d721af405787130e2e20dc41986fb0ec22bcc64982cd160a084c30a81cd0a6d2bce0348af301aa449462e4af3810201a402e8d2500ca3334019803b03b600c41bb8ce293e70d940db489f968e3312430cd951ade178c6d1446b8852) (ReplayFast.packedGroup 6 0x4ec6a9835f10d641a24facd4f1a9a357c36086bf0d7a09ac2228c330866091c4fa4905920a359a46cc85f1a9a0c4c0898d4f0d761af467c8365159613ac2dc8d6690bf044c310885f20e623624b7c0c5038a2bfa46cc061111e236418981d7120a37dc22680c500ee02bc38a88390e6e1dac115824315fe41ac0b98c87123703440a848d9920a3612447c6c10d761afc35e826b088a223c189891b11b236646fb824709d627da48dcc4f120b13ac09d88dd8cf219b4178814e91b31aec35e843313ea2b7412384eb1b41223e35d86790cda1af461b8d851afe13ac2198add16fa0d2409d82f1153d217e08986210d76217c2dc8155817e018403b887d0626075c46c871510721cdc3b5822b04862bfc447817302aa05440698b2e91b322548d38df6912b1134057488f817e428243ec5490d7635bc67e8d851afe0d9443cc4eb0a722caa42fc6c102261aec35f8445032e16e442f487585f2236242fc6c10d7e09ac35d86bd0a92217c1898b8f09d6239c56e8aeb159627dc04381b51855217e2a48d6f186e33f46c28d7f08660d9429c8b148c4301dc0068bf3181a2fdc5fd8061089a0c4c0eb80af0e2a20e439b876b0456090c123824517b62fbc03e80530c4241ac0608bdf014603440b981508c430c4c35d8abb0b73118c57741138d721af408980b70b72339c668807b00c218848bb8cf32196465411e8455199a309c121803f0a6e1bae2198cea8c4333440308ce700f602ec05b86b90d7a18ec6758585089a188412081cd241118866738ceb089a02ec35c863b0b0a334403091048b73044c05b800d0d721af403b85b9180235540308fdf0dd6374c8a586211aea09045578dd10b0e4822310c1130b7235546e186eb1ba6178c42f86790cda0be431092010346452c7ef8061001a300403b80bb016602dc33a86bf015e1c5441c876b045a090c4348049014e434c22085ad06ee0fec1ec48699b8e370c36086bf0d7230fc2228197086605dc4824621995a003460086bb0d7206c48e98ab10596188242fc19f035a21d2375c5b9022602ec35c863b0b0a371c6aa86eb1b851d8e02480b3016e1afc42f46eb889a3f7c03080772411188609d8da68b7319e433685b91ab621e43b185b91be2003460481130d82067c0d6811b1a1e37b43688621062635ec8ca8c45032e04cc0bb846b10d118860068c090d7a29fc099846a8b731af408986b9016e16e4120823d04861b0437581a3232a065c86582270cf219b444a82f90ec601dc33286750d7e18842228aaf0ca216b42be86b110de223c43e896f059a357c56f91ee90fb1b040cb8349123605340a7486f8d7e19446fe8c551c1e10cc5c245b982261bac33c866d112a0be43b1886f034602cc33a866d0d7e1ae435e88d90092434c32885ad080a0c4c57086750cda16b435f86510d7a35b46628e0f059a29dc5378a7b088216e41fd8a6c8dd719e4336889505f21d8c08980b70d721af437582272196465411e8241048601dc33a866d0c422abc2d688dc8dd71bac189887d14e11bae6c48d4d19460b343754a718d761ae435e8a7914e21bfe2f186fe955b00343608c1b0a5230545f5911117ee46540cb88e9a41a2f6a44ac113035a067c3b180b3016e1afc35c86bd11d2046c44a8241155e19441434895955a2254392c4eb22221c92474c549001a1aec60d8529182a30345f588678da214e45d9476380ee044c05d86790cda1ae489086370c7a1d8c6ad8def00c2219c43cc2f919660b34438d1f512b91d9616680d300c21aec35e831303ae29c453f82190a1a21c43b248679bce067c0d68d0f1bda2b640578713106e1f148b483ef1bd51d8e08980bb0d7218ec05980b7001a1b0435d86790cda1afc35e886705f223a48ca8241088a00840a787630346065c43c8ae715e62fca573c2cd192e308c4b78177068622ca43cc14f14de0534434476389d602ec35c863b0b0a01dc3b1887923fe359c02f8b0491d319e4336886705f2044c03b80b3016e003435f88e903462364202831315ce327c5f98d5f00be034c024844d015e1c5441c873702a205cc42fc85f01492b9e0d180bb0d7218ec059800d0d762b9c1668be300922bce03983cf22d92b9e0eb806101761ae431d85850d761af453c8a7104321024838440583461aec6bf8d4d194611348f5840491b31b0435f86bd088a065c46c831314de25bc1668d5f19f22bcc619496f8d7a325c65b8af3184523666bf8cfd1a9a30dc651843302ee0b3446c48e98cf219b443382f9022602ec00686bf0cee053c29491c910f20c4c537844107f60ddc26483d690cf044c35c9121016602dc36086650cf219d433686bf0d7a067c0d6896f21964654120857d032e0084433813300e60bc409583fb029e44e427588e91c16350c2b58ddc90cf01dc0068bf317b630546068beb17de0184229843310cd25be08981ad033e152403b896f155a0c4c5738d6703ae01840d680bb0d7218ec2c291ff24112ab62a486bb0d7a35fc67e91c91b0a14e45568bb306922baa573c4eb023a2b9a5c7c6bd189e346c6fb8af382ee10cc4724abb8a92003435d86bd0a5230546068beb154714e45754a6f8d761ae435e8a7914e2101c537496f8236044a46ac1390329224e189921c90df00345fb831310dd219e01f91068227003435f86b90d7a044c040919504820084433889319be))))) (q (q (q (ReplayFast.packedGroup 6 0x55213dc04d00e502462318d8f1a123554030800d180201dc35f86b91b8e225438988370e0e09ec059863b0c6e19645588a71187e00cc0268177086602443b2912a84f71aec57741559a12363c6e784eb0d76371c2a4853906de2caa055c077001a0d340aa80ab1812356c6f88de700c21144057871710661cb4097813b196611ac8c040ab869a044c35f81550caa19e433680ab04f60d8c17883670c8619142dc8d5e8c871af45698b5306922a3a2dcd1550c8a185c6d882c715250d8e0aa800d223601dc089834d02aa1afc32a80ab08aa09ec321813b001a19e433686bd181a191409882f917c60b3453d8345158109ee33c866d1a9e16e41788d8d058e0d8c43a422b94de0d14552420d8d721af41898872815701dc35c86bd1b4635b46fe8061089a02bc38a8717107220cc39b876b0ec208ac040827b15da36f41af820d0156084a115c00d1836031403b8d892336075c1158243048e315457f906b02e6246c6474643827600345f98c0d00c2188e05786450e2620dc3ba827c8c43003435c86bd17ee303418985e322ad16e6006813b17f509ee006813b183505561a6811300ee19e433686b90d7a055405b86211ab636546f88d0f00c20d942dc8ded035a0be46599155059a29ac54983130c46185c6bd8a0d04f518860aa80b702260d3433c866d0d721af431081ad05f21e7c11e864319f2348464b82cd23ea21d2321c2430cf219b417c814f00ee217c1b29155081221b44358c9f00be190c13d486d9ada21ae030906890bf19e433682f91a9e368c8d1836910e91e7e33c866d05f21ae435e86ff0f3e33e467e8d21192e0b34449479f829e01dc1b291550812227c02f80af0e3220843cf885f0bc621e46a6485f9ada362416691ec8dff1ae435e886123124672310c113001a18844368bfa885b1aec35c86bd15961bfc568415582260d3403b86bb02aa356c6ca8df11a1e01841b2842d0b7237b442f852b10d61d3c4108719226202ba42fc44b10bd16e66878df100ee1aec35e91b30da202bc5998ad70e26053441b8749036d10b66ca8d0f06ca37c435f86b90d7a35ec1898ad115ae185c32a8ad282ab044c1a6807702aa16e4310842d19f2348403091b701021ae435e823d1a26090c322906690f30b3443ac6cd152510b603b86bb06ca10b46b6911f08be14ac435874f10421c64057805f1186327a216c36500ee10b422a885f80c2020435c86bd047a090c834442d80c20d9403b86bb10be14ac29784b510d61d34419872d242a034c216486b8a6206ea42fc06101021ae435e91dd047a090c831462182260d34310885f017e012433a866d10d6434c2d6485f801a1aec60d8beb0a5230541b286d116651886360819710be1884360819710be348468d84eb21f2237409c91388c430d9443a8621189e05dc36688fc90eb1aec7068c5509d605dc478486b8d7e19542a4886b1a42346c68984eb20c121ae35f865506ca21ac3108b490c8a37da435c6bb1bfa21e4706485f801a306c5f588e9182916e600686bb17f618842dc8da08ecb020436086bf0d721af485d823c8c4319e4336886a82ab055435d85b988be2bba205c6d711f9101600686b90d7a306c5fb8beb0bc60c4c905415582260d34310885f08de05543928d66869b044c36086bf0d721af42028081047a09040ed826f069a030428a86bf0d82044c35c840501021af411e824103b609bc1a680c1039a19e433680bb033e18ec31b82f90b0a29e40d1819f001a2fcc2948c1517c601848d8821501a60b348fc434d880a1af435c8081047a090c08980770816356c6ca8d0f00c20d941a690688817044c35f86b9080a020435e8241039a00842dc80b3017618ec31b876514ee00345f98beb00c2102a3b2c021001a1afc53b8bfa8b731afc36086b901021af411e824103b609bc1218077001a0d342dc8463017a02fc3b28bfa8b7301dc2dc8765017e14523b2c00d17e62fac03091d48b731aec35e8d011b4213ac2a48d990a722cac57583451765101608986790cda1ae42dc80bb0c7616142028d5b1af621d40cf81a305f232cc3b28dec90eb35ec0eb80611b2a343c205c365200d101635c85b9017618dc31d80b3022619e433686bf080a067c0d182f910ea223c53c840a911f068c0cf85851a9a3614651806109d6034c16691b123f2085a43ac113120a223c20544058d7216e405d86370c7602cc08986790cda1afc54f81ad05f221d4202831314f2003435e8bf317f62fac5f18365059a29aa558c04914e110160d6840490eb19e433685b9016602ec35c863b0c6e2a7c0d68874953f044c35f846f10be29e60248a778cb229c62e780728c43044c43e45b98226003433c866d0d7a18846048d951af60c4c2dc813b05e236b423589f786be29aa2dccd7b0626365435d8d0f06ca16e44fac6bb0d7a2b2c56b8ded0a12151c566496f9af6365436086bf0d7a436a482cd8509d6237446cc00d223121b633c866d1b4221ae27588dd029e04cc17c485f8d821afc35e826b032e217c189886b11b213ac68d886d189d236635d86bd159627dc1b28247185521ae35d86bd1a0230e46d0817709d6239a42fc6bb1ade30dc67e8d8502ee0d9427588f088df003435d86bd17ee2fec5f58529062611ba310c11300ee1aec35e862110be357c6a68d4f089a0c4c46c890508c614ac4fa896f0486) (ReplayFast.packedGroup 6 0x1b0435d86bf0d721af40aa919504821114015816f033604e40a7820d08d7101c288823d04550836235887082ab01a442b86790cda0be408980c70d821afc0aa820d050218861368619a27e05022dcc407045508f616482cd1aa508ae1158a82841b044c06386c10cca19e4336813905820a1c809830e82ab01a442b86790cda0be408980c702aa01e48ad86bf009a3f741f0820d050e0a048b7863d0486111411e8d0f1b5a11ac1b0895c847b053c2378409080e1444057823d0e26001441b85370f8a11d46244511993e325c6548361058e2a0a106c113009a3f741f080c722b6215c03f86c10cca1aec33686bf0d7a19dc09c84af050e0a040a7916f0c7a406c121844503360c3c0b781fd005a03341e1820d1ab632cc6f38c7b1bd631146eb82cd094210dc54e420d88de1024203820c88df017c0308c9e841b083411ec0af0e261c5c41b88330f8a1cb423a810b059a357a106cc2318b200f429b415590ae35ec6a68ca31afe01ec03082cd089a02bc38b88330e5a1d8408580610d72033400a904b043202ec8c54113a2b6215c03f800d0d761ae435e8bf318122f8c030807b059a024460d84550bc62fdc8a490cb232a09041218bef17b600ac01f85372096101c0d48ab50da23052048c07b00c2003435c86bd181a1134057871710661d840488219039a075c1208bf681231ae46a4406980d2461c04880ab22ed02460898069012208346c791871aea370c0068c010d8219e433686bf0d72055409782f3047a374c2f1846f1a66099c122893c88df374c6d38d8f001a300406286650cda1ae402681d900e6088487b8dc70d6619145a68fcd17a908f66c791871aea1b0435f821d044607642cb8d3304ce44dc12289331b9d05560898155012108360068c01018a461c36086650cf219b435f823d203a34cc1368049025e04ec09a8dcb0d66369c15d82f318ea088c154828714e237443568956822714441898113012201a48c386790cda1af42dc813b025e0bcc23786ff0c42083430c8cb28c431af46de8cc506be0b24535446f8cf219b435e82f3029e088c2cb9137165e11bc6ca86199b5a470c4fb446f8d7a11bc4ad45b9822601a48c380ab001a2fec60486bf18361954310451181220034034918717ee044c6b786790cda23646b9835f025e328c17991cd12b9044e0488069230e439433c866d022614442dc901d048604bc09d82f3043a07348bf876d10661cb430c820d1966470c31ac05f230118666de8cc500be0b248c045b9801a302430c8c1a8a2302440349187001a1b0433286bb0cf219b435e8bf7047a34a40978ca3027604d402f80d3239a46046b982bb05e631b43948043055220dc50f8a230e3e0534077423d827608f2237c4eb165e0b246db442d833e02f211ec6790cda415409782f2812308f46e18069230e35d4048842d1ba6178c6848d8f001a300436086bb0d7e1ae435e86551b8e19145a68b01176e0dac0a68da711aa2472216cd090d76371c57e84630a92373c275920e880b2ecc36c8b2a847b02440349187001a1afc35c86bd047a30246ca8d0f1af625bc1b28313009202fc56b8ad113ea2bc46f886170c3e2b4c5678a710ca50d360ec8206847b01a404886c1047a461c089842d06260d3420286650d7619e433a866d0d7e1ae435e846f00e6117c1fe83fb0a9a1ac4220857b0a4a14ac80183cf016e087c11181d905e6099c09c80a7032a44e443785e311d511be35d80b3016a2bba216c6bf0caa35bc6c48cfd1afe0d9432286cd16a5101643e87250626368468d836508590d3635d86bf0d721af4025804921fa013c89c844711ce23ac20388e4847b461c0068bfb08de2bc420240918122370c03491871aea044c6e985e3001a30040638d090d7e1ae41b38dc710d21944024807307fe372c2a684411b7e14fc2188b7e812302441a6823d001a30240638069022637c48c38d7b21ca1afc1b38de70ca2114405785110b7108f602f823d196516e6063871510721dac8d7917e8a23461c6bd800d181207340e8821f1a720134538434d80d2044c1a686bf06ce1944557861c86cf031c143434da30e003460d861917ed024603491870122370c6ba8dcf09d602ac5dc409180d2461c0488ded1af60c4c055889d1be10246034918721ca044c55680c7050e461c35f80910ca201340ec8a71043d02461a6844d01210d366fb87251afd02462a486b90d7a02441a68e0d1b0a0c4c2f181d110ee0d8e3768230869b152435d84eb0e4a36244338cfc822701a4055c4612371024635d86bd1a52350c67b831309d62a8a034c1130122339c0348cd719d63344030807b112a00345f3871710661d8409d8cd119be19e433682f119b60d7c163886322a501a60488ce70226337c66b8cc906ca02ac0348cf319ae337c33c866d0d7e195467586450c860be411ec1ad118501a666f8cd100d201ec1a6823d19d50d3603080af0e2620dc3ba91ca847b118c35c863d0c9218d42ca8cf08157044c0488cdf19a2335c6648ce700f601846778d2d015e1c4c41b874906ca33bc6648b0319d502460068077015630046e18d5500c202446e3889502aa1c5c6d388330e5a04bc65680d30596042a0aac00d02763002048c0ab0226370c03b80912296363c6aa80611ba61afc35c86bd0caa371c32281550102144411e41558d7243a46ba40918122)) (q (ReplayFast.packedGroup 6 0x2442048c00d17e62fdc2f18091183501a600c86bd06b206bc05d906f08de1aec35c8c9f1926481c65f8b2f08a602bc034810b91122cb2057c01920de1af41ac81af19262cbc84c8c970d821aec8ca8197184605dc47886d9122501a603d86b9113e18ec2c290710431006633c866d00d2215c00c80af05e6042c6e18d951b5a32cc8e1835f12b9042e8ad81550216461c1068d74821705546aa80af02aa369c034814922ba0b2c35d810b033a431c33c866d10ae0bcc8ad866512c6101c4b0415580d2215c057810b033a19e433682f302aa1aec35e807f02e208f6015821c82ab01a433c866d10ae02bc179915b0216067486386bf047a1114235410b80d20064057810b0cf219b442b82f3029201fc35d86bd22ba34246d38d8f00be0dac0a78d55230e14446ba904b02de06a40b98717214d053e165895c821701a400c80af0c3219e4336885705e6456c0a7840902aa11ac288904b0352190c164810b1a09144642b85108c3301a405788570c32199635f84448a23035c0a040af803201a400680af0276302403d819d213e06140b990c710ae00345fd8be317b62f7c02f803d0a22022438488390e2a22546064511801a090c123914917ed02be0348149001a1444057915d1802370c02f813900f631d40678dcb0cca06a46e787170e6d1996034814922ba34246e1805f0cca427a057c01900d2215c006866d0cee02bc6048d951a1e32cc09c83651bd61b3c0d48ded0a8e132425c853516491b3e6f58857196631ec067805f1a1e427c0b981b70e9a20cc396810d096a12e48b98dec815f0064288918700d202bc09c864300be1bb40d487170216318468b8d1b019e12e4392410b8cda215c33b84c90a8e1b3c1b2810a8e2f114c8d6410b80be01ec03f86bb0d7a042c0b7817321491b3e35e8d9d1b4212e429a8b2515d20d145d4410b80be00ac066821d058a1b3c08546ed80d200643609187015e190c02f807f0d761af484f81710336033405f87130dda1c5c392c6cf02191c5e68b84b5097245cc68d4713889602f2376c069213e05cc321805f00f61bb41b290a48ddb00648c380ab10c2456a367c72f10421c64376464380f600640348857192e32941b286cf0c8602ac89e46cfa30e1ae444280ab113d02be03d8857001a2fec5f18beb00be0d943678bdf019e1c940d48c1508a602bc3898717106e20cc3a4872d0376042c08682c50a0e053a392c00d10ae2f8c02f807b0d76427c0b981b70e9a1d3c41988210e5a1c6408680af096a112c229852f18291b3e0068bf717f61b0435f913f01ae2f6c135904b048e06a450286cf18291446034885702920034237851122ba30046e1813900f631d40678dcb0e4a427c0d48dcf234a1cde25c91fc8e4b372c684846f0ccb05cc6e3862180f6225429f90ab0e251446034885708de006400685111812356c6ca8d0f196604e4166836518f6044c3948deb106e1d240dd853f1bcd144603488570cf219b417c8019029e456c237807b0812190c28880b30e4a02ba288c0690032215c33c866d05f2053c8ad84090a2204e4310840700e60f8442b846f00f6190c37687130e2e20dc41987c50e5a1c940d4873702e619940678c7f1906321c29984728e6f215c237807f0d761af40b79133019a0b340868d630972359a392c85708de01fc35d86bd213e05c40b980cd0cc91bb603d80ae8ccb1c4c38b883710661d24396810b059a353c4f98cf88c87215c64b8ca506ca02bc38988370e9206ec0db8cbb0a6a05cc65f81a9213d14460a7915b081201ec42b846f00fe003435d86bd17e62fec5f18beb059a0d9405787130e2e20dc41987490e5a044c5ef80d7224605ba089c0cf02150066089806900fe1aec35e8019033a05c4015821d043e1674531420d8bc602ac6e940198032031c0348621050e1afc32180ab022505b601683c28033044c034800d181202ac60d800d230e2fdc2f1845510ae2f8c02f807b181a02bc38a88390ed61ecc0b68243045a00640e8840f17de10cc8b78bda822701a403f86bb0d7a044c0ce817100560834115c6b90d7a0902106c06902260674863814910ae19e433682f9001a1afc106915d1802370c6aa8c3f0276369c1658dc7088a47ea106c6bb0d7a01fc0ce8171019a0324863915b10ae08ac11e851108de1afc222820d1af637c46598de700f2042c2dcc45121d5144603f851488d716e40a7423d847a2192115c13b029e003435f8bf318122f8c1668407088a08aa089c0690226370c0068c010c42031c03983e100f6342442b846f1b8e11340578713106e1d243e2844d1b9614fc23c82898dc606ea0aac46b029d044e03488570cf219b417c811302aa031c03f86b90d7a0a2412082870d7e2abc328428980d2215c33c866d05f2044c0aa85110dda199435f86510511199606390d30c43012c3324289818e215c36086bf0c420a2237fc3fd0ca1199603f86c10d761af48b3420d829e227c203820d045514460898139018e1b0433286790cda1bb4160851100920c3c86986b08a231b040cd8511213d1bb608980c70d7e01341438643a1a61942288c1a922b6215c03f86c10d761af40cd816f019a14446ad8d0f1be232cc63d8ded188a0b34368817b11c11446237807b113e2d1c057871710661cb4085820d859a35342f18d6c82ab01a442b86790cda0be4089915b00fe) (q (ReplayFast.packedGroup 6 0x2a963989075042523ae06888ea9547117c1ef4a9f87f20f6254ec44f0ff12a0e01a83e7086e29ee0339183011529e638287a908f129de30085f894df130c2964a6398ca42a2506c5590af524d61ac835b066e24d21aac1d700f201843be915f225a42e41aa49f788a221a24fac4e902b125be22887f892c71bec3784961862605424adc2c506b524d614d900492670cf4304826c924b06bc7f5491f8abe17e248ec4890f21246e31780bc923303540934913806e1bc2488c5350371241629f8437008206e404588f1a22a1d2a475c043055203ba474c2630781239e231863891cb15642fc48dda116085a46cc5fd0bf123568ef883b08e5230e1f8853f23be44a40dc489f8c7a176a44ec4370115225601a86f091270f043058444911f14fc0dc48898b2a0f7a442c10d2116086243ec0b306b521e61bb83bc90ef00bc1df487587e2477a439c1df040d21c634186c890df14d425c81b922ea0432436c5870c82402410a486b8ff242a2434c7f92325219e25080f085ef090c17b486586ee0f7a1aac21306aa08c2431d12700cd2186230837707b1217e1f8882c84d316141ef426584d21b1c13247778eee08b242bc37707f20f0241ec7c508e520e6165908c86ab0b141888354906f00d404488270e1520d689391de90670ddc1e0437d84f21b8c13a419183221b22131c37d06f61a02130c26304c120c6378882fa10e18d2416c6451053114423a4827a24e1bc2412c76d225a1d8a17bc17301450bbe177867305ed208e22b90ee80d70174035453780ea14da410c061241120760308b0490373fd4264481786fe3ff240ac07922fd204e2279168902301d48c2480b8d063fba402c0751249019e02e806682a301dc0a8421380c2084a046c075011908b603c822c82a701dc0a9415980ee0562044c0750111103e03d840e8433018410c421580c2085210bc061042d043602f810c821f017c087411180be0442206c07b0819104603d8410811701d4045423180f208c2209c07b082508be03c822e82af01dc0ab46198d061862401c83510591ff641a8802803720cc00d47fb906620423f1c8330fc51c8e41987228ff320dc88946e7906e1b9a3d8c83710391e9641b87b08f371e943cd478b8f4a1e2a3a3c7a50e8d1fb63fe87ec8fb31ff43ec47c18ffa1f023d7c7fd0f5d1d163fe874486eb209c1ba47f5904e206a3dfc8270f7d1f9e41388048ddf20f437747e5907a205a3e7c83d10151e8e3d188248f771e8c40a47b38f461fea3d6c7a30fcd1ea63d187ce8f4f1e8c3d647a18ff2208a3cfc7f910251d6e3fc875a8f2720843fa477190421f923b7c8210f251d3e410874e8ed720e43d4475790721d5a330c8310cc11d9641786608ddf20a433043758f4e0dd200dc6ef00351b9e373801a80cb0174032476380c241b23b0c699206d1cee34d903a8e73020480842538102094a212c0830849029e03e80a68afb1a142be42bf8d120afa160c6890581109e04184268857020c21545f58d7217d2120c081048108e604082388477020411d423f810208fa195c6bd06551ac634186b0895f1a1c25744fd8d7613f22fcc6b90bf113fe35d84fe8a031aec28044fb8d7613ea052c07d0149028e03e80a2815301f4054457b8d0a15ea2c1c6850b0515fe342857e8b031a142c044b38d0e12ca256c687095912c634384b08bef1ae42fb45fb8d7217ea2f9c6b90be50af634482bc85871a2416142bb8d120aea35ac6830d691ace34186b286631af4198432d8d7a0cb2194c6bd06511cde03f8fd082d701fc0b5416980fe05a20b7c07f02dd140e35d850280d3100c03447358d32407a397c6891ff11cb61bf8ff28e5301347ee400d801a3042392c00d18191c660068c088e2f00346024715801a2fea384c00d17ed1bce0068bda8ddb0ddc375c45f07ad098613086c880cb246403246cf80ee03440ba815080d714fc1f8806a8ccb158c01846438c021b2230cc69b0d6114a61b282748a23090c835446f8c1e1102235c061059a4602204c05d0626460439488370df6017403c91030ff21dc48ed8230845714ac29684910a0108363b7873a82e3440c085c7f90f410246165908880d300648bd80190d7a01a41ab408f8f461eea034c6bd003219b433c806905ea06ac1ac4069858a006484c807b0d821ae435e8359035e01a404780912196465483e8197048605c489a81392272247a048c2c5011e1af400c8359016602dc83790990d8219e433a86bf0cee0244085804922de01cc09c81eb032a039c01880a507361102085c6bd00320d64059828121321b0435f86b9032e09b489a813922d644e436f88f681230b1404780190d7a0d640d7800d0d761ae4294810a811f01a400c86bd06b206bc05b909920de11bc03d86c10122432c8ca907d0456065c121802102e2199409c913322721ca4396883710661c1c39c824300f6083461386eb011d083603d80d302a6471c203808e82e300345f38beb0a522fbc5ed80d3007e05dc044815302ab1c1c057c8370e69024635e801906b2426483780b7012201a40d7807b068202bc0b88155199224d46898c2b0272034c22984eb086644e437941718d7a00641ac90990d8223543b14155817611bc3608197027244cc89c87290e5e20dc41087490e3246848d581b6815f1b0435d8cd519fa361427581390a8e360c0ca92130a6a) (ReplayFast.packedGroup 6 0x42865318634a13f116c27b852a98a30ce4628441b8c02158c20d85f2915b22b445d81ef115d42661408609050d425684a8b1d099e2cf284ac4cb09a62c82849c1ab06b54246324918ca117015405150778902128a839c1cf10410c6627b816a84a70c64129507184061602837d17921723552836c2c517b53a2e0bd81751d1541ae61f83bca0d3097c140506382f6022a830c6a305f141762bd867b0961416e125808ca0971bdc23b5041839e084a38cc1370a9901a603487189c5f155c2be4e1f859a32b270ec60f0142112270ac33706b1384e7098e1f1c2205dc70e4e139c2638540bc8e2e9c2705ec0ba8e128aeb07bc2ba503b885e0f0a81bc6050af5407e01d8067072e1dac37e50138aa215b2808c60d0d91403634e830b0d6540268f88278a00f1dac1ca4ca3867a328a7fec3330d913fe612682809feb368c8ac4c518c1a07f462882ba9b1f1b146c74ff38cf619fc0f54fef866a0caa7efc1cf04293f7623987b590c61f223d5c7ab0f693f6e7fb83d89fa311841ec47b9816a18ea39ec379084913d627a90488e1f40e410e4151881e18943d087b881130c4c123808902a2001400a870e81131cf484790b90e1a205400380889f9b0cdc3644f5589d6056277dc0d3021d3afe058837900b200c275ac4f717113a4e07084bf024d3a2620a8b469d0302fc0394e7d83ae2082707c18b18f538363408e0b88ba17ac1c384269c0f087c01380bc9c0312246fec6a30d0137de1c885530ad932a61848ca89be306848a64def883a111a6eec5571bb931662be857b00b6316262ec55318ba17921d8c33d0c1e0284135439f873e0ec4018416d803e05b248fc0830102247a6f6cf7b1f0a178c7c74c5598aa20226f5c6990ba21ad26f3c07d010218340fe826c954b2a940334de385923d52449c08300fa00a400e8893088537762e5857a9baf375c74084311cf9375e21984351e11374e3308dd18fb2128a6e7c6050d91194e31686529b973afc75a81771cd5371e0d9817e9b1336243c44dc38fce1e1a6dfc28d055936f675e81771cc536de041807d088936c62a9856e9b5b02dc041835d00313686041807f1b41369e1568da38f161f6a6d0c48b0a0136762e986b09b3316343404d95910e1b644554d8f970a09b26c6c7e70ad935a66b48f2684bb09741424d898fb212926c3cf2f1e9a05dc7554d85810601fc6c1c4910a0135fe01a80671af7460c4024d758dbe222e369888a9ae705ec0ba8e889adf05e47494d6d8d361aca6b4cea302ee3d1a6b3c1e1043d358e84390f093470154053438f9362268c1c789949abf079c0f486809ab71a040f490049aab01e48af437b86f612241e185cb07791b9e03081cf0dcd2a7e1bb8a9e9a9f034c66b4d4d99062b8a6a4c07b08a61fe26a1c1cf03e534f629985129a73069c19281689a670324696c1a1017934a60648d21834602f268fc46107b9346e1268bd783b608e25a8cd1b17ae1b5436c8b5097af2f5c3718b549a371b6c68bc6d30dbe2d4a689c49309820e0c3404d0f89223012684c5530ae534168a680bd00fe4012680c433086239ba67ec5fb0c02109267cc0c11ce52bb62f18aec8e1f091c044870f22f108962d4822499ef20ec23a4cf3889a335a433c04510cd33c62f1862699df2e1c5c48ceb8c0217d2673c3f100cd1c861f584a10e42019a671c0cf01a6397a390c72101e1337e071904899b706841ad4cd780be47f266ac151233e0432668c24703ae45e2666c05b006133260e882450459331605a8cbf843e00840394cbb8c8a09f265bc1a501ba049a659c45f07b9318622c8c60995b43ac0884ca985260cec15e4ca5864a08e2651c0a10335327e4aa89570b76254264dc30d0579325e7c482c91df5324e2a8856e991f11fc26584a4990f1a742e986b49907124427e4c7b81ae05a263ac48b0f2131b624584ac98d317f43644c6186fe0f6262ec56d0ffa20621e2c6050cb10eee1dd8023078931661bc83bc98ab1e2c1554c518cfa1602627c5170a89312618686b2988b19bc3584c3f891612ba61cc29520091f4e3e988010ada196c2514c378baa15ea619c6a305e530ae24484b0984f03242a281a31fd9308e24484ae98370ecc2c04c158d46047c1794c118ab217ca606c41d09f53026351811f099130160b084fc98030eb48064bfb8aba00c25fbc7eb0faa12925f9c55d0ab600c25f7c48b09f52fae19a86c897cf03fc257418181da06025f1c7950e812f7e11a85f48bcf154c2f344f1890213c25edc325228d2f5603d84550ff12f4603e80c101792ee600f8202976f1b1c2204bb580aa029215bc2b700ae08225d9c03d00be2e3c0898bad98ca1c1a5c7c17b01112e16344868504112dfe2af85f296fb10d40208536969301240524b478a42124427d4b2f834a03740b44b2d89ea1cda478c08911e206e2595c0e3052a05a2582c0c71607013c7ed4b018d02077c018855b04152bfe16690f095fb0ddc26186ea95e7010421b808c95e30fbc35685c291cb17fc4724aef82d2427407284fa95db09140e8877695d712e40874ae98072019a332c5650cc92b9e01680d901b60f7c2cfc59f0b4a1a02570c5670d012b7e363865095bb0e0c1c0868095b30cec15d436380f20c4c1b14aa58eba0852235c2cd154a11aa568c25f032644ea560c1a112b52aee1b08064955b073c692875d0425)))) (q (q (ReplayFast.packedGroup 6 0x174c8ad8a1508fe323c54987db0fb20a3434b878b0cc20abe157854f03da15f2580d18b0ba62f1430c86d90dca2dbc0768ba9142a11fc2668d8922ad28561858c868feb1a6c6ce45e7875217542bd867d0d0a0ea42ea84490af6160c33d866f00a62c0220fc41f0bce1514205c7f5081623ca3fac6d90dca245a2f3c6bd066e05848e9456f812e070c0cb441f883e15ba2f2c7451b8d15be2a28b4e883f470487791ad0806179c3de841f0ade2d140f7854501da100c8c98fe3055e0a3454986d7151115be36c86e50d5207bc2a286e50db2154c076918b22ae1e1c3f387f51a1217941c8861320562dba20fc55301da100c50a8b4503de464c34e91550f0e1f9c3fa841f0add3f8e2a987870fea179430987e71a120e447f186d70aaa2cdc8798b0ca2ab0ac417d86b29fc72cfc2a987870f121f9c3ec856f191e16bc30c915a968b1af41888a0310e23f8c36b854513f9285636c86e50a8a274a354c5451429179e07684030dbe1b4c5a285530bce28140f791550c2617943548818a2ab154c07691550f0e1f9c8d5856ea2ab45544b545e78aa61b4c36f86a5082a28140f785e70d531e143fe82b10d5215ba2f3c29b0aa6020c20187431032179c2f282270c26462c2a48655036634cc0bf81490661471e18586b4a35b15145e250f38b9e194262ac28d05fa0aaa490c1ef0aa20a3417e8c550ae510ee1c98087087523de49086d911ed43a619b90e89427287436b8a128f87174c32847bd8a8a2cd221dc0ed08761ef43e187d50e8e129c0c0847d029213f2838c02f004641c2873c0b5239115562aa861f0bc9107e8d685e4847f471c87990e7214a020c11f833702c2065c05d841f1fee13f40cc901703ce19c40948137239d474e27e91d18cd21b228e7c2f506b529864568b7294b3298436b8a58a39b14e45df51c9850245728e3c02b047541c61c3837920e147162c0857d0baa0ef28e1c0530149470619a86bd10e246ea8dfc0ed237b46948b4c6df22d146ee8d991b993de46de36c898ea3671b7c3698990a363201c404878b0fb20abc8d7c65f094d46b630991ab8b5e19428d4c7d90951455e36c91571571469e37286d711fa2c640768393095214f421c51a5924e1b6447d51a38afa382c32851a18aae171c2be519f8932059c27e500b8726402a877c37f21dd3f3e5998fcf16512436267890c97d71af45f55179816a45e28cec0bb06b5466e0168ae2a32b465436c86d31661465659986df1779464e2a2918aa26b464c36c9134a3272c8c36f8ba0a23744dc88d518ba30e462636e86df0da62cfa8c3d1870db21b945e4518796aa1b5c59e5185a30a1b7c882518594d21b645205183805609028c0c023041145fe0de80bca2f70e1c1bc857aa2f309040178ae2a2ef069406e816aa2eb1e141584967931a0bf44b3517385fa25aa5adc4d309ba2d6a8b6c031054645ae24a8680a2d31b4c47e51678cc61b228b1c5930c75457622e86549d171a0c5a84bc19d16051259acb350db21b945e04b35968a1b5c59a513f8db21b7c5835133a20e297e89986d914bd2e6e89f86d90dca2e6a89fcb1d0dae2c8a59dcb3b0dc61b9489f4b3ba2ba1b5c36a8b3aa2bb2d4c3708b3ea2b72ca436b8b24978b44cc52f86d91475296e37186e514b528fe51d86e1147d2d3e5a786d917892d3e5a78b38a2af0bf46df4b4f8dae2d3a8aac2ff1b7d454e1db914b83fe1602491c92301da2e7a533ca670daa1b8c5214a6794ce1b6451f5147833a02f28a2c3b70891450657c86d9159944fe5e386d9167532b602f8cac9207135c26c8902a27b40541585139836a05fa89bc6e5164644d63698b20a2671b9436b8a42a2630784120512f8dc21b5c3728b52a25702cc120802b02d1449606b810696cb135c26c84cb16c9448e1878140a243171c31d511f8caa173c31d511b97321b4c5cd5113a22614cc29f8d18a23313642658a52a22f06740e551139a2a14e46ff511189ae13645245107948244163698a4282a311540a850db808a436a6c7c6c31b1d43fe030877c9a7b113c69e4ae788c22b9a87ec0c90395431e03e90c6a0b700fc82d4e018d0e38026a1c0391a8533560698cd4971f00f45c750f98c0e1962408c035102143460f190d0a177016c85d50a9889a42a284fc1a9213d43de0d48318a0c700f483150f5835e0d6a558c0bf1561044e02f8112a1a7031c86950df852a437a608c5ff182113d60d484f49bcf0ce46f34ca981fa32a2740c0491d012cb60d48b2c8e7317b439c4dad8d7a36b2873d0e721e6029a11fd10f084e00bc1c28c05047d43ce010823aa1df116421350ed82c213fa875c6c721d3058427e867f2009439e05a823b005e109a032c6e500c9439633886b0a1bf0ccc19450db894203ca86ac02b003e0822834c0c320d1434616a8220a19f15642ff857c99fb33f42fa4f19852a0ccc1954e8b9232051a294c2450a5135be23181af0a552dd602b810696e70e4c6844b719d1635bc78c45c18192152a2dec5bd0b8118565b88b730c2a2dd25b8c61b0c2e2dc2866c6a309860bd2865c99b0b8317044ec50c987260e444c95047897a411a27ac0e509e9431e05f8feaa1870fc429f8478969302fc5a450bb849a15e485bc1db040d42d624584fca16306a463d50ad88a214da855c68104c6158401850a986e610c420650a78b2a3f42852c1e10475) (ReplayFast.packedGroup 6 0x2c7624c84fc92d32c744b44f778c060cf47bac6b90d9125a64b48956963b2d9458e4e3b8d3e16b26d8c1610a01361612588369a1f1b645344d0983de2502602c37707b52efe71d8ef51ea647dc7b64b798b7e16ec4ce4b7796ee1b645874b6d96f21b645884b4fa36a1f1a592c0b50a5d071e19b8b6d013a05840e380bd082a14648764a058c0e0e9c22049ffa12a2c9232fc65f09dd200e59882fd15651a4684c86568c230a343488802813b02748c545538c0e1122290d17108e510e63f48fce880b16cc4e742b19b46129a07dc1ef128502765df8b35177e10e4290902d01f602745a78b3b080a2f146ad8a13056243a459d8b4f17360eec2408393080e34243ff87e909da141450a8393080e08147ba40fba05a148421c8683177e0cdc35e86c90c2203ec5a790e9080a14945e28407142a08142a985738db2274a2a9cb25167e1a5c2868f7688731a0c5df83370d7a1b5c37284390d92148430880fb16662c645a78a05080e40b452181ef0aa60ac639d82fb0561154e36b86e5140a290c0f78b3322b614942838a15040a3dda21cc6e50dae14845cd8c05205a2ccc58c8a43169e2cec50284390726101c2a981ef162615cc6ad89ff0ffd301607d8521866e1af411f8b3a81f7027407d422ba3c21e4c287409d9a1e058429085230d7a08ac19b86830922058434d8c051b0a43bc0b08337083202746794d5b8d36406a158cba918460e2407482b0974714242858ba2968b40f48da90a8847f181c43840fb82c20cdc07d86710cfe281c8028021214a3f3411f8b450a5a405c05a830b014e0bd40948196980b1af46ad8a06847f058411f84fe81f7058419b8c050a022d145ad409d81f602740cc4c5598aa370c6d8506187224182293c45b0a4d41868308fcea1e707bc15550eb95ba0f7a874cb150db22e0a855c57b00b6080a39cc6bd0e7141de05a852ca0e3124c34050618fd61f5483b501786b60caa7f1c93704e6261261bc45b084d1efe3028c368947155c2bf44698c0a468221cc481080e135c1c68469094610e43df87d69f9f12042774fcd832a066406080a69f7b047c8304fbb804200bc1de4f4f823e13427a5c3a30b012c764a28301128d2c26305809d2289293e55b84d7153129265848b1c948b29145248a5d09ae293a522cf4b222213745224f4b948e136c5264b0989ba2c22553caa709b62a5a6fbcb6512d325a417e898e96cb0c0c17f895c968b02dc5a24b5f860627425adc45b0a5913465af8b6516b613426e8ccf306512d7e6fb8dd116bd37de5ca8b9909aa2d726e8c4cf09b62d8a5b6c07f004e281a5afcb6d099a2e9a268cb9709a22d7a6e7c32b065a02046794dc780fe02041964da7816a149a6cecd9d1f7614fc7a74d9d8a6a14cc7a54d899e9a3ee429c8fbc99e70a841518030991f01fc03e8198990f01ec6794bfb8386066c05f813e8e730ca439c8680979f1a146e74bcb8d0a1af4150855d0d012efe19b86850d7a1b243028b3a975312242564b918b5a2dce23083d6968b06bc80b4b438d0a182c3304b3783be080a580c6bd00620a848554a6186f210aa51ec0510145287607f84b2943318245f54a15970e43bc1579193091613f434386bd0c0e1b2418e919f0106285434c84ad076a42aa50ac2af09161e446304a1383de24da508c3b30959283e35085610d01282602880c30145281e11d900493ff1fa47e7493b8cfa0ca248bc303132123de3728914919718142ab85c70af5231e34f868085630ac468448198916016c02b84b08ffb181483847c38c0a1f0a3f2c29b06611f0623f87bd872237dc6e888068d2f07bc496468f8dba1b7c2678b248cc31af47e6456f96f21b5c5b64555979e1b645a1443b80b60f0220fc69b0d010abe5c3841f055e181c30484030ade155447b8607147a1984347843b17221b6458b468f8c0a2f2c36b8545177d198630489fe8aab0abc30486070ade100c8d685550d1e1a5c0f7839316e6198440387c10fb21ef436c86d70a8a23ca3dec6070a8a469c48b46ef8bb21ada354cda709511a5e15786050f791a3e157868f0db21b5c303854516291a3e303854517061b9458c466181da46c468445e7a352201a2aac2af0c12181c2b791ad0aaa179c36986d90c121cd450145e7855e46b430486070ade155450286090dbe1cd450e45558c0a182420186610d1e155446385e711951556304840301da1a5c36986d70d521bbc3ff87e50aaa151450846ef8726154c304856d0b5e1bbc40c855512751bbe3c287d5094e197c35b82fb05591aa62a28a128d2f182450286090dca1aa2347c6070c12282436b8545140d1986302860914321b5c2a28a0e8bcf155440c87fd14c115be11f90ea8a9f0a3434a86ee894b160c2be83b717f50abe157841f8a8a2e6a155c28d05550ac66e182b0855f43bc20a91c1083e0abc2b7916908161524252854f234915be19b841502c243a427e867b0cfe3f541958581087a065c2b78df0855f1514157454f8ba60a0432c44a5819219648908654855f020c35e91c121de467c20f85e70d0a10642018bc523162d3c36480ed0ba62c042a786d7055e124434d8c830d6a0c7417d86810aba155c0188b37076e15542c1881903da45d2157c6d7161a462c2e9915b142a11fc34784cd1512129414687d10fb61bbc3c582ae8a9f2c048c585d3178a03b430c8b3f2316)) (q (ReplayFast.packedGroup 6 0x3b445f92bf0b6227842da899f17f60f2c34188510d862afc32c52bf8d064ae4344895701da22fc07483cf133e135c4e881c5257d2afe3628abe97f7198c334811d037a2fec26452bf8d8a1a0c344819b1d02051c09f92bd823e0c3a95dc3bb18052fee3628bfb0d864a740d48feca5731a143418687136226d42df85b3132a0f3c4d952b78d0e26b2596c6a105f1081e11a8237040d1ce61938b2d0e710e161c284f315c54ad68ab8030a56742c427d52b184660cba43bc02110ed48369068030a55f118c69450ed883a43b25bfc46308b62dfa750c1a91d414ab62488a94a55701748f052a9805e009c01083371ba10ade0ec82b6a54f1a1c3d5c6bb0d910e5e1b9840f0f560e5a053c049014d4a96553837900314a8e0968c22a537308c78ac05909590c561a4829106290cee2af833a93ab4a6c4ea81791e290df6125912d0ef20df2950c60b0b05036e06b80db09f94a7e3168b7ea53b1b140ca529b82f6275294cd299198e05ec612529982f205d46144ec3804601ca743ce751d7605dc76149d59d1e05d474345b193aa27644f585b113c134264ec8d0912ad275694c89d70b6e275294cc5b30b76277a59bc04d166d4a5e111821f05be40e294ac0d302194a4e6af8238a523116c27b873c95df069c1928aeea51f116c39e528d8a1e0334945c4e902d54a2636989c0a50f1d3c0dd5285806a019a941d12903754a060708126a4f3007c93c527f85220c5a93ec1a902d149ee37a91caa4f300b41df5277805e00b41528262985f30bc8784ef39dea0b1c7794d9d8f4e1c42101c04d0412080c306857a9b1336746c4527583c20872939c45906fe0f7a1c3c3870a0213f42bf927186f230da91dc5ff247549be22b862aa4db017c03082d2a4d71b1c32c5269883a1402933c5190a8949960768dbea4c7047c0a25261a012019a92fc44d08e91ad634d86b4a4bb0a5c01880f70579496e19982c0870f19ec27e8501070e30da92cc45b0849495e33f8673099149568ae862f0be5494e21184faa4a3016c8d35021a04213ba927c4eb1e4549360ce816885ef258417b8814a49706240b5524980ba25ca422c08100fa099442252478b3a2a7a922c03701a205d40a9920300cd490e25c91e6a48303440a9523fa0f608e40f485f2a47b037487b4721806e1c825d6d063175a044a91dc5590be948e61668faaa46f0d0c8a852358bde109a0dbc1b7225344a40335233875a1efa918c1b70e9a449c87d8067000a0432916cbdf046a24ea5efc60317bd48a61d68c6ca44f16a410f51f58412081c19c829306120af219dc5fd23e90b0e19d82c2a2a7183c8a94c1b8c16306a863c1af218d37be3008deea3ff18348ff51f3866647ca70fc0611c3d48961f392238076019a910c0771a9d487e026902ea43b03b48ac521b86721b2290cc63b0ca1485e05d8636837f15142a681bf1fd9485603e8083088d484e03f80830a01483e8ea84c8a41b0a7c8d55207a40e2a4c17f8a429447288c51c82ff150d288e18183011445482e338867301cd29a65618b5505fa29a2053c0bf014d48262ad83a50af50d861b08f9f06d63d32903c3010606289a902c67d0cde0bca901d0bf0df948062d38680a38b18142ac8c592389293e0d7835889bb137452751ff8aba07e42be5131a26216b48fec62d048147ee0ce9048960f2c1c5aa51f9806205746e750718d4641c238ac24104d91c2628b8c828de71c5438486f2a3eb18b42fa516b8d3e45aa8e2d1d3238947b603f80812009469e04191ec9f2f0cec07e81c303353a860d7832a9bfb1aec6fe4e999d323e5c75082491ecd3a6674c824504963a7a74cce99048e3d6a6fec29f1bf938ee71d872c963b057c58e4dfd892237f28d0ce3b07ad286e3648a1b032d41f62ac8605234218b468d85f4927f15642be91a700b615ea329c6050b8e194a384d07d127e091c384489d80822272855c67d03ba42aa8f9c295057947be0d39048977300ac5dc51ed86f200c28e2c6050ab246a4010802f238947ae3028650a3d3043400887f8a3cf033c08651e3818646928eec5e304592a9e57d8018952b0e1421244dd954e137454a4b2581662c9259ec21f16792d6e5ad8500a3b7061c0c48146a3ab117c1ec4b07960e0d0c56151d38ab218142fc81db2351473e20c8440a393108c6084a99860225aa54bd1652315056e0ad84fc952b2a5454b84d9153145a6350829f0d012a368b48a8c94db0d1453651c7806e019a0a8c5e302a147064bd8303129146c64b589790686264281fd03f23e625728d6cf9f1ee609147cc42f1853e0bc28d5c6a322d546a611c85f8a34f15642fc918f0af90a5e14b829900610a7e14e829ea34b1ee432a517f835a05128bac51f0a910a7e14f8030a07f0d1c1a4896c9f3740fc00c4f319f363efc1898f3095ab0c0c4a64a8d95aa0d245484a8b951a187c5454b5f96be253a48bc959122e27ba81ac6a3092a0a7c3404f9d8dae26127a4c11b027d2cf63519034962302842224aa9823e0bba161c0fd0585293e5278aa8949329245888b2109ae2cf2524ca4909b613645864f459f563e741b28f4886c30d7c1b08f44a2e72b241a48a84a2d30d1c1a28a7ca2b72cc42848b3ca2af036406d8680a2ab068c2965145838645fa890c69d238d44464ac917313213dd63018f74a12b174c8c54b5f96be26127e6c1d706c5) (q (ReplayFast.packedGroup 6 0x35d496b92d5259e0f8434286c50d0e09fc30486511816376441f83bb25a609b48988444a5bb4b3c6fc52db88ae438296cc6830d120c3c4b48db89b1f00bc0118d8ea5af4b3c1f0827f00e6013c6ec92d5a59e37e41f48df2a59f4b3c1f283e31c054b3e1f092cf1d024b4c6ef83f318054b4e02a88bca59f182432883e10d0a19ac36286870d1209fc96783bb259a111413685ef06f211748a683c100424b469688240a26317bc33386630cd61b14344846106ee22f405e8fd1004244c4968cea114294b3e6ef83ef1bb54b3634286870776016c222837907814b2e2248c4121de20142198dd4a5932ba49128d34a58f0cbc0d38328a58b07042a550aba15608125fbc48117ee13b2961c345068e29ca95fd215257b1b9436b8990a573038c0b452158ae62612536c34714d946fe5558ae506862c8a34bc9470d2e261a8a5c6d9130d408e0a69022a26f44dc58986e516dd44de36c86d716193656063904e9aeb35d46ca51358912231a88dc08301022362743c60b22352dc65b88e86a2370ecc90a5119875a2ea2499c07d010224ca789c01d004e082275ec07d004a007403f8107026e065a6cac0b9005216bc4058d949d67183c7e94dbd9b7a3aca70dce8d1e2605e475e4d1d8c1636da124cd1d0492385c1228e1a8493091c1248e38a20b01f40408e671cc609147344e439cc615ac7374e3782ee06e270cc6990d6130e6040807f066630e268ece191c6e092c7214637817218dc39a863a894b182c2524c1b8d8e0ea42ea84490b06443487c4c1598c211125d3c02f005a0a925cac60b0af52d9601684971683140493e84fa964f00c40b38dce961f020404188e4877318341dc914a94a309b406180a4948b15740fc8c1a8dbb1cbc8f98057040d010e26980428387294436e8303038603a452289808dbb070c07486830dba2c9c522c2fb0d061a244b4811f02811b7652882a9142634fc58781c314a2291407486c501da2ca436e819a96531a0c45f46dd8d0a1a2436e4b0f8386284c5874a51838615345284b0f9b360dac68a4a518d061a248994a3784a244ea4a9ca1323ce32e20e1c953038603a44f086830d12072489941c3946e070c522c6830d0e26d251bc0ed0d0621440e291bc92a7070c3418952907f0fb41f9911b1bb1070e0e186df0d1244120e1ca3705f603a434186c30d120c0c36d81c3131a19645258969023e29420e1c6db060628dc34286c3038616bc32c8b410b7e2c3a0e1c3030d0e25fc1818b65148a03a418180ed107e0bec3358c1503862ca241fc6c5191e20fa0e1c1c311652ca60d08a3714261b0c05e84610caa380c56ac6850d06177a529c0ed116129461fe8142937b0764913494b8726252a4a9c9bd038a254a522c6d3165128de3418a45146e292e4df8303130128de341868914a62b5451b4a45819203a44f0c6830d1219ac17d8969182a278452288b705f61a0c34489690396047c0628142948b1b1434186890cd2323c0e189691812117c45d41bf8d061a1c34481bf1495254e4a98ba69427214450986830d0e44d2509ca130086071434191be94271a243419184837f4464528404381d2010c0a386830d1206fc1874903942627320dfc0e9008604fc08f81bf0d06240c26c89538dca2c9a481c0e9008604fc08f81bf0a9a1a0c3478ba68dbb096c10241bf81d2010c09f8683028e15340df8687226d06fe34186870d124af45ca4043808615344a9404381d21b1425086dd037e347402186830d12153448186830d12291268ecd1d07fe342a522c3ff09b63762481cdf909b714fc5af4043837e010c25092b9120636e46ef8133198215346fc91e721f61d34447817307f6136a481c04307fa03a436286dd9d02066c2a684db8d061a1c3448a4501da240c48a84db0db94ae634286871a3a342c0278856808706fc34386c32572010c68e83fd1d0230a495f8b051a16344422483e3086e2d5a95fcc2903da1b1434386c319fe09bc12589308087153495c91750a7e010c0998dae808745d429f81bf00860ff46fc4043a2ea14fc65a8e8122ea14fc02180cf23ce1cac84080f102f6311a95cc1bf257e4ae469781331932033c8f3872b0e6642043d692c31d0230b401e817b01e14b0e1f084df0a7e34ea95cc1bf25820f8495c8db9026633048f387330f5a138a95cc6890d0a4ae2960c6890d0a013410481db040a1b143618e810e5209aa95fc6850d12347467a92b9840a013410481db256f1b1436183fd21a63a0413551758d0e26ba83fd07f0ad9446e02d88bc96bb0fac1f88dd88dbb2d74076890089c7137c36e84e29a0b10f41e1454f8aa2153a613cc1707f2300a5fdc42f02d926f6341868913792afe0e0917493c3278433586c50cd2302428e8d0506b127860e081af0a8d26f652986830d0e2e5c076890e92a71a0c343911a929b013c41948bd8d0a1a1c41948bba28a02f40d4929c916f198c33481a3033e1322428c6832315212e3318669023a13240d1813e8b771b0c2d94405a55e19420dfc5af0d0a1a0c3618689080a4adc4a689bf109626ec07684d90b7622dc4dc89bd203206fa2d9c659184e1532202d2b910a2136c26c840525721a143448949117603b44a883cf0b66254a45dc685117616cc1e788bc9293252407688b4880b45943428999139a0f3c2024851a57216bc07486850d061a244ab885113b2) (ReplayFast.packedGroup 6 0x204c68285e1189a30947f884e924893fb634286871b1e0f0c21786c5048605cc0cb88111a0a348e41a87c89a0b18f44098475189a314e22581a908d52fee343868919ea34d4616881102e605ec631886380b2041a367c1150d0a1a1c12d8d3500aa1b3c417c3791a091b3e12d82511a4e01e467a805d0c7a34dc226871d089a1ea48618d3e822b090c31e8389007620bc08a825b1a760f9c03391270e0a1f2436789b11a6d1b3e12d80670df602bc69d82511a4e039c34386890c7a1ea44098d4110c62e242178e1d013e11ec23a810721ee14c42288c631996351c3678d6f062634c2431c4e909ee332c343868900ce49143808c630e9e01440838173111e34fa08ac243105e00ec1c480e70d8a1a1c34486090c7a112408a8c47185a0f9c1268d8f00ce1c143d48813189a218c23189b11886109427484f7184a065c9228b75183926c6218925e90c7199c62985f508a230dc23a84311885045607386850d06090c31e811507c220fc1f385dd0c9a34ec6fd8585049a35f419d8151a1de05446f241158076218c08a8d3a90c700ec343868900ce204437e817302f644545ba8af318f920be01d8cf51a2245bc1f38c29022b0454579415186e610d40a8446b8d0a1b14344827f0c1248ac8a6816d80fa3c4c136411590c61c2a073c6850d061a2431e90d5022a039c06a80d708d60c3c09b82c502da34fc64c8ccb19ea18d43998fff0f521c0469d86850d0e0fc429f92c917f611ea0b6c6870d0a26c40b6801f005a0f0407386890d0611ac09b854d07c210bc18782c501aa0454066863d105e2ba44a986fb0e0a31943d4810f192a32d429f847a93630454344868308d60c3c16280e701ae035441789b119c232bc31a8fff0e022d7457449b18d121a0c235830f058a039c09b80d5022a03343428687105e0fac57486fb0e0a31943d4854d12a6043c64a8cc3198215ac4d889d909b22732661c63d0c9a32d46618451218520be344868308d60c3c16280e701ae035408a8ced1a4632e44178ae888d7039c06a86890056198c33586830c1211ac4b482f5208a087a697c68923823fb2235c0e701aa045413f86890d0a4354697803908d6009491592cf25af018c0a252cf889618f407a81cb1b6645d629884711b5d11ae05d80e701aa035c66c86890d0a4354697811500c60094015846b1a660512235cca70cc619ac1798da5043a11ac6a85045a44e43127f6c683133d039e07381150d121a1486a80cd1a7e00e442582c5022e32e48788fff0e02019c691c115005a007c342868707c20f046ed89bb87ce37ca425c6830d120c3c4b48db281cf045403180250cc619a4073884b0232411491540e7822a09fc012824301ce15342a2845f1a5111c61f887b508f1039e341868709a20f8423886890cd61a0c33489bb01ce045c0988969165b22dc63849bba22e05cc0c38811183a22de4a98a1288e3254c45b4115803e11c4869811492a71a0c4a99175099e27424a9c6830d0e132c26989b4916f284c63e8c5f0a7e26e208ac27f003e11c403986890d0a435401286830d0e182432888b70c6202f408a8b2d182e254c1fd83cf061e25a46978da91b6615ac4d889d9099e26ea60bc5a90ca12e3e34186891be636cc8898b5e965b4b642d489538cc619ac3348b2d05ea069c09c80e6917712e450948b78056087c304827f0ca21a2434290d5019a00b401286630cd61b1433488bb1a76348c23083df017a16ec69f811d116e13240d78c9919ea3a847de8d310a7e0b3461792c3157122ee304827f08e200ac10f8651005a0094331866b0d061a24334846107be02f408e84c9035e3fb40d48fbd027225a46538d511b4a3364235c1cf08d511c6605801f0d0a1a1c5c788570d0e1a145c7816d085e254c45d8a5d022e2f8416280cd004a182431e8651255e304c22790f10e661ea42388533181d2e3e45d8a5d022e2f8416286890d0a43545f680cd0486300c0238b8f182e15ac878872b222a1d5c5798bd904a22fd40e881f4971f297408b8be1004a00ac331866b171e173c10f82f905ea34cc09b8c0f17ba117c50984b918252e3e52e86850d06177408b80250cc619ac34186870b3a0be469983d508be303c2a284d092a7007c01686850d0e0f841e08c0307c6303a45dca5d022e2f8416286890d0a43545f680cd0d0622ec1f092cf0bba43c42c2873120ea16745f881cf043122ee5f48a5d058a09fc066863d117603545f090f10e661ea44a94a5d8d061a241878a5c92a703d44a9847b0a7e303a52ec96917f9254e016801f0d0a1a1c21783c3014a300c21b8bd891772fa4344868521aa2fb413f801f005a009434386090c7a254c7f6864d1832114452e87c708ea10bc1e18c03086210dc6038bd908b622ec0524a5d98322f7401680250cce19ac3348243221644545c78bd904a217d45fa81d1045a178c603845b1fe202f427b811501cd254e5ee8be90a92304c40985390f921f2c87d874f0d061a245af81b902ea254c66c80dd0281254e3448683061e0b1408b811322ea03b44a98cb9099e29727f6c0250cd619a47f681ad0352039a968d17108e93436219817b1a1922f6304865125a222f24a4c94913294b463438685077619ac362868904fe1824010801d00b6027c136844508ba17bc96880bca5ab1a14362868704da363c21d51319ace414c136483fa5ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7140e143c38d061a2445788b3060622fa0e1c6890d0625a41628b5f12a614cc0e18c4d183a068c09481cb184206141e141d583aa30746258a1312a615340e285ba81e70c1445e8151013600e403387050f521bec63286090d8a07b413680e704fe18f40b980f303aa30742dd92991852204c62690f71886312c22690c28b771a24341830f058a04c43678c21078718d461241d58d121a0c18782c5025a04dc6258c2103a7153461a40f382e60c1445e8151013600e403387050f521bf43ab90810c121b140f6826d01ce19ac34186870d1219a4121863d187625a469781d3071226c42248c4301e63074083802100460abc2f786510b9e2cf493940f38d0a1a2483c82a9002a25444a580f283a705cc34186870d1231044318c1d20f20aa40e1801503aa074c079895708fe1a2c2678dd2860b22f40a8809b0072019c380876f0dfa445437d90c10c121b140f6826d00c6039c3418689048635fc4088af3085e10cc0b985bb078625a469782c5187a2fec15483050dbe255a61ec6890d0625a416286090d8a07b413680e70d0e19a4083802300b2375415785ef0ca2173c89890411aad16ee13f8151048620440b988bd013600e403386fd222a2bcc6bf86fb18ca182436281ed04da017407386830d0e1a2418782c50b762fec083812d026e01642a68ddb195e30d64a9811097f70544121881102e622f46bf8433085e026c01c80670dfa445457986090d8a07b413680e70d0a1a1c344866918ee31e41dd8379055e17bc1fc86508b7705cc217807502f605e42dd8d0d253243dc54e8d188b77020434286870d9e338467683bb1426254c1fc85ba8d9f020436743c382e61a1434386890cd236a46d58379055e0f0c11a805918e205e40a3924d19b122f60a886090d8a026c0f6826d01ce1a1c344827f048622f45fd8c3d020e008c02c8c471afe204494286fb085e01d402e86870d1219a46888d4102ee0abc67485ef21ee37ec6fa84570ff12fee09b8129186a2fec61ec1731022311a5fdc6870d12041c02c8bfa986b198c33586830d120bcc4b49275194e36946a882cd15592fee0d0914d0396311c2a28d7f08b6350245ecc7d02a21824362809b03da09b4073827f048622f24a4cd3305e522f60408c47102205cc0bd81791a2233a4367c19d02d6445c93380bc82a3026c342868307c220fc2ee85850d9e05442ce8d5c8ebb430437d8d248d9f1a0c34283e1107e177404d86cf1a4a0fc41f383e10d0a1a1c12186fd222a201421783bb1bb51b3e2c2859d1862054669281158eba3f7a04dc6850d06182404d86cf02a204541f0883f07ce193461a85dc822b054404d86cf049a363c34286891e260454304863d117a25245fd8c41244a1c143d484750896113c6948c4c97f7182436788bd0d0a1a1c02d8bfb10ae19425fdc09b0d9e1a14344805b0412076461886090d0e09346c783c3088a3c4c08a827f08ba10b46998c2123ee30f24a4c6850d0e10bc4a4805b078525262178063188210c46218bfb08ba2524213833b1fa12fee33385f521dd25263268400917b054404d86cf049a363c344806301ce199c34386690c12090c45e84491afe10cc21b8dd5102205cc5ba82af18ee17d43268401129122f6342868700b62fea0a8c09b0d9e09346c786850d0e1824121815125aa016c1f083c3085e35fc6234151917a1b3c126809b0d0a1a0c304863d07c220fc2ee864d0b0a0cec61a8c471afa11240a88dfa917b026c62382431afe026c623842f01361b3c1268d8f01ce090c45e8d0b1a83379421a8dd89a171a1c3448669055e05cc40848bd806a093412185e10676414c6ae8d7d03ae08b48a18066855f109c61b842b01760abc0b484fc8d9f34ec04d8c2d0d9e090c6bf84371a6a026c61680350c121b141368081022a18f445e83f90ca234fc9578d41089e27de2998470917b1b3c04d8c2d0d0a1a1c121863d117a0eec326842f1a8e201422892d08d9f026c616807500ba1a14343824307c220fc3268d3b1a8e0f9c2288d35077610bc8c888048137096c367809b07c20f9c685409b8d9e096c1288d2700f2045434286870c1218f44fb809b031e02846318fed0c9a215c6a28d349fdb00dc03e805d1fda19424fbc6cf04b60944693807900fa045402e80e70d0e1a24304863d1bc2318c01b89f7013e015469a8d451fdb4abc6a080671aef113c8324d459a4e199c2fa8d4721de114469b83731a0927de367825b04a2349c03c805d04fe18f4052842f1aee351432689f71a8d35de367825b00fa045407386090c7a16bc6bb8651089e4abc6a04de180a2041a4a4c6870d1225226bbc6870d1210bc0508475020e1f246319127238d20be02a86850d0e20ba682c4311362178c3e3c7c7236a103a367c25b1a75045634286830c12045436783e1107e19342ee8d0504b6342e9698d349a0b30d469d83f11a7d30d61f086670486093496685f51bb211246bb8de12596167487787071aae37543b481d723b91b3e08a86850d0e090c3678d3b1bb245bc126805b188e363c5fdd03b1afd1b3e08a80e70d0e1a2412186cf17f630d46858c41102205cc0bd8b7518ed30d61268d8f0d0a1a1c304824300b60f0c2178445186a35fc6144c358d0a1a2402d8209039a1a1c1268d8f078610bc07382430c7a3fb45ba8d7f186a307401b80670df61c143b487a9045a) (ReplayFast.packedGroup 6 0xc140a24113808606cc03280e70d0a1b1434186890c120c3c16e82d902262f8409f8bff056e2fb40df91310387086c82241bf8d0e1a2412182511bc22fd40c481d103862f92089c13900861a24341830f05ba044c62b82d918e632040d980e70cc619a413f860918fa10a425a84c90222117c39590fb08d6442c85f874d0352223c62d817701a630741288049037e31ac0e682f6822704e4344868300860c3c16c82dd0366090c31e84cf1972136c6e480cf0226094412d8e810e561ccc6c08d3f07c2442c3d481d1102a33b46f98813041a314c6ff44cf8c12284c25a84298d061a1c2a684d10dfe026e230809a83a71a1434481d90411026e91385a9005e0f7a021c1b300ca198c33586830d121824121809b17e23584021830f027204cc17c8c67193a284c5d984b91862359474090c70dfd010e0328bf11ac2198c33586830d1235444b482f502561534633804316bd026e04d81d3060b01940d986830d12303c2a68c0b0a7e2d7c5fe812d116e2f720e9c09b03661a0c344812b026615340e98c8118e22d7c29f8c7c83a706cc04d854d02661a0c34481d316be1a0c34486d7122d010e34186871426010c157c4cb1369074e45b8db28137026c03081b300ca198c33586c50d061a1c344827f0c12090c31e81d3061e0be41828be117b201d45d98bdd1d7a303c2a68c0b0a7e0abc2d7864d18321144656904b096a10dc61384d0855f303c3348651124a30241578c12860b19ac33186890d06026c0e9830f05f204e412184db03661b140cd86830d0e1534214853f060a308462b817b142624242678914860b14fc0d9854d00c2090c45b8c1d060a193458290d3191a31dc019843721590c160d9854d0cd209fc30482430ca232242308d7508d624940d38c090609136e6258cb917663202214cc4718fa2ecc65a430583660c140678bb3253221bc6264305990a0abe25c89b883a706cc03286630cd61a0c344827f0c12090c17a896914ba30ec6538bb318e2012c0398db30a9a0fec6d784491b5214fc21b8aa0813706cc331866b0d061a2404d81d305ea25a42a68db312ca14fc6d741d38cd6199c12d825103d6198c34186890c120c3c17c86510c12019412880e708c211ac0d381bf17c22fd48468be4837f01f40248e8102720fec018929d06fe11045a440f38c12194204dc0f304a2019404d81b317c22fd4605807908a232b42148c0e81e7193412880651832026e02492b680cb039c3418689013603cc1288065061e0b140df82d905b60abc3268aad00ba352c0e98d5d1ad601e42dc42af80ca1a24341830f037e0b6c16c82c501e6026c073883f15d21bec6328aad03a71a1c3448c9d022618d46338ccf031237820dfc1bf0d121a0c032830f058a03cc128809b00c6039c34382af060a04fc6f081730312074c6698ca11b0233ec850853f1af9074e07980630d121a0c03281bf01360c3c1578305027e1a1c0738de103120b1412181d103a60f0e6838c950386331a0e9c0f300c61a243418065037e026c18782af060a04fc34380e71bc206240b982c503a632ac66e8dc9214214fc6e241d38136074407980630d121a0c03281bf027e1a1c0738de103120c3c162824303a632e467681c3838618d20e9c09b03a203cc0318689037e04fc34380e71bc2062401c824303a6324440a876d0ee6449c3d48067198620fa0e9c0f300c61a243418065037e04fc34380e71bc206240b9830f058a0f0c0dc874d21f6074a214c54d12a50f0e04d81d10d121a0c032830f058a090c298853f12a60444395910b102a33a2182c2c5025a0b745568c66855f06fc344868300ca0c3c162809b00c603a409f82dd055e153445b42af955a35820dfc0f300fa09fc0df81c1208602f2106c079118907562288470837f01943448683026204dc18782c501e6094404d827f048606fc6408c6b18ae254c0e881d502e6061c62d863519aa1cc4189907518e60b643b18c6683ab43f488b81a118b6044463981c38e56442c40a41bf80ca1a243418131061e0b140798251013609fc12188b71b0232e40e880cf21e21cac88581bf21fa445c0d08ced102a37220dfc2511b0219ac1218187065e33b440a90971b910196344868701ce03cc032818f04a201f404d868304fe090c0e18969037e10b40cf811f03aa05cc0c381c502a236046408ced03a241e447584290eb1075682181ca837f1a2434381be83871a2434380e701e601940c782510136090c6b881d118e2070c0b98187037a336406889351b4a2054106896083870194079807d013600e413f863d038610b40cf8db3089645d40e541c38d121a1c07380f300ca06fe0c780630285063e0c78de080cb15340df8d03013603cc1288d7103a200e4073827f0c12090c37886fd0e021c143ab874f0f5207d40ea81c302e601940dc41d58c7a10bc0ea8da9105e36ac6d7844d08ea0f8496941d58c7a15ac6dc864d1b5e36ec1f388288387199c34386890cd218f45da80a51b52008c2b58db90c9a36bc2fa83e7055e26c46d541bf81e6018c07386870d1206fc6f08146837f05cc3448683013625a407982510072018c33591db028a0cbc08d811f02a2345455d83591b9105463418953149606fa079c09b007207b407386c50d061a2413f860904da054445e80670df6319418280f303aa30ec62583c3038630a42a684da8387)) (q (ReplayFast.packedGroup 6 0x9941228938926707940f08e6703da02d406280c71cd20994122893307fa0fec73c857f1c8624e2499c1e11cce091473a8e731cc214fc0178c1f183a0f5c055854b126d23ae3d684e4917b192423c48af848a09e2436c3e10e5920fe22d8384905f0fec827482980f239f240fce6717b6397a3dac4f7170d1e8e2288e728ee719042c3825300f201dc0098e671cbe21b410a832504861d9c83d87a30bc21892129c0611042457c8399067039a075c3d08e630486399c3128253194a08e42f08321140d1d8e001801315491bfe2c281a308be16a42ca8e651cf235d405e8e73018a38441f987731ce21d8c37f477380f611349174763879e068c22f81c90a591bfe22f81a30b2a39e46ba80bd018a38442d48e650e5a130c72e868b21122b0473646cfa3be3842345d1f71cb918a623c85331ce916ee1b28e6c8b7304cc73545938c5234f43c9881e89bb18fc73944cf88a21914204ca7923bd0d1e2c98d98860b0fe485340658b52118403283df24e60c12032c34700ca06bc0d08d5b0787152c8c543478b52118463083d9060b0e0c46c863a831b27546e54125868e0d1453a40ab897a130481c406580ca06340558021244d02ae2d4806524e602ac092822285eb2a3458341c395120d24566419396462cfc26c8b54824b0dfc05b8297024a0c24619418d8b5249cc630891d09122e2429181c3044502ae03285a924e6088c09286a308c202ac2178b89255a148c26440ab85ea02dc032837f0b5249cc1118125244e008415482c503b200ac230863b0bfa02cc055830503260f0c0c68d81252d063612180b30cd212f4204909b03621b240c68e988787090c08380a31b023b3c77e8e9f08122eb47a04193860a090c17a80b700ca0dfc2d49273044604949138021055207640f1802b08c218ec2fe8c61016602ac1e181c30cd2124495684090362133c0c983f9213643e2204c243203a3a640c880a28787090c2d4922703b202cc05584bd252e34fc12282811b350c1617a80b700ca0dfc2d4927304460494913802105520b140e684b501560c140d484bd252e36046e48ced19720d8e40a91611df50c1617a80b700ca0dfc2d4927304460494913802105520b140ec81cd08c218ec2f084b518c20f8431e8305036204ec09b836309ba10247ad8efd07860442204c05d00f210240888f0d1e1e113c43444dd9caa391472c8e2d089e033c10643639dbe3b3c7138ee71daa3aec227805d06c5136e33484c8860b01942d4927304460494351830509221322182c19d00ca16a49398223244e00840f1802b08c218ec2fe8c6101562e24267830518123d24334818b83161b22182c19d0609133e01583fd038643e4334909b1fa6133a17ac0650b5249cc6308d5b05ea464a267c16f08530cd496344098e56442c11643c39ffe1c0457441938cd20c14364844903263d22182c1071e910bd605b806506fe16a49398223024a489c01082a9058a07640e684610c7617f42f084b518c2356c1f080b30156068c0d4851f0a4612f45c492970d8a0c14326924707fa099c22480a302e60bd41e1846b085232646938ccb081234c2235cbf906ca2ffa214cae90df61c04632874f0222223c65a43c399f6133c1e142f585ea11ac2148cfb099f33fc1228cf488d72fe45fa824517d910a60db9231007632ba182d0f90086426a17bcb2111f603b452042f593f627f426c8a02856f131c34042a9853e30ca0e1c1250d4613220dfc3611e8905466808ed88227044c76e84351ce5044e21b84311ce101962d4846100ca17f431d40e78f6a26c2032c5a908c2489c0f285f90c75010e032804302262fa4073813702622f746078be1142612e415b8c1281cf01940898a5d00862fa4331866b17fa039c17a819f08d6117c6058c0f0d061a242a28c130a662d7a073c04300ca044c5f48a5d01ce09fc30481c3181e2ff452e86670cd61b1434386892262359c829807d031e2fd45f6814317ba27840a882a9033e10b41748545038a499c5ff832908c6116c0b58c190bea301c5f285e3062628b2089c1bf10961a2434181bf12d20c3c0218d03025e329c0898c71142612e46da82b783460ada0dfc1130086198c33581bf027604cc62f8d15192a133c50984b905f234640d782b6837f06fc162804305ee04bc2a683051a290bde13f81bf00e6008474086630cd61b1430482f5244e431489841bf8226198c335860907fa1944230846b016e046c4a481408227010c331866b0d061a24334827f0272012c09a812b00e615346818d1512d20bcc0a884c9079606bc235404380ca039c34186870d1209fc31e8043058a0c3c4b48a5d0226012c039810707c205cc4258daf0a7e223c3a987a9102611e423d8db508961144226842f08d636ec6d590ef17120dfc316852307bd044e344868300860b144b4830f18e206cc2a688b71095010e0d9854d022606fc021812b05ee1a0c3448b2d12d2047c0a843058d061a1c7a784dc85ef06cc2a6884b171e046c15bc45f08d5010e0d9854d022606fc02180e70cc619ac34186870d1209fc30481410096041c0e98933056e09440c4832f05ee0bcc4b4884b1b5e35c466c8da50a7e0c4c53942f78366050402580730cd20bdc11186ff124a302404d42f79562305a15bc1d30cc619ac362827f0c1244c4136819714e2078493a865105e60c948fe41bf8366) (q (ReplayFast.packedGroup 6 0xfcc1b1411b82e20484708811b0b890486090817100ba06b473b86f1224e091493a8e6705e20b9e2278e72848b046c0b8412182e202dc60f8c1d007200ec7318e6f03b2087c10e86a105ce04841314171848a3974708832f02e239721b1c44f24910cbe73081a31cee067472f832f244e39ec22b871a865f39840d08e6d033a397c0f181e11cce0cc418981c105bf25c4372896c82e3384416f8e7b244e07640f08e631cce00e437886fb0e06319437a832f1cda05c42948592865f069c1b18ce302190b7e70887a3065e0b7c001800511890b7e19782df0de200446b142df80ba4372122c5c50216398405d8c1f183a050416c82d505be39b40928add244e252473d8e79048a39a432083650cae26322e2c0bb024a08722c9ce790f7639a2197c2c50166087493a822303b2399c73180790b8a164c1978e108b8b0b1410e8223017604940b885c48f7702cc8cb41b180ee23120b8c1711cf606c416285a9044506c670881b11cc600e441886f11cbe1bec0d48c651cee04441a7c4b91ce906c60b889bd1cf505c67088e6d0362397c0d48e770da20d3c734864102e2472c162877920aa449c6928e62869f38440d88e5f035239dc22b834f058a415473190e10f3b49d403c8e66869f39b473b86d108ae440c3d088230b0a414c42990e11cc505c61b28171069d0e161268284836306cc0848149036201dc05d86131c22307c60e879d005e07940ec81e10156398c1ef85ab21c240e422a83851ce11e7670887a30e37034c03b871a8ecf20843fc800712c51cc61f98e728d5b116473989c71ce1164e0d792db1ced0cbe0f081d90ac20084039859d07f639e42bf8e43065e24d21c2c4f319fa0e121b1c5a9096a00bc1afc46107bd0b260d58126848b031c10f828721324112107c0c9085907d62268373081d042e097810b1cee117c06281a303ea39e46ba80bc821739741b182c90b0a042c1af8e6d1cf61b442828e750972083c2c987f70489164e0858d671cce0d8c73d845706be39b436881f51cf21e842c984591ce639c431f8cf08b2707d473c8d75018a02f21b1c10b08c2049491342c99cf6115c085835f1cda1b4472e81f51cf239d425c8e730c7e164a122cd3d1ce5083e085835f0176049410e89c124ae04ec619410b9cca042c73d81f51cf2161c097813b1cea397473582cb042e1d9c3dd82c91ce5042e732820f1cd211840858e6703ea39e46ba80c5027639ac12280bc841f399473a81f51cf235d49578e77025e397425c901d048611840858d33126e399c736819d03ae0b341b18e5e83eb03141fe81f51cca3b0c4a441f583ea39b410783fd018a2c0c73a8e6f025e04ec72e82ef059a257c1f18e7286bf0314356807306be0ff473c46ad8042087c1af85c58b3a39e21afc13b1cd603140d08d75017a39cc2308e7b0c7e117c73b844b1cea1ab41f7853308f21f243fd85c515e215a42c290531c860ddc1fd804f0782308c1ed434b91ba04420fac3fd12a607d2164c63f15e109de1f083ed07b20ddc7374245834606840ce819f1cee39b472f8e5d06be0c4c1648ce306961e7487d82448217118406280811be239b405e842d0346067472e8e77059a338c122873102161bd483a90411cc604ec0ed8e6b125e39a41af8217069616141888639047218f41218276925f093480e424595d639d20fac0c51be2399c13d8e63039e2c0c039812f027639bc00e8023006639747358d33059639a41328213048a1d7c497875707ae07d461583911261254e1fe89531cca1674662495388b239c4739844b018a0ff40d08a031cf628b47348b0512a528b65258a2d1cdd292e0628b02945b39cc73a80611ce201ec08983e310d1280e8538461005202f24fdc05f059a22143be911d225a005410c48858022004c44248698c8a21a24f0c1d104292756162887c939b307c60e844d089e39c473b80ab24e5264e13881b300e2032a4bac4c31ced2596227897492c3140429744f5864a13d422f81af229a307c60e89611ce21cb427b9179098241242f8902492c3258419284f508be06bc8a68c1f183a39d402f8325010218840b98d3922562f6c00f802d0abe45a24b0c05f18c24754738802d1cea34e40b9862092a739bc2218d011cea25461f1899292971f243e290fb23d125261fe859d198a0f6249bc0c701791bfe03782c500ba018c73a814705ba39943fc8aad00f2000c7318e6708e2093431e828285e301e43be406f823e01bc4a48e73089a113c2288e711cee39ec37f927280df39cc099811f089a11447388e7b01060dfc939872d126e1a842d4806f05e125260a382dd1cca384408f82c5089639d460f8c1d028e0b8416b8e7307e2477c87586fb0b0a430410b49378896020c22784511cee39ec1bf83d700e22492131c26319990ba61748e64902b02d431c436786d606ea197c1e103b209940638027155e0d9c84c832f04da02f43acc46115bd1d562288e7a865f07840ec8265155e031c1b3909900ca2b7c1364125804e0764731893303c2008403983fd1cf207941fd857f1c8602f473780471cce073449b824303ea1d543ac87690e9e04940d0819d1cda205472f41259ce639d40f181e1005e398429f89cd0376152c28f81a9035e0f7c4ed832f1cda086c092493783b207840108e63126601cc1fe8e7903ca0fec2bf8e43126b0a047338e631cd2) (ReplayFast.packedGroup 6 0x1c74047915f0f4200b43278e770c2a161c73c927307b639c41fc8e7309d642a473746158da249bc2f086148c9f00b455145fb81be037422b84551cee39c45c592728a5f39ec2d58e6500c203742c2864f0cde1a7c30a87a30bc2161473d8e5f068201dc016801f0056457c8f087a1211e1d3c31586d11cee14bc22d8b7f0bf61b1c3018dcf047114be0668025023602f4297852d09d214c40e481591cc20d140dd461581ba0d042d58e6501be00ac30a464f8b0a39ec06e83410b56399407080df0056307c60e86810abe18562f58e670f4620a22f5c2411fde08ea2d5c117047916862d185ab0d01164e2d092008aff11742f58d4c86970f84299844f0f521ecc239842f06962e221b1cc611c220fc4299844f06c639e41fc8e6f244a1bec38287f10f52143c86c84e9085e2e221b1d1df08b2113c38287a908f218f431f859283cb017422783628243048460f8c1d015639dc0f28e751cf60784733807908a200bc010857f07b2491c1fe8e6f1c2201741b145e988a239c408986f70bc60dcc3e3457f9cf6399c03c80b508b20f2c2fd825d00e6384212ec53308a201741f886152319048601783df24e60d7c1ed844b08be39c473d8e7700f6097473281e103ca399c2fd85e302420ff41fc8e751c2239bc680853306e61f1c86c412183b2398c0f28e771cf215fc7088039024115fe73c8e7702160fec730854b0afe390c8e6425d80f6117c73b83e10896018412e8e790c7e17a4708810b12ca39822f4c5870d5909761f083fd07f239d47088e6f1a0214cc01d8fdc8433184c0e6802f0042307c60e85850ac217a4162829d141e1a8410d84bf0b5a399486982191c22430437d8e73244a34947378e630af20fe443b83d70e5a02d4222864f04b917a673985bb8ac21614309802f0056008408d8c1f183a16ec72e81271d260f5434f83cf1abe077c81c91a11cce398c73290d31c221d744f045bb88a215842c28613005e307c60e805f0b7639940f0859d0b561c3c7338e7900f218fc8af87f90f421f1431285e10bc639c422c8cef084e1244217886d08e916ee0e68027023616ec03c807b1cce39c40ed84591cc624dc708875d042916ee02f8451039a046c3be912d04320b341ad8e6c85d3017c03082e91cb9047602f85bb023a1bec8938c65022243c425a80110b4a026c73d411d823a019a2ddc05f0006001401c90f11cc643ec82985a91cf61696228877c853321d473a422580c2399c03c906483db1ecc0f6420b86ca428a0f6c3e10a7e075473b844f102622f423986451cf210bc73d8b890b2a13a493984b50a1d0756737853f03da0ff42dd8e111cf600ec32281d483db0dfc1f0853f183e307473c84010c9222f423d8451085e39ec8778e0b171207b42f085ef0bd228342798e631cce0134105835f0b4a167c0ef82970405082e0268649183e30742608dfd243e077c34082250532082c732824303ae1dda2ddc3e10a7e06cc230827107fa165454f8e11019639bc91287010e0a1d3c3d486f7010624942dd81ba8def39c4089844d08e507b6230827103da1e4c1fe8595153e39bc37b8081010644141328443022621623c9ce791aea1e4c736899312491e4e324853f06ca472c3bdd2870ef51bde0d982711c22032c49285bb00d51b6e2308621823624dc00e8d7521a639e227ac4b900c201ec227853f0236188438e8d4f19ae05cc3d9928d1cbd0d3e25a834b89d2143a036c06d0363042c730837f1ce201ec1bb8e6f1ce6110c089844d1cea14fc1f18473111a1bda036c45f021639848ea83d7096a130c73a8e5d00da39942d4859d1cf639e4739845100be14fc31f83ef129611e2036c06d1ce6042c73091d50b0a117c1eb84b5098639740d88e6d1052488473384f51cbd01b6739845f07ae130c72e84bd096a47542c2811b183e3074228844d1cf639c42cf8083036239b4492834b058a0d740368cf283630b341a5411b8362384408d83e11ce602cc73a904f07c639ba0d8c11b1ce604761f88e74823739d408d8e651ce604742278e77035e39b40d68e5d059a068c73081a919c61134738837f08a239ec29f8aff185e1ccc3dd87a90c7a11ec21790ef171218b4291835e823b39cc0d88e61023a39b40d581a7035e39746718e770a7239d425c810d0e661ea43d688130db6139208ece73023a0d3c0d88e610236399403091e10e9e1e4c72e81ad1cee14e44b2863d03761eee0598365050e39a23c9c11b1cca01841a7877d225a0b3410c801511890d3e08d8e6500ee397c0d281a7035239747368e77069e27ea1b1c77d048b449c91241b1823639940cf819d034206c472e411d8b0a39cc08d8e6501760914708810b1cc204741fe83fb1cf239bc73a85870a7e39ec3dd8e7302363994030836324e612d48f087f90f261f14239842f171213a4291850f1ced0d8e739811b1cca01840898fd6823b39cc08d8e6501760f641ee8c6106ee0e0425a8e71088601ec680811d1cba387c73681a7035e397c2818e7709d62d62122c585017639d43fb8e6f153e39e41b1800304891fde01d82448f7701e403d8e671ce21c6e2f7863a836339b472f8ce3059a06c22e2c2cd2081164e31c8e7a8a53421c8ef4363823639941fa91df224e43fa122c11b1cca018486e80771cbe06940d38244865f157c2f785ac848b1a2c736417184822b8c18889f48243)))) (q (q (ReplayFast.packedGroup 6 0x6c60908e79015a161c732858503620756499821e8363048473c80ad0b0a39cc2c38e651ace399c6ba810b1cc2046c65f83e107f639bc73a853f0bd2049622c80bc815b02b40928e690216398422f8e771ce614e40d88549139d06c622c8e711ce602d40908e79079a1ca48278e430886340425189a6824b02b422c8e7100f6042c730845f1cee39cc29c81211cf218fc22580b50c2609c432b89df109a0f34825904f1a0102b60908e791aea046c0d880ad1cca04940858e6103aa39b41b28e7308a2048473c864104e2184c7398657109e213431141d5824239e432082710c26042c730821d1ce6195c16c82e908a239ac427836b0c4506c649b8e68815b048473c810b1cc218847348641015a472c73687a30ee502b603081211cf235d407087790eea44b45ea82151fbe39c40e68e6306fe0134018406d8216398413e836b0b71004e009810b1cc201840908e790c9235d41f789651cee01b403883fb015a11442268e7b1ce224940ea8e6d24f61f32056c0612121004e03081211cf201ec05680131ce20dfc22c8e7507de22f43e4894b225a12d413482148243048473d83fd0362429a090ce7308a2184c2818e5d07fa0d9c0908e65044201e403d80771cce39c472f872d18c212d42c2888513f641b4736422187fa14a473984510a06397402f852f1cd2042c730871d0f66184c1b381211cca0ff43228539209610bc1108e710e5a0d3c5c442219ce6140c72e810b1cc213d473a412187fa39cc60f8c1d0b3a252466290d102420e0c1ee907104410d9e1fe8e730a5e39a40858e611cd60dac0368e770a720d9c3a886f5197514be5828e6f0216398473983fd1cea14fc1f1806d0a962662294c06d1ced140e739852f12ea14142948e69160a39bc085850307fa39d42a583e3133115fe22e89368a5f39d41fe872d1ce639c41fe85291cd22c1473784431a022542294c50302160ff40368e770a96113c0858e61026639ac1b581bb0e92220c44087f88a07042c730853f1ce91376734864908c2116473d8e71043e07640f08e6315da399a24ac3f30c7e019c38287a90c510446090861c815739d41f8845f183e307420983df096a130c0558e5d23be1bec6328221058a0442209c02f043d0d2e8298e63007239cc02e86f1224e087c6b389cd05e2399a08ec2c505ba047472e430586ee22f423c8e790c8a0c1473d42ed8e0a1bec632811b18c249cc25a834b1cee130c72e868b1cda256c08842b78ab2160211ec37706090396055821e81c3038472e80e5047a39941668e6d058a046c1ad423d81ca0b1411e42539ce6113c73b41eda1ea39b2087c5290219039607280e11cba112c06684591ce201ec46240e59ce603940f68e7700da384401680e507ae39d40878fff07e21c048ef41ed805a03941ec858507ae125425a80e11cba033460f8c1d089e447403b88851cbe399407185a081cb0f841298fff0e021b3c12987330f520f84012810b07f639847398e6f1cea14fc37b81ed1cd2039436d8754821f038472e80cd096a043a129c0e11cba033487841718ec62072072c0e11cba033401680250236307c60e89371ce6384487888c51ffe01dc00187011cbe019c07180e507c20fcc7fd8e788247117c22c8e7709d639c2070c0250236104c05e80e11cc233e41768e7b041e39a43228451056e39b42d58e6501ba397c03b84dd04a503861768e7b0f46037472f84dd024639c41768e7b082616ac732806100ee0334016802b23c2457c84787a101c220a43158e670bc205c226ec1231ce20bb473d84130b56399406e8e5f00ee037c01685850b0e49cc1ec8e7917162a7c1fe8e771cde39cc0f2c1e51c21038606e8e5f00ee104c2d58e6500c21c743d481231ce20bb473d80df005a03842c2861b24e60f645c583e11cee204c73940e18b56399403080dd1cbe01dc08d841322be1e848f0908f024639c41768e7b056e39b407080df019a00b460f8c1d103a20a41628e6706ba0c440ac84e915c617842f886250d0213742638e790b320f7a091c2ed1cf6115408d82b71cda16ac732806101ba397c03b80df019a140c0918b8b06ba39dc18887b71ea9140e1768e7b08aa100c08d8413056e39b42d58e6501ba397c07080cd005a0f7c2c2852f12c239da176c11b056e39b407080df005a307c60e857f05da1a041ad81230a050bb608d82b705da39b22bfc41301c2037c60f8c1d0b3e18ea297c06100ee20748f082c5211e0d741888f548a07157c1af42ed85da0d6a209c5ab1cca14bc73380dd1cbe038422f845908c239dc2818e711cf613ac2f18413138914be22c80dd1cbe01dc22585ab1cca01848f0908f08c203340158e71082609041888f550a5d104e738844b00ee018438e808f0efa449c2f08c11082613ac297c45f1ced104e225802d003e104c2088373085e39bc1df83e107f61b3a15bc52f08c214bc07080df183e30742cf802d0a5e185429780dd1cbe16ac732802d01be038415b85fb211e0d04066802b183e307473b857f1ce23d541898e670bd617b434084c706bd15fe72f857f09fa2b8a2bfc0610bc217bc7e68e66856f307c60e86151cee114c738835f0afe0ada30ac4c306bd17ee29780dd1cbe16ac732806100ee038406f8c1f183a47841738e771ce6113473884c30b3e49ca297ce7b0a5e046406e8e5f00ee16ac73280610bf6) (ReplayFast.packedGroup 6 0x2eaa110cbaf17462eea10cc6a105e5084e0d4852683db1a1480841e581da3fd425441e18d76075e344921a83ab0eb4258867b0f7d03c639180f0839b433c1c341b18bfe08dc1cf8a0c82e31a648c54125835e14b208ec603046a17e208dc41d14ed02ae807823a811f1a1c364406f8c1e2c42036c0d724950026227843309d6054c39f908f011e1c342068009011500563078448802701bc00a80131c2201b408d811d19f2113c0558e771cca1a2c0f6411d802604740658014823b01bc00a8013019204fa08dc06d00de39740098e11058a046c8448e64823739cc055c0131c22113c2288e771cf616a405540e1852a496a036c0e100da399408d806f1cba004c708805d21ba001401c88c51cc60b1482a411b80de39740098e11023601e403b80030022399c72f86f1064a1bec63290af21e101b6070806f1cba004c7089089058a01b403c8077103d01b673980131c2201743fc806c81c3004c708806f1cba39b407091f71cc9038607080131c22047401c90551cc504760098e1100ba4374070806f1cba39b408e8e65059a211a08ec79d01c30474732812502e239bc07080791cce078403d8e7124a2398c00882c500de39740098e1121e2421c6924171824a004400182c500de39740098e111ce60f9c6b18066824b01bc72e80131c220b14374412383b2098a08ec06f1cba39b400991f71c2102b629c851280df005405680c91cc201bc2618e731cea14fc0098e1107e2170408e89cf079e266208ece7300de39d42618e77039a12d40098e1100ba16141b18d491ce104562bc8856815b39d40098e11015a0fc473940ad80de130c73b8e750026384473480ad1cca20d43e48e73089e14cc2398479060a22f468086451cde39e47388e7b244a165417640ad80de307c60e811f097e131c387406f9ce639d4070811b024e01bc1628015016a004c7088c1f183a0fc40568e690192051c08e82e105ae3994875858502e102b608a8e7b0026384473a83f101c2046c093806f002a02d413880cb0392477c38287a9015a22f41828e791cde165493986f6822b39d409181151cd1048e0098e111cea0fc4070811b024e005405a80b1183e30740648e61028e14fc17082d70dfe43ac56e86fb043200c40198066822b004c70883f10236005405a82710196072426780ad8a6614b473b406d8df60a6200ace73022a004c708811b00da399c04080151cde00ec1f380ad249100560368e67010204540098e1100ba046c1bb80150efa02b603d81251ce100560368e670102046c05e81d5225a1164738807b002a0f6c2c281b0802b004c708805d022a02b473284591ce201ec81e90bf00da399c08d84b503ae39b41ad8359058a0c4419282131cbe0054091815883af004c708805d022a1164738807b0e3a1ecc22f8e771ce6118473d86d11a7a39d2036ce73022a01b40568e650026384402e811b00f2075c4148d550efa161485c87a1224e4894737837703aa31847e88e711cf6178c32286230462189c1a283551cd907560098e1107c220d20d8c115015a39940098e1100ba1d9a08ace7305ce39dc0568e650026384408a868b1cda11442268e7b1ce2020c492411581c2046c03781270986094a056ce7300da09c408d80ad1cf235d405e84dd0026384473c83f300da192413885a9079a044632b899c815b1674088859d02361184703406d80263844734806d1cf202b4732859d069502b608a8e630362399c73480ad221243040e6c6fb1ce6004c14c8e10836339cc734806d1cf2004c708811b229a0e1485d84590c7a39bc73880e780760f9c07341159cd202b408a80131a4a3842056ce7300da39e48cb8e7b0b0a02b46308e7108aa004c708811b03624534140828708be093431e8e771cc600e44fb8e74836301b473c91971cf616140568c611ce201ec0098e111cce06c4737837723aa39dc84c85f704ba39d20d8c5e308aa00ec1f3811306e60e5c6828569113d02b61f0806d1cf2465c73d83f91ce639bc0d8811b229a004c708803b1ce602b47328451044a019a0d8c45f08b239dc738807b07f239bc00981e482171d6c38140ad8b0a042a036c0131c2201b42c280ad0361042e009834b1c2102b60368d750236161c28a8e7a80db004c708811b00da3994056914d1cce442486086fb23be004c3988e1080db042c0368e7b1aea046c05e844b01c2117c1e88e731cee07340198ff7043616ea0e6c0131c221254739410b8026384408581b186963992090d039043d042e08d80ad229a399c88490c10df6004c708827700261b3a056c0130d5a3842036cd7502361452009c1b1002601b473180ad03aa3992056c1211cf202b473d86db1cd206c4739864900da398c0858e61039a1f3437a91cb1cda1f2489681cf13aa084a036c013024239e40568e7b0db639a40d88e730c9211848298e6500c207343e686f500da39740388c6107ba39c425a844d1295073600981211cf202b473d86db1cd206c4739864908c2088403883d88027048473c80ad1cf61b6c7348e730c9235d407085850b52399400987790efe44b43d48215039a073c731804d006208861bb837f1cde39c41f289b0802702b473d86db1cd2048473c85a91cca39cc324810b1cc201b472e8e750a7e004a0d8c0ad1cf611840908e791aea046c05e40ad824239e405685850b0e39940d890531cc5)) (q (ReplayFast.packedGroup 6 0x60c2538403010a10d42228ac681d7090c19c833d05be00742a681b30b7635b417d83350a3e0d5c84e85050a6212d407588b289c3408493f40eb8cca45cc58d8a3509c2196c0a6877101d63cb4719870119cd19963328a21150e03b40f2466585220d2432d849d01da408c51c465b9d6e3b4c7568e23252a0fc447587328b773f8447d8a4116622c84548814d0bd62f8c842452794d6499451442ff91fa2b5c5218b330b7607960a6817e8297140c28f854d03921474332401d866a090c0a5850305fe1d0c19a833d05be2afc2a2854d0a3a052c28182ff213a0ce40f2801d05f61d04369852714822cc417b865a8ccb02f42d2c88b110d0bfe55f85450a9a14740e4814b0a0602f436c86df1155007655f85450a9a14740e4814b066a0b7c19e909d03ca007408f814303920d6405e8aa9010200a46ba89491e6107960e48c23175204dc1ac80bd155202046ba92471e61007619a8359026e047c19e83390d8a1b049029035229a041c6f08b75003a34a4132414b8a9a151428e8505066a0b7c19e8abf213a12d419c86c50d82090c1ab82ff0cca18646b68137026204ec611814b03ca1dec75d8e271d623b7c03b805d252a43ec7ff85a50e023ba49128595153e3b6a3bdc6d9146223b40768ae483cb12d40f286d9060a0d0c7978fb91e0a392c94a80371ffe1c04033922507c23edc25e8a9f06ee17247fd83c100421e72182ca2711c203b455541e59d763b5418283450686053455a414ba13a052c3a081e511ae28845438a8501da196a0f2c3491e5e3ee47258f050daa4a547ff8701244a3edc54f873511f20794533411580b604520a5d09d1592238c5148acb01da3aec7588edf17ee052c6434665957e0d5c2a685450a0a4274332913f0e873f843698ad68ccb19943a183430dbe3cbc2f4c6d90bd11d0e33281b30e862ad451388e1029a3cbc794817f026e03b461191be8e871b4c1a288df1566053479746658cca2a4c3698a908ccb199409b8c230e820d2436982f71da91d065998a43164616ec32d46659e523eac1828349029a2cca17fc2df067a0ce419a824305f635b433287410e8605343bd88d7119e0bfc47d477b8ef61b7c17e88d28ef7233418188de8e871d0c3bd8a1f060629f23bdc6df05fa28ba3a1ca6b14520bfc7f04741866a2afc1ab82df067a4274797833905f635b43a142758ef609d2182c3050e8223f23a1c5e30da62a323a0c34911ad197e1f0806682ff05fc3a187410f0a1fa432f82ac8ebb163c54f465b9fea409a16fcc4f05be462a254c2f722b229021c6c34324fd0c161a2834311c10b7e19e833505be1a6c24887090a2e1dfa16fc33506720cf43ae83050d362e6c59d8bc508160b7c0768d5b226e1e8c6b682fb22b21e1c3c487e70fb20e3425484a709ae196c35887f521d216bc1318b34871b44dc1c687a10dae2c623d1c6d90dca2e0c3c980ed16761a6c8ac87870d621fd439a87e70b5e2cd42978bc28f432c541c68b0c8ef323bc26b88f2860b12445d48c230c321de418283bf08b20f3c54f475d8c320cd419e875c8f3b007c152475d8eba17346278b3a8efb12443be475d8f3a3a243ae83d88f3b313c6ad8b3a83cb2b4c0f28b1e8b431b1436085a105f11df63be84fa8f270bec6b6477f965e13223bec49119062cbc40d4779a23212445d48c230c321cec1d28305025a17248ea881a8eef0d148a8477581be0b223b9c6e117251d9e07c810300610d8e01d83628ec71a1c89a475d88322d923adc07925551d562fe925483eb10c40fa42e18cce0b820f0c60f03c115fe041857e8de742f437947518c0e110239fc17524811cc6303902a85d3061417446ff8bfe283237bc5fd253d1ba6244929a8db70cdc8fc46cf8bfa46a2356c6090e291a2e14e8a0e8a172d845b5850b16d119d628a85f2839702ec0e546659446200c52b421389ee084a327c057205d192e22984310a7242a45a790d88c5713dc7f846298bde2e32170c66f0cfa19d41704625820a308a311c7910ce2406a310c60f0cc117c630285f08c3b2194200421b82060ebc25841eb843607aa30ad00d250224642574603873a12b22fdc60f17d517b61c985ed201517c62ea86588bdb36343eb44a981da12a22f5c0ed02fd17a65de814d124d178e9038a68888f182c20c83a3088d1706184925d020240c22ddcb2301da23f22dcc6830d364ab434045ab87521efa202c4050cb116662ab88c68ae32e9c56e45658ce61aca297c55104c50efe2448c23095a01641bb83be872b01041ca8d9d011514a608d867b24d1149e5908503861635b227ac205041218248cc44dd8cca2362267c619061d131e7a98f6d059a3bd2251cd1713d512560d7849506b205842a68d6e892b38540cb42b78c961b22055c5590236182c15b8def03b60954055440d87524a821c7cdd71e0d0e1e1c3838f134d0f4656e83d6872f00ac0178fbb094a0f021c7c38f070e0e344cd4387a1920e3a1c2c05511d10e0e2ea90ce86cf0d0c1a48b1286c70fac1aad12912210d3e447908310cd0d2e0688720860b4acc6c142ed81ae05aa174c0d7033a05aa173c05101490b8656e83da85b31a2414b8aa70d010b5e2b2811a85ab2e1c197833a8533181c36442778d7231a2134c339052e0b02131c3930ad909766e1857084a70b5410d88f5254a46ac13142318106116c69042258a0e) (q (ReplayFast.packedGroup 6 0x102c171812b0266414c15ec203057a0a4c10e42e383b2087c20583fb03b2080c17182f304390b8e0ec83fb0816080c02688f520aa0b8c15e8ca9026a0ae41e4925d00fe01f40418d7508860d347418ef109de3bb2179c6a105260c24179451382e643da24bc6bb0d020e3e24c849700610c0645888bf060222ca101c04d0412155c101434d9bae0e3c73f84371e150af61a682bd0d8e37721a6c1d9069a082419c82bc8a0727ac4a08273131d0ea61bc83a92476109a278c4510c8a11e2277c177108113b681886c70af50866829812b04310e3639a838c830712446b6869b0a2e060c26444a98a9a068c2a244a796ea218c2c04453823a11745ef40cb8392032a21cc73f2406244a13ac36504e9104e22e9234881725242ce8412873702047f5436b80ee1fe21b4c4b925290d160d3832325710c5e7ac8e97048e3d92181c5090a0e2d9a17ec2cb1bc50bde8ea8fe8829f0dac0a742df80964ad207dc0fb12b10a46228886885170e6c8e742638cb21114061819283cb0e4c2f3826283271114845844083031b1c23485c70297096432c40eb8d8e16ca072c45d0e79007619e801d0516039407588f7003a0a2c16f80eb01ca079419c833502962bdc5af8181032603a41a24193976205348ac87810f121e543a2915106d240ca0c0cbb1029a03b490e87810f121e543a284ec82971b9407240eb81ca1b9416f801d067a0cd419c831701ca079412189c30d821b141488971117226bc0a684b5090203b43c9921d0f021e243f487950e8a1f6427884ef0eee06042538453086a010404685130fe21c1a072c01d130a0b7c4c1851d01ca1b04362833506720c5c148801d173503960f2828b003a0cf419c8335048603ac20580ed204e1f443ed87e90e8e052c0728fe082970534819853b1f9d03ae37081e5003a0cf419a84d701d61a6c6b686b105f6064c0a58ac50bb22b4a0c9c7790bb223e20a5c14d0296487429a84390f0103ae24d81e50516007416f833d0672090c7f088fb149205340c985471f9e1fac3f787850e8e12a42f582fb036603aa0c9c28b04863f840f2833d11f6053424d833905ee147c8a8801d066a2a340c940e58a061e4c47180e50a4e368c81341e5803a0ce40f28a3f0672079400e8a5a85231864281869b17520c0c93b83f923a9079600e82df06720cf419a81e505fa0a4437288d085230ce419e833505be079417e801d05221b94515429186720cf419a82df03ca0bf400e814d05210e366ad87f50b410bf651c88cf029a28a20f2c01d05be0ce40f2894f14be0bf451c43038d36122418141e583ca356c00e82df06720c5c19a87f50b4229642d28a3b14560e3452a45a58dca28e45198a3509ae41822d0c69b09122ea439d92a3077e0e84907438d949a120427787ef0f360e342818a248a8f456c5aa451f8f2e1e643ea87450fda409c2f585351f9d0c5e18b851d803a462a276c77722722f221a2cc2317310c5e00e83058e6a2cea181c73b2546132217ec50914850a463728a5481d7047c0a080eb005603641e78b3c851700748c441f394da2b6a0f2c01d067244ca0bfc75703e5039607488e3145203b46118ac8803b0cf419c801d02fe039436f80e91846461436c8ba101da249a072c0e5003a07941a1829102fe0b7c19e83390516343c17e82ad0f021e542f4927e85171b7c00e40e5803a03940bf86d90dbe2b0a0bfc0e5003a0b7c19e8339066a13b41458a7f1ada0bec55a88e1144e0534181915902fe1e242f28546860703a4611830482ff1414513828f11c22ad40a68d6d05f645640bf87810f2a0da418b428b89da007416f833d067207944ac82911ada0bec46089cb029a48dc3cb8785055a48740748c23136d0796276833512f1039619c833d05be007414584ed0a9a06cc2d280e50e6a151428283350a3e0d641a281e5060614740e480bc83cb06cc35184890dd2308c074812907a6168414f88431146079442e434586b20bec554859d0b522b7a072c50301ca0a2c16f833d232a05348de40e581ca0d142a683351846425c09b8aa8868b151428f9043066a196c1ac90430d8e169432c8a9f0a9a072428181b301ca0cd416f833d0a8a147c84e863d0516007419c8243155204ec3558345060602f2355cf2d1e5638cc2dd8f248cb70ce4281854d03660b7c19e851f0b4a0a2c00e922b0db20c0a2ddd0092449039636086c501ca1512181c8431156226c451885d0606052a2d2c50316a10a2e281828a89db1b6400e428b866a44fc00e40eb823e0504931804b020d007614585a50b761b0407584ed05161aac00e44ed89da2ea437488870cb637da145c6c1066a03ac2dd85a505160cf416f84ed184603a45d486e904860ab43c087950e861d7447d8b31110e1d023aec2ad0f121d1436988fd166640cc0d9854c85170a2c146828f1c0229aa3a0cb55029a4544546865b9c020ddc14f45a581d613b42d280eb09da2d44611865b0ccb04a42a6465b8cde2ea424486c70992147c28e875d0bc748ac32c45bb867203ac88384ed98460bfe38c8d6c81d703ac2a241838262151a0a5c14d243a40542f540eb8a0a0b7c19e8339066a15340d9814b01d60bfc17d8d6d0bc503ae19a814b0a9a06cc28282df067a0ce436382430da616ec6b682fb026e04c409d80eb11c628a45658ac90a4e03b424087810f121fa43a287d909da) (ReplayFast.packedGroup 6 0x70e41492c303850ca65c681a786520d6c19481a72009210e63088610be5210668f86508f13133448546cf98c21e2401786ce82ff05fc37e4831a0860f72249d17f178100267808f2701a6002220fc493083d20a657c8b3f06862ae2367c5630d9d20965a586d917a51eee0d087ba904729441334555a36615523bec5170ef908a642d822910f5208630084488c871ae432147899fa231843c4481f96b613f240ec421168d088632482208a171aec35f86b900324a942854407880e279a401c87907db200c1f683f507d20fbc726481b924a19520a8cc611fa23042089c11302a23b5a1eac3d50179200e1f6880307d60f8c72b48039ca20fc47e146ad805a0f021f6c6ad07da0f941f38e5a87db39541f68fca8ff7117c2a447f794c2006485e905923851fd63968d1f18211fbe2fe86508217042c6a146c18e5a165460846ad9f8a3f041f98e4e8adf1b042b742cb8d5a0b2c91c8f0285970b2c1638f048d5b325c7c8427d84fa47c4378450b8892443a181c24d17190896356850b06062dba110c2250441101e4d48407139108865d28bc70a1a0882112cba3044a08823f6c6bb03d91fa625685450952411a0afc15f00610b0619c82c11bce07f462882bb02021fa2307c08100fa02c4143826a858307f430782c10fda19f47a547ed83fa379c16082690cfa454a0b6c609010205b23f5c35700311f0607f833523da1f043b343b59d0e29141da8a108f830a84119900508520bb226ac4d50f811fa61d182968fb7156c10084a4881b175420647d784661e6a3eac2970575168e7ec85a28a771aec29d47d187b61a3e1c084ac80df0cf40374397804e0e5a056c44f015912962ad84a4882f0cd420b455b8ab61a3a3bac2e50ee91ce619287388f9f017c4a541b1810206c21cbc021072d1f362ff893e8f37371c6e844d38f36136426989068f273f047d186451f8d1e163c28427017631ec3c947bb828a1eec16444b7896e0b423e3c1350a991eee0a380d50289180e25786030ecd00267d48fa71f5a3c9c0048ea28f6f05943db84ff0cfe3a823dbc1650a011e8e50a84fe873f0e7c3df45ada1de13ec33885ac8f432a644c846a981da1aa2374c785187d023e307808e88af155c34f84890dd22ea41d284568f2b1d9c61147778db22d9a379c6f325491d1e19e81ec8d1f0e8c5ca4631a28a066a2dbc55706ee2e4214cc3b3172909de2db8795139d097e347877684b7123c3b384ae83031814342874721f2060412d845d2432433c12c827684b711147cd825f053106063a38685119611a4318818107460a6412d8aa68ef31de400c479d8c5e1cf23cdc90d12111e662ae8766839702d40e5425b8c0a1af457d8359078a111412d909a8bc735d42d786090bc51e5626c89b28f2742d422d87848f1348fc2fb478589162d0406b85008eff02cc83b477b8bfa18b4328477980d21bca3bbc9ad09a626ba1a9c35301791d76361865884c7181c13143a1876a12bc25683a10ecd0ed6246848f0ece0ed425947578a5a06a4280438588820e1422247478c0e19423a2cf15095d1d0e6ba85af0c0e16ca3a0c4050a991cee06b816e8dc3072469645ad8cf616b2363c335245918ce3198b6c8d831b4c8be46ad8a1614242868b628c671b4c36f8b12832f02840cb43678c6602f20f9c1f3150207cc1b38ac483e707cc1a18a6d15351aae24784ae886b10d4355843308623a92355cfaf086e3a9a21acea91f6610d47d84265850e09920ebc60f03ad1a8e23f86930aa2374a32dc40718b90ede2fe88e5063e4a9a055c685076e19c405543b7883a156453b823724d217ac807831f076e0e8c59345eba4d2059c606841d0bfa0c9426e85f7124a131e0498444882f08d449d811c8237046c19292688237180420e811b0bee157c473438f981a43b433d841681572c3c2ac8643071e02aa20bc41d02362bbc27f438f82360edc11b831b092d09fe1c79253006109b603e8de10062123c1d084ac81c32094668406f8c12028413685a304fe328c0cc82bd00de105c22d8415098e1ab40708a14898f00ac11991fa85fb131c17e8ef31ded17a6303808e8bcf1ac42f2c671095d170686086fb00cd16f606985a989d2054a2d2d1af0559168e19e80a10c1e09ba2d0c5df0bb6151e34c86b28a7718240eb45358d020c9c94945278c160ecc82e44f38bae1ac2276c6711801115e34286bd179645b21a6c04b00e50c26481894e85530aa46de42f385e605e40bb8ec085e7004c0ba8e90857b01fc8a342a99c3605ec0ba8e8484a7094c5bc90cb13ad094e4f585bd133d086622c92ad0e59080e228845708aa3f220e9c3c1077a182c7174117809a07640e9821900e6087405880b520a61a8420585a304060ddc14f803107ae045c129834d20a20aa2101c6a10162013410182bd052604ac15c82f30b82414456e42bd861213b48fa42b38c0e195210cc40b0431087e279845b152908660ec821f057a0fec0ec804d040603dc10c80b721c5086602682bd03b20fec10180f721c60af409c81d907f6080c1598c3920aa0d6410c451f866a0ca228ec7cf0b150af60ec82bd043d0b8e2eb85d516a10af60ec821d057a07641fd840b040623d4171810905e50236226843308e645c404644ef86922b4a1a6d07124190af602682bd00e237ac5388b50857b0fec0ec804d05790b8e1fd81d9009a))))) (q (q (q (ReplayFast.packedGroup 6 0x3e1c7c5844f037a08ac25a835d0f4a2a7402e8001001e38fc0638f7d07463e14219808d081e090c12582470bc23d4c5c68f7a8747017471f80710e590d760de8f870df61f14239843708663e0c7c2872d07f64a1471f422b9f1601d47c3844f037a0e8c3fc822b0f8a13a4239842f08660d721d1c1b3037a017471f80710a9622420decf87016a35446a983e11f120fc41f183ef1c7e3e0c7c680c7017e03141bb823d1efa3a7479e83d71f1e191429f84b5092a3e2c0de8ffb074612fc02f8ef8892b3e1c7c483f11c7e031c7be83ef1f1a0f8c7c1823d1f1e11441f080b506ee0f5c25a80c51e7a14fc05f8e9d00ea19140598afd1df2017c825831910d610cc23acecb076306647c241bd9f0e3e241f18f8307e238fc027837701620a7c67980c51e7a14fc2a581bd03863e021d1cf87089e01d4825822b085e10cc274835d97123e1218cc17b14c6479a0dec0b3016233cc14f835c833305cc0bb8f2301ae0c620cbcd7f20b6090c1238f530c523dea0afc9f31f0105766458c890d9104f64918a64801335a4004406f8d0a0cf4050806f1946065c06b86211d661fb446791ef0176142a037c33d0d0a190c050833d0c1a06f45848e1d088a36dc1d18475033201bc0fc813d02ba057c8c1845d07623f643e18a9680df01bc2d144759c3a0e8c3068db701ea129423a85d3152d11d63068e1d074636dc07a813d0b45057e442844702bd10ae0b384dc884f247c1b34421852a069a1d4c59720a50cfe8939284867708f432c430589ee496215cd0c709290ade31f8474856b1d2c85f874d21f6034c94a8153096a09fe274852484b3231c4f841ff8d7a42cc3f541fb8eee2c2a0b1c16306090736451869682c7122c2a281c1208d03763fe84250c0a439a06dc64d049a48ea064c0830c0a45ec064842b084a02d405d888681930f1435d860522f603ac0418685039a427c27c82b90192232c2ab805b22d2415406d862d20fa0cec71d919f0361036e213845d0b59032606482b9039a13e4075909f0d7618148bd80830d0a037458e816102b6080468d813d2422109c2ac86ff238a17d402d901d126e0adc70780da827b07fc0fc803081bb0ae407586bb0c0a037412c88712315037606482b9039a1aec06e909b0c0a45ec09e91c502c504f6302917b03f62cbc0b48c7b027907ee37f8163a422109a09ecbb91a361a1490883a9056e407415a814081bb032415c81cd01d6427c302917b0106467c0b2820116ea285421085590dfe24dc62c805b203a036e2ac80830d0a18740a38dfd099d032615c81cd01d6427c302917b01062064064919f17e608040189233142a076c42d40c98572073427c80eb213e020c2698adf08ba382c31d92330e52096468d881903f6137413f80db02c6037419f80bd056a032409e41fb84b207ec5f3833e89a71aec5e742b98c0a468a0e6c60522f60ae456f81cd08ba320c213877b24e513162698858857347ac35d8685056d073635d84f7043e07343028bcf0ca2382c12c8629010603ac22d903706f2016c15c909b0a910ae612c82d905720804140920b098a1dfa2cdccf30661152612c845b01d6181429690ab06fa16e454b42bd89ee0af42a440eb8c0a1944705845d206e1cf4041868501d61eaa1bec33f21560cc210ac2230b361c3a0e7c1cf06fa085246fc6990b921ac2398c7312315236646c8a9691bb12f47fd48d98d062364302866117ad2366102902d17ad235e26084bd03bd234e2ca8d1e91a3113421890d88ff70c8c66f479981660a1a372d03f23611ab6372899087a31fec1e8467b8dc627b22aec97b0db226822adc01f0d5912c687284b0845308a445442f385e63c5c1798d731d71149e25683a50ecd12968ff803103fe12921dcc67b0772123a0eac6050baa48cc0ea92090f310a66293855d0531149e2ad87670a4d19d622c8674919f182c50d48cda36640348dc48c9a36646dc48b48878bfa221a463ca0b01da23223c2cc750f0922fe45f88c593da1b644c648bf8daa22e6371899089af132c26b899691471b9418445098a1227023dec47f099a1ef217bc56305ed227e7f984ac9137357c411488d84664aa215ec0c90579222e02783c0910f246c328483d8c021ae419b91d1107909fe58e827e910b466c824466d8cda459a41ec41d1b611e7601791808e2b1c5436d4739846a069a38ac2370f3518c63d2883c882f0e9c3f4411b883a047420b867b02350ebe1d784b28ac31e7438a44f389d22e22055cb0f0155107e341841e83d715840f544ed89da13ca2f5c31f0e7114d6647863084db014413640ab8d7202aa1c7d1490a6909fe27f827e823717ac08d838e8aeb370c2ba486d827212ca3f4cc6d0fd1032e03880ca8843108450a44ff80fe020c27f479d80a221b22ffc5590bfe17e43ce923a90f321e42a648438706210a3c2c6e9187e31b41bc878483d70a740f547ed867a1fb2158c0ed05624992441cd7b112921ee32a88798382072448d48758466208a436c241104521a680e91a4810f2dec0438a0a84cb020403e80b104c921760598da690b731847e885f68d83077c57045cb8b961b021cfc1fb073d0abe12f89d1055e26fa1cfcbf3073d216648a890b0996243a3b9c7731701215e22f861c909f478c051484d810602c40c94847a1ae293c27e48299052446a26ec03108461372414c67b2425) (ReplayFast.packedGroup 6 0x3e3c15c815e800300047c440079efa3cf48eb8f808003037c71f80bf1d3a031c7be8003041e3cf40de8f87016614fc01f817302ee06647918f85021e4ae4226808d06220c9c000800720de3dea01fc0df1c7e07741bb803e83bb3e1c1078f3d111e1d2c88a853f01be38fc05f8e9d018e3df4478808b03ba10cc1bc8f84845f1dd477c403f817e3a7400186730cfe02c46a88d53007e00f47a98ecb01b2487a06fc20f00c6037c0a2419982f606620a3d2451e45037e031820f028e000c03580b301be049c149829d0536083c79e8ebf1f1208bc0b988630dd22c92117c8c31f0d083e1078f83016202d46948f7d01662f4474e80c51c7e000c339867f037a3e1c6a88d53250a1bec3b4822f085e10cc7c28379060a30dc79185e103ba20440bc8ecb01b20164018864f03ce3d4c6648f7a83bb000c05882430496091c7a98f7b03ba016c6798238841f02c405a8d291efa02cc5e88e9d018a38fc00186730cfe06f47c38d511aa610dc1078f23150635fc0bc824304963b2c7a980d900ae193c43983710ad2407a107c0b3016a2f4474e8f87086e02c46948f7d018a38fc0de810f1afd07ce274820e821f000c33e86730cfe3544121824705c901ae0018f87096a01ac7c1810f1c7e489437d87010e0a31943d2874f0f52130c7c48ef9252a3c8c8f380e31d9607cc79e829f85d213a427b820fa1523e120f9c53f037223440b990f71f09043e0358f83096a000c0de8f870166031c05f80c51efa3a7479e8075086e130c7c48ef90a7e017c18c82911d963e3c025810f0e161c3487d87e30e9e4a5426f81b91e46126c0b98b2b2249043e00186731f0e354444e8af302e605dc12182471e463dec2f590b080d712d47c3806b08a211347c78f85047a130c7c48ef9041e0bbc0878f8106ee000c0de80b1009e0fec67981f2821f3e34001867d0ce619fc0de8f87016a02cc0588d511c7e0a7c79e8bd11a523a747be80350c92043c93080d30486091c79182e5871e3dea14fce3f1f0e14fc14486fb0e0231943a791d9252a06e406685131e450a2671f81bd23bd083e7c384c31df23e2425a81bd051238fc10782e51e7a1ccc29f87ad019746cc272406b9f1201ac0658289800602c4027837719e60a7c82b40cb80d6000c71f828901963be2144cf87041e3cf429f82e50e6643ec3d4874d0512430a172c4b505ca000a107c4b5000606f405a80b317a23a7494286fb18ca083c77c82e5a52a3c8c19190d6841f000c065c2e510f901ae7c0806b1d3a032c79e80c5041e38fa065cf811f120c4c71f80c71efa0d940358e9d037a3e1c29f807521462204065887e862701ac74e820f80ea07d60de805d006a25ca035cf87017e030c0608e3f1efa3cf41b2806b1f11044629f928280073e1c00181f51d3a083c7c18313067e04421aec365250d0cfe6a88d5308a211347c78f85097a130421e8e0c82230c4c0fa8e9d041e3e0c02a8f89022238fc0608f3d1f0e14fc0618f7d000606f46a88d53067e019c23887050c7a191432487a91f1e3e3423988e7085e0dec1a3433f800a0c4c25a81111c7e000c0de84c3021e3be2189c20f1f06044471f81f51d3a3e1c0618f7d000606f405a837715460f5c2c283f91f1a19248ef87030f3e46cc2e1420f9f12044471f81f51d3a030479e8f870a7e030c7be8003037a0e2491187010e0a1d3c3d484f111a23e3c7c2837f03760d947c0887d219a1cb45518595080107d61898f83041e02c405a800307623cf46948f7d022238fc7c481bd1f0e4a146bf86fb0e0a090c12582470f4a1ea47a98f7b10be2e347c785e10bde07d47c24313841e02c405a800307623cf46948f7d022238fc117cf89037a3e1c9428d7f0e0a090c12582470f523d4c7bd885f00b642dc5c68f8f0af217bc1ae821f889a3e12107c0b1016a000c1d88f3d1a523df40888e3f006a3e240de8f87085e10cc21b8f851f0649c42f0820f1f1e114432292850df61ec431386d708e1083e21780031f0e10cc7c284371f060de41828f2324e21784947821f016202d41d88f3d1a523df40888e3f037a083c7bd824706260cfc117431386220c4c4238f808763044471f80351f12000c0de8f870a7e019c37e87010e0a44543a787a91c6e3c8c23a8f83076210bc219840e876306f47c380b320c6022c2398ecb089a0ec223ac1111c7e3e2401a81bd00ce1c143d486fd222a3e1c29f8003016610dc44e88d120c611d20ccc1991d9504467c48003037a3e1c05980bf018a3a7479e853f02223e0c21b84a502e605ec0bb8ecb1e46066417684bf9f0a13a422686312151129605f8e9d1f0e04447c18f89018a241479e4111818e3df400181bd1f0e02d46a88d5306ee0fec8ea83d711ba12f47c6859f0c92044224ac2ed1e45103e9488f84856f114415b40039f0e3e2c00183a38a663e221aec1bd1f0e3e34942864919ed0cfe19f876c845704a477c420f885e10dc20983791f05000e7c38f8b089e003c74e80bf01863df41078e3f1f0e06f402e87c90f8a449c54e800300cd083e0de8f8708f213c445e863d1f1e3e342ca8814801f3e1c7c5844f037a01d40078ef900be1fe438e87c50f6611cc21784331f0a2e24274850f09723e22007cf871f16113c0de80b50162003c79e80c5041e38fc7be803500ce3f7438284370f523e0c27888bd1f1e08f47c6400f80ea)) (q (ReplayFast.packedGroup 6 0x3be41f584b903f5025e0378f830e5a3e1404b8e3f07d60894274864b1f0d025e0378f8302563be47c384b907c607ea037c05900fa35446a9883306ee0ef421780971e4601bc056802b019a036406a8ef901ea155c8b591570d3213447c440f586ee31841ed83d923aa21840a88f85096a112c7c5929509d61cac85f91b502b2104418882411bd902b6056805910660ddc1de860b0002218c3ed91b3058228f460a85c90b8e140c1418f7c815b01641bb83bd1066009c04080251aea2c3c7ed8f7b10c63e342e482c1187246cc114406f80fa01641bb83bd1066347407a807d00b220cc1bb83bd000200c4039806f015a0e5c11e8f8f1f12057c000828082bf38fc7a9842f1efa349438287a910be3e1a056cf89000204547c6904f1c7e0fd44ca899909b2135c35a899e812f000403e805910660ddc1de860b00fe035c5f9808d012e02b42538b2f04021cba056c07d00b220cc1bb83bd0c1635446a9818a812f413c0a2408d830a445a03ec0e909363e1c7c48097015a3be408781991c7e02341bb807d020a03fc0a28a47120206cc07184df0fbe1dc46328701252a4a14574913d02f9038e25a84b907ae117c7c5407d811a0ddc2558f87033238fc7c48097015a3be40878d511aa614fc2998f3d1f16117c8ea83d7200212d40718f23252a3ffc380928515d23a747a9807d11ae1e52071c05900fe061406b8b01216102360cc8e3f1f0e3e2404b80ad1df2043c24d8f8318da489437d8c65011a14fc0af8f3d096a038a046d2250e0a1ea4380877109be234425a808c8333025c0bbc0010699043e00083e307e23e0c71f805900e502b67c48f87015a0fc40958e3e815b3e247c3809702ee3e2c29980ff0256043c71f80ad0e5905de57e8c6d2005043e7c28f8b17de2da48bb924e815b3e247c383f1093612d42618f8b0a66137c09487df0fc63cf43f8874d015a1b640dd40e3a52a0ba479140979f123e1c04b80e3021e3e0c63683fd1c7e489438287a902be23447c29273171216542178f8f08a243620afc53f0a663cf47c5845f1fcd043e1fc809681c7025c06fc3f91751025e1f08f891f0e126c00080ff012e247435a82e71d3a037c3b88701250a38fc1fd813518da3cf429f80e281bf12d427140978d6e03fc7c68d750002025c14c9229075a07541738b89236610d43b9409781fe3e346ba8f891f0e025c7c1840118da04d479e853f01be0f243b380e30f2219c40838b8705aa180419784490a4a3fcc8868f8b04423df2083c44308de44ea071cb49171210d48d98b8081bf49cc2d88f85140a10c44d2409781fe3e341f08f8700020e9c255839d176a0fec74e8e3f250a1c143d4809724e60d7c7c28f8f08660ada04bc3e11c7e4a1438087711aea180c7c4849b1aa2354c1e6868b012e3e2c29986a709cd025e8aa8492811b1cb47c2407987ce00ec912843106e6401c37e40718496220a035d2951e4500fe968808a801f11442278f8f255e3e2a003c4370729000e56c872f02d1000601f8e9d017e38fc02e80c31efa00047c5800f1e7a3e1c29c8007089e000c0de80b300e23dec035824323be09d437d8f810ff60dac791407180ba113c41a82f080d700fc74e80bf1c7e01740618f7d00023e2c0078f3d1f0e14e422780030cfa19cc33f8d5103ce08e41c783211e463e0403b820a807f00047c5800f1e7a3e1c29c844f037a00fc23987cb0e9e06e40358ecb001e3cf400380b302e605dc24a403f9f0e10dc01f8f8280d73e1c0008f8b001e3cf429c844f037a00f40bd80511f0600fc290808a807f001c7c380b5085e10cc39e8f84801f02cc05a8bd11d3a01d4062800f1c7d001e00080030cfe13f400381731f0e00047c5844f000602cc071834502d23e041938f7b007e3a7405f80c3018238fc7be8f3d0eb614e41ae403f8006001c0b980e3016605a41938f7b00f2003c71f80c5007e3cf2007cf8700023e2c22781f4800f3e1c0008f8b0746001c74e8001001d014621b8521113900fe0008f8b1f0e14e400740079f0e00047c580c11e7a14e405f81b90e9a449c1444001800606f47c3806b041e3cf40008f83000e38fc911803b0df61bf438080af222a1d3c0468f23007e22740db81b91d3a14c4061885d1efa13a41b281531f02034c117403f80d62c940388e9d041e3cf40468f2302ea3b2c028800301b200047c18007037a38fc91186fb0f4a00fc7c380b109d242a47c2837f052e31b46f0408d80023e0c0de80071c7e488c37d87a5007e000c7c380b301c605ac87b81f280e300047c181bd041e001c71f92230df61e9401f8f3d00063e1c059817703323c8c7c280e302d613a48544007807e00041078f3d000602cc05f8e9d000e05dc0bd8f231d96038c595816b009631b4083400780023e0c7c380bf1d3a00fc001806b113a1c1c05780070eea0d145928ef90b7a3c8a003c0c7007e083c0de8071000d00fe0008f83041e3cf40de8f8702e600fc0468f2302e600047c1800300d6083c79e81bd1f0e38fc911803b15061bec38081b71d3a02bc3a780c303723df4298836510ba3e04274877502a6034c77c408d82e600047c180030cfa19cc33f81bd1f0e35440468e3f00ba488c54191271d3a025404b838f1d6a3dec7c2844d05e102360b980011f06083c79e81bd1f0e00fe06380bf1efa3a7421b889d0e1a1c443a787a9105a) (q (ReplayFast.packedGroup 6 0x41aa06ac09706ee000403d882f1c7d01ee0078ecb007a4a1453d842f17120c14274807b1e4502b671f8f531b0a3df204bc3e10002413c046407580ea003c76580cf19ad01ee0078ecb02f2034437d80af02a501460008051105e3e1c028837700f61cb47c280971c7e003c76580370a6202b47f288270f9102b60288f8706ee01ec5b9807d9f1e000431e864500f9025e2178433077a015474e407b9f0e38fc0078ecb006e14c400083e107f2019c7c686fb0e021c146ba8c650e9e1ea403d8713010f35d400084790c7e14547c7407b9f1214c40078ecb00f63e2c2a59243033e3be203dc00f1d96068c0d48f3d1e4605d40dc406b80f611342188fd680a315340e0800f00a2050c0e2806b1f063e1c7c483e3001e3b2c250872d1f0a10c40838b5680d707140288ef91f063e1c7c4800f1d9612841fe8f8d0d6e46cc5cb84b91f16117c0358647173d01ae48587430bc62d240438e9c80a3153409780359f063e1c29880011c7e489438287a911a23e1404184590859003e028800f0cca3be2007cf87021a38fc00780d71e4600d47c18d511aa605f491284510df63e3c6328ae7096a4a52007c0351f063e24000800f07c20fac1a68e3e801f003c2a68050801f00d47c18149000235446a9806b1f16068c7c38097026a38fc007817d1d3a114451e82e71f1e075c130839b031e227c136406b815a3c8c7c480510a6212e41b487331ffe1eb438084df093603d40a480011aa64a1474e8a3d00d60b9a056c0351f0602b47c580d5026a38fc7c3844f02f90356056854b00a102b602f80351f0605240d490f705da3e14274807b1f0e11345a2406b83ae378201acf8902920144298837701aa00d471f83fb026a02b4095849b1df2038c7c3854b021e137c0fd87df157e145c63282ed00d500d67c381591d3a00d406a837700b23e240a480510a620fc494287050f52003c21784331f0a020c22c91a7171243bc0af84710c7a06247c7863f1f1a0fe454f80ad10ee0f5c22b877c831314c4000823d1f1a22f47be87990179057e000844f08a23e2c7c785170a360d9c1ef400f9f120fc494287050f521c043a786fd222a0524028853108e6113c228844d1f163e3c7c290f70106065c7918f7d1c6e003c79e41599f123e1c0868e3f07e2348c0af410d8f8e014206ac3771f12052402885310002033406a8ef903123a741738f8702b2038c08687330f52057c8278e3e82bf05247c3800105ce3e24028853107e2057a0acc3e107f6056471f418981aa3be406b8f2300ee017c1bb8d511aa606241f083fb1c7e3e1c94286fb18ca4a5425a8ae712de3e3a0c4c0d51df2035c79180cd1f12014429880e3021a43ec7ff874d0e0238dc79e81351c7e4a141f88f86830b35446a9826082fb05240288531012e489441d90d882bf10bc21e821f08e50526028854d038a0142046cf871c7e0fc47c4406f83420512028cf871f12057c29f8f3d025201447c1806f011a35d40bb408d9df201bc7c380511f06057c7c4853f1e7a05f40a48f8b08be023425a915482fb0f84228844d08ca119c0078f8f1f0a3df41fd8e3f23be1bf438191150dea065c13c85111d39057e0288f8300de0fe435b91b313a102360009221011a3c8a0acc42f087a3e1422688d482933e247c3814902e6056477c812b1c7e057c4618f3c82bf08ac0acc14902e63e1c2278f890a6601bc1f084b902fa38fc0ac8c6502be043479e800506a905f60288f8307f601ba0a4cf87089e3e24299806f02923cf40948ef902be03d40acc3e102b105de1fc8f8c82bf12e463287f106d2143c79184e905d1056637d91de829301447c1806f029206cc1fd814482933e1c2278f890a6601447c1806f07c200040958e3f00ba348c239842f176a3a7403a8d77250901f61438f7c80a33e247c3806f07c201f47c58533089e052479e80511df204ac71f922506c61c140b987a9012e4362028c44f0a6612e40288f2301a60da4437873302e61ea404b847280a3014404b87cf08e501460b9818900a23a720a4cf8700fa3e2c2278f890a6604a477c84b902923c8c17484e90a1e04d43f982451c7d052603e8f8b1f123e1c0948ef906d23ffc380922501eb04d471f407d80fa3cf409a807d1e7a04a477c8f871c7e489437d8c650f4a0a7c7919295096a036203ec07d1df206b422f8a6e80fb3e1c7c4853f00de0f840ac809700fa3c8c06b81a921ee12fc0b5407d9f0e056404b806f01ea38fc7c4853f07c201f40a484b5252a1ccc3d487ad07fa0f3c23d84e504ee3e320a4c15f1f0e3e2429f8e371d3a05240dd8159012e01bc07a8e3f02120f8403e817d0f9211cc228844d07fa3e3c7c290c724e6097c17781771bd62ada0bec15902be3e1c7c4853f1c6e3a740a481bb01ea38fc03790fb0c6a117c1fe812502ef3e3400082e707123e041a183651efa443451b8ad11ea64a84196856b15e9057e7c38159012e01bc07a8e3f1f1214fc1f087530f5211cc23d8451089a18f41fe8f8f1f0a3e343248f7d0f3215fa0accf871f1205cc447874b222a227474e8189056a3c8a07ac10903664b5a04bc001085e10dc1738e9c80df01bc7c18f8902ee38fc1f5856f00de3e0c00080971ada3e1c1a680d98a4a13a471f92250df61e948548f8508b645548bf852c812f3e2c6b68f8900de3e0c06c80971e79036609a81291c7e) (ReplayFast.packedGroup 6 0x3e440298eab112a1c043b7803d05960c1a01ec2fb0dca00447558b2f1b0e00f441b8d6d0486426c48c4053a21a28247b9824302163492028c12901223c12024c01100060bec09a812b06c20b2c4ae403f8dae06ea01ec01106020bd46c3401f80220bec86f872f23e63c6461c81db00ae035c018801f1ff20c0c12680b30186031c103828311b205ac22391c9073e108c1db864d0d6e200c319401f85f647cc0088003003e3e7c7bf82c712ba06fc09a81291c92422477f401f86da0bec8f980111e32000c4c8895d0596069448c86d31ada263a008c03f05f60d5c3978011132219ec17d87a113de21f46b686b70bb209ec01e835a8023424c01f8357052a0ccc0d382fb10fa46748a68df1035e0514008801f0785004643e919d229a06bc00891b3258a461a008c2fb10fa0d5c01f872f233a37c40a2827b23e603dc0228deb0c72012400886dd0bae06c2024c0031f2a3d44788814f1f49004600889e4808b0ccc7fc8420807f0bec43e88c9007e336c022801f8d6e35b42ec8073003e012c1648140808b444402286d512a9011636a8966807f0bec1ad909300dd000e17d804520aa0bec93a8969007e437c3728df70586012418080511c96014c10e8021004e00ac01781e30faa0ce4834909b203a000c6c3405380723e640e891ad02fe3492028c2fb12d249d401f90df0dca01448d6821d108a0bec010802f03c61f5415f8339026a0d844964051843a031c0108027005e0a0419c87d480933dcc8d982f4808b151c111403f86ae4154397403d919a0bec3dd403580aa20ca00bc61916a1004630d861713b9003e25089b48017118c31d40078eae1492000c00f000e3a7400b804900023e0c21e83fb01c500060008173002e002c79180111f16003c76580d11f12219c38f8c6524863be47c3834f01a900060038e9d002e01240088f8b00163c8c7c4800f1d960004052843d09663e1c7c183e30a66128401a84df09ce12d425c86a500a23be4262812f02ea3cf201ac00f1d9603443f087df21023194433924302ea00fa00bc0111f16100c01e4011801e3b2c0058f2301a2001c74e8f89002210f47c38f83002e38fc39081751e7a050c261803501b100fe06a8ef8802f00440038e9d002e027c050800f1d963e2421e8f83094201147c383e3096610fc217800b1e4603441bf803f1ea6014c43388ff0e4e0ff43d38f8d0ad60e62029cf831f123e1c1f1842f00ee003c76581751e7a04bc77c805f00a60ff486990a71efa0a447c74053801e3b2c7a98f891f0612842598f8d0b061adc2b591b3173900fe0038e9d030a005e0078ecb000e3a74008843d1f063e1c259843f085e002c79180d1000235446a98017014605cc01f81911e79005e0078ecb1f12128402283e30092014c71f8f53244a1bf43b590810732436c0f789308023003c765800b1e46001c74e8f89000200447c180170152029c0b9834b1c7d005e0078ecb00223e0c22d800b1e46001c74e8f890002005c0118049084a38fc27483eb248a08c479e401780223e0c22d800f1d96002c79180d1000e3a747c48001014a05cc433871f015e005c2d4910e807f003c7658f8900163c8c068834f1f0d005e19e8d511ee900460038e9d000235444d192711eee2ed2005c0830002002c7c5845b035202f2005cf87000e3a747c48403001e3b2c299801700b6061c79e81b90e9a1d4c87d87a924863be40d2800b1f06025c409803f0106000405e400b8a6606e43a687230e92003c76588670016004454e405b802e001c74e84031f0e00f47c485330a0a003c7658b49087a3e0c25984a10a8a242200bc0071d3a100c7c3803d1f1214cc227800f1d9605cc5a4842f087a3e0c25083e308e61f243f191b309cd001e0078ecb000e016c79e40078806005c01e8f8b1c7e3e24007805d1e46001c0b9923d028501761bf800f1d9605e41a5807b012e3e0a00bc017010a3e240078ecb1f0e001c0bc8f23025e3be402e8f8b1d6a20843da405d889e12e403a405b82f6001a01ecf891f0a003c7658e3f006e01747c383f10a66113c03384710df61c0438287710f5211cc217803f007a3e0c25084df096a2e2461f805111321fe201fcf8508ba01f201ecf891f0e14cc71f83f1089e003c765803700ce1c143d48473085e1c043b884710c7a1cf427480cb1c7e3e247c383f1001e3b2c01b80670df631949218ef9007a1c143d48533089e021c0bb403d801e3b2c0cf81a5028e3cf2003c0f1011a03c471f8007007e016c0078ecb01de0344791800b019a3e1c01e8a7b250a10bc21991271f0a0de48d3830503b63e2c7bd844f05e100fe0038017007e02b471f808d102103be0078ecb007a001c04b80f11c7e4a1437e908101de0a9c4088243007e02b402d80f51efa091c8c78f7a81eb000414240ad8486000414280ac81972ddc396846d096a032a078c017000d038e1bc906b171103560978f3c802f000441740079f0e3e0c00383e31f11001e7c38f83001e3b2c7c4889d0e161c8c2508867002e001a01fcf87001e3b2c01e8f89007e3e0c1f184a1113a001c385801701e100fe7c4863d1f0e003c765803d00020ddc06a8f8508661134045803f0e220f841f883ef0f5238fc7c68477009e29c429991d51f1503561bb8f890c7a3e1c0078ecb007a025c06a8f8b0a66113c01f8471085e38fc5c4804f07f6)))) (q (q (ReplayFast.packedGroup 6 0x4437b8c110c5e1934432857a8023156400f8011007a014c608811d0c9a1f32029c03d00a61c2440e82bc80a700f4008801f0ab2014c22980dc80a7156430284250e7a1ff48bd80db0b0100f601e86530be2318201ecc11161e21e2008c8cd007a007c00886b90d0a05445d38d130a8900f62ac83830be21efc6278d1b0bfd007e2ac8605003e00f40fe91d300a6175432887bf189e0392029c01f007a07f430280110d9d00f62ac801f002218144218580803f181435c805a802341f432940018022181c35d805b0002007c1028bb90d0a2f3c0558c1b007a13fc50a87a309f62edc18e8671092215e409185b700a500f635d80010022181c02d801f040a2f3c01e8bb70af20f148868444807b00f435d80010022181c02d801f040a2f3c055904d082a18ac41f9095040a42ac5c6837d024a48643428598807b181c0088001003e1aec02d82050156413401e80590c56285202cc0110002181c00f86bb00b608145e78c1b015641343d187090a320f5a01ec2630af21d4200fc6bb02c20cdc41e86c90cd63f52000c001015600045a184690022014c000840d08d23182000c6bb0c0e016c00f805d00be106450a862b107e0124000805905361f94175803d0d02164c2c8865080b3012450a883f0c0e0854111870f0b4e1942000c01100021aec303805b0d2e1b64028c0fb13b5000630386bb003e017402f805b142a10643158049107e1054028829b000219442cf9218800300042a983f90d76181c02d801f00ba004402f8419142a18ac41f804900a2403414d85dd068e195480e854d231501460008607003e017402f86bb00b6285420c862b0022014403a831109d210bc2a9806f21ea166c01983ab00b2013c11e8405055201dc040807b1d8a01f471040819e3a38c403ec3f3116901ee0688157211e1c340458e8d0872385a03bcec91e763c8474d873f02aa418a037c6070caa0044037887d050101be30380010aa61aec00f805d00be016c50a84190c56004402880750662166c1d586730c0e19442a98afd00de0bec35988c880df181c03782fd1e363dbc7ab8f711dea034c228820c80df0c3c2e68c148003000402f86070d76007c02e805b142a106431580490d921054008805100ea0a6c3f2835323c6024c06181eb0d42125c935858d0ca900060088607003e0174028805f00021aec02d8a15083218ac20a807521ea166c04980bc8003181c00f805d00be1aec02d8a15083218ac02486c9107e1054008805100ea0c4428d81af035a068c84d87e5066246cc339867d05421c3c93586550c761734464830f1a12000489d8bbe8003000403b806f115a3c6c7b68f571eba022474a406f831a01bc16f8bbe80ef3d1c79f8eef1e863a3c16680e080eb181c426406f861206d434b405f8c0e1114220801f002201440c980c30676195202ec607083a20a429482d70bee10ac0b284c71235014e303844523c6064a028c1610cc20126362866b2009007e02e831b0d8a007c20e860700a6012441f80510022105404086bb00be31d403a823b1a52426c6af806f0a9a14b203ac6bb083a105441f82b3068e18ea02fc05d066e007c20e860700a601440088419082a017c059909b04760084051911f00420f042a9405f8c0e0174362801f083a014c024883f00a2004420c841500bd01be34f869b0bb9017e04086bb047600846af9163017a181c32a8d290186154c1e0854d0e61017635d85e90c0e007c20e801100a61b2433580491d42071c20a914d047e014420c918b0cd6281c010860700ba154c061884f0b2a195202ec3c10b9e21a42a6405b8d123ff2029c6bb063e13dc364868914290146303801f083a020402487410022007c20e86070832012441f823b03ce105435d8659243201441e7881f1d421b140b88d5e80a307a40f380210022429435d8051229a14b4061876303a6154a028c52302e22e42024c6bb09fa28543348ffc803f181c22280110c0e007c33081930c0e007c33086bb0d920c7c280848b066612646f08011227619c46c1831b09d2030c060926b070a17642a6803f055e3c7c7638f39087238f201fcd090dbe1a5a00fc607088a19a46d886870d1214040b38de1002244ec19286830102181c0c98441018603040498659003e1bdc11b80310516177200fc6890d0e08ec01783c107c215340e68d3118c633d45f68d2b1a7634fc01b83650221004630386bb066a007c00887b70d92010c01f826f04ce02641cd8654807f004430383350d761b245e781e1003e00fc12a8444807f010c335833502da181c135851f0132206a01ec2eb0241004600f83350c0e1aec27b8415007a1b2419a866b00863a84802914d0132004201ec01f082a13dc04183350c0e0a8c7509005229a48ac04c826f0d762f3c0f090d4803f13fc00f86bb066a181c8e884fa803f046c0f08a1480230cd4303826b04de154c1199250800703f4008800305f6007c3728f91007a392c09a812b00920b2c78288b101ee00fc0b4873b0f3214ec84d403f9e5e361c41c8a371f3100f60088003003e1b947c8803d00a20d847a68991020a014c380874f007d014e37891df1a4a00ec7b98fb71f720fcc08a8fbe807b0bec0088003007a04a4165895d0db225aa01ec0630022000c17d801f0dca3e441538053007a1a941808145165e361a01ec2fb003e1b9400882a70006) (q (ReplayFast.packedGroup 6 0x1a1436286830d120194066803f84ce00fa032c005003212d4509807100863a2c3ae83f9019200046318c99252a332c75a81a909ee01b42a940298cbe01c2002c019096a3a2c02180710eba0fe4064806500e20f8401487c9224e0014033406580e2010c745875d0b9e1b0c32a800108be199c6b385f900ca1ee4703402980e23a2c1f0863d0d0a1a2401482050486001402f926100e20f84745863d0086365c4d88d9280bf01c41f08e8b0c7a010c02f4005800a00ec6ec8dd5190e32ba02fd2611b2100a601c802901c2036c03883e100ce1c0c37a86fb21823194745863d196234dc6ac929500be22bc2e28ce5058a35e45ed8dc0805301c41f08e8b0c7a37646ea844d0a7a11e200cc07100863a2c3ae83f90b9e1b0c32a80c90002117c1f086850d061a1c344806f013649cc014879d0072019c38287a901a60abc03883e10072019c38287a91d1618f4298854d01ba036c00c8dd881b701c41f080670e0a1ea4745863d0d0a1a0c34480e1136234ec930827d0486036a06eccb11ab247dc3708dc081a701c41f08e8b0c7a376c6f989b11bd10326000845f00e20f8474580430d0a1a0c34386c30d1206b4261875d0caa01bc04d879d005200b409382c50192153437080d280e33a2c2ae807101ba010c361875d0caa08f45ae40dd80e2157474580430d861d7432a8c0b07c608f46014071981e010c342868701ba366c6ed83bb25a60ddc2178c4b087601c469f40dd93761572000c00101c6047c06e884a81c7198c26d40e19d1618f40218d9717f2039c6c9406f88c22222000c0dd1d160384021875d0b5e1a0c343806f01c603944da88250aa217b44d4868300de20944f78dff0d261a1c34189b508fe1a244ab80430d861954309875d0b5e143488089c9051e00044bb40e58a8a4622071c6850d061552037c0430d8619543ae85af0d0a1a0c31685cf0aba1554341868700de26d43de89e680df1a1c36989b700de27a2070c683251226fa06ec6630d061a1c334854501ba042426482ae81bb03742a28cb501c222dc63e40e18d061a2409688c91b5d03762a280dd182603843e5874f01c5037606e83f101ca348c07040e5997a151433586830d0e1a244648db5061e04c416d82dd1f7a444c4ff40dd80861a0c34480dd1b3e32f44648db5061e04c416d8d1906ca3732071c6870a662e6c341868916be2f145f08bfd026204b45f48bdd01da223a070c533089e3a2c31e86850d0e11e423b83e107e20f8c21792ba81bb1a242a285330d062d7c02180dd17c22ff40988be908d60b6c52e40dd8a663a2c227863d07e21022023c6d912fd00e601c8c03008e2fb201cc03b007234d206dc6df1a11036680c918a81930abc06440d38cc619ac1a840c99ac2017c69f40438d06010c5a840a78d061a244644043808640742a6885080a716142ed40118022462c00fc5d32242174c30c8735014e174c302873501a6007c84d835b2422014c37780c9061a1f3490c40d58d5a274a069c5d30789007e00f80d30c1a15f40a580d30c1a19b435840d380224252068ce2b1c461b4471440cda2ba1c6a065c3370e2901a603486e6803701a400d40c388c60492060c0b1209d016e4f6805b128502be1dc8527095d02b62778b528157159415f40a9a33a0492022c35710fa0112053c3dd1a3e210405a869081131cbc04490de814b312408285e4813b027436d40a398c23042047c30d0d6d022e12b90b680d3212436c8852807b17642d9403181162f12013c6bd0fd5005e00e808f002e07b41df4025a33209ba00cc44d08f1005e5d480a3004a01a41ce848904360074018802700321f5c00b4019820a09a200bcc23205224740128069003200742448687007a02941fc8609002d00f648e878514c246cc466869b007900c6012839d075a0074312879502da0992012c069073a122410d8019119a007401280310f36076c12d4031803a233400c8069004a0e741d6848904361a1c01881df079e0f2c2b382d9041100c681487850062046407c920b213a06741fd813e80631a6c48e90290f0a298400e88cd003201a4012839d0912086c01881f7236600f617a88c9061e101c7d34025873a0eb41c4891d004e00946d08dc7079e029c8d9803c814f122434386c10c4a0a9201ecd750d3600f444b88a51142196c4544075806233cc9584069919a0d6c48e83fb21de0e7446681a1035e06ac5f79257027e1f041ab4019923a233400e84890d721afc35d8dad095e2ea43a2839d14c2006482c90290f2a01d4173882304de49d403440758d721aec530807503b201a61fd8068814b1584010889a814700743438f74813b223404e404f8966013c355409f8dd6117c55185d11015026632088c4812f15d4879409389221cda048cc0507d9023634a851c810f021c93c408ba2b24502044cd1b0dba0c0a043c02b004a0e842ad40858dc62312040c6d5118901f62af82f680f72334888407786fe116457d881680eb1aec3fb406f8b7e135202fc0390b82410202ec3350e71016e139899080b30c3416140538b5619bc80d403d914e22ac30f88a8802315348dd86050ba600443e18637080a151200fc5d3188900463028b0f0a9a21ec008901d0a99004634280110c8615640c0824f0c9a33aa008c01f0be2194c00885590eaa0f7200fc01f002200f42ea872c807b03ac00fc5590c0a) (ReplayFast.packedGroup 6 0x26e2004c5070a1a274a001c003061a46ea001d1bb1d02000c02c8f9704f5000e8dd800304f601cc02580aa800746ec6b680c5000615343bf4003a376031405980a51d02233401483570a9600b40958c7b01122e6c0e1872d0012000c03689b881132334014804586ae1b946c4402d818a02d405988cd0282049c01683d6805346ec04791bb06660a5461c86bd119a0c3464d80f7057601140fe82010aee107c0148328808b46ec18686b323760ccc14a8c9b061a0aec46681a70202022c02280bd0b41011614a8333057623340228088817b19548dd869b11a501e610284f3017a46ec2ec82050506037c7b18e391eca01e47b040df840a037c1b7898481bf150c2a08f78817b3cdc7998e3500f23cd205bd1bb0d621a6404840a18e5a01fa041c48d091e1d9c1d7407f800a01ba01fce251dbe02f47714017a376005c611403b9eca02fc71c4017919a00ec0ff8016807703d434d86b101e235b407380df09122f9c1c685db17520bfc07c81030d3604b41df84c907a6117c03f803b007e10f482f927d014100ee07380df014a12241c685db025a0f4c17f869b0992117c03f8767175208f42c783bf0b5e081446686f3007633ac0e680eb01de3a6203fc07f010602da07ac38d050503c609c8d6c81df092405f831681d724e4496892b1252315449e40df81be1862073c8df091213b434d8ba918460e94907812d1ad903965b88e13017e0bca05bc0b70141038e2e68b3a81af035c94540e1817602d405c867481bb01b400c86a281b71b644c040d9800a12ba069c3f70ab903361f5855c81930e2c2ae40c387d2157205fc3f10ab902f61fa855c814f13a40b740a18a5a360c295406b936e25ac035895881372b3c2978ac6812302442ae40958f1a12da03bc5b50ab90016245800480e33c4c132406f89f60012036c4cd0ab901ae153807b11820ac4240847f000a060c4e04001800215c2033c00100ed019600083d080bf000446b405780022cda024c001243d010e0008a18807f0004580403b8002357a01cc00115b900ce20b80330c462cea019c417231500a62e587f4804b0e243f4401987221572007c0010bf500164e586d913050006002800107fa00a2002c55d000a003c02186850d061b0c32a803315aa094c6ef83e31bf1001634286830032001401282531c050096002801915a9001600780048033003c02186c30caa00041fe800f1c0a010c6cd80991c05003e000803f07fa003c012800100321b0c3628139026605747018cc111763822007c5af00020064361800f0d0a1a241028139008604ec01f91b30d061a1c32c854d0b6226d464f83cf08c2015c0248ca3165203b41578038804b000400c86c30d8a003c3428689040a01345c281390086009409980bf1e2604ec08b86630cd6249417c803a80af003c000804d170a076c36186670bf21b143428689040a010c01280bf1e26485c05e404980320004007813b0d861b143428689040a01345c28139008600945a48195007e19a41e780bf21de084c5c4815b084d003e024803f23660004341868700ae017c1fe83fb001e377a02fc057007e00041fe8e0280af012401f91b300020fec02b80650b5e010c36186590d061a1c250805f173e34ac3248d3a80cb284c25a85af00861b0c32c91b30d061a1c3448d911bb2192415791650279017e34286830d0e12842b58b9c80af16bc02186c30cb21a143418d9b1a7e37cc6ed86490ad62f3201cc0390001012601f800107fa00fc8d9801900021a1436286830d8604e4631815d13b215ac1fd8c76807f000402186c50d86012401f8e8104dd01269608000807f00047408001003204e401f855d23661b1434186870336012402b805f19ea30b469f817b0f12284a02fd1b30d0a1a0c3448d0880af010c6318c6f0496004a024c55d00021a1434186870d12285c50582590722253463b403f803204ec000403b8002006409986830d12448a01cc1391901006605380188067000434286871299006600086850d0e36bc019855d00320f944a68da8803300cc00c86850d06177c6dc4033800200cc1fe8db88067010c6c58daf0c92006434184a2803336bc021875d1b66000411e83fd1b52002e1f1855c800b010c3618654800301c474580430d0a1b1434186c30d12001401485cf0caa00041d48d67007e2fb2000c005181e302c021866b0d061a1c0198be90a9a14fc000846b14ba3ef44ff4001800a01c40148c0f181600cc5f4853f0a9a010c5f880611d161b0c32a85cf0032300c1f08001035e002c6b780c3201e0f1c0358c071d6a104c024835880673a2c02186c300e200a432a85cf0002199c34181a30016446c06c891a8053010c3ae8e8a803301c4745804307f21d72002c07107c23a2c31e80430d861d7432a85cf07f200146ed8d9b1be600ec00c8d3f00ce039c3818de90dea22bc0668d808033010c6cd8e8b00e20f8431e86850d1208141219260800b006425a807100863a2c3ae83f90d86195400086850d8a1a1c3448a13000a00a4019803b007213d463b820521aa01bc5ba4029800a006425a8a1300e2010c745875d07f21b0c32a80010d0a1b14343868900521bec6328065040a4354121805f00da2dd4037805709e901be04180a1012a2e248778523123501b6745863d008631bc2dd8c7c80cb00140388e8b00861b0c32a875d0b9e))) (q (ReplayFast.packedGroup 6 0xec0f787870f021f9c3c68c930b0e1b34005407b8d8e2f7c11a835b0cfa10a203cc61b0db2261c00888c480e70034257867107f20022018c0a90061019e05482b080cb02a46df404d81520aaa020c0a90b4900b6267802c807702a48794037815249b201ac0a922b100ce054914e805304cc0164025826200b2011c12d0059007e026802c801f02a4156400b81520b3a003c0a905a1000e05482d2800300b409b8065005a000403580230276009400f83bb0b3a001c005800f00063f6472380bf1f41003e7c980bf1c81000e016800700d6008c09d802500020eec00f85950006393472986451189003609b802c800700b4005800700d6008c01280010776161405f8003006e1bc437d813121823c2410b91f715823ed2005c06b00460094000801f0b2a00cc035801f1fb1001e035802500460e1c000c02d00d6008c09d802500e6000433b8679001a1c94005859d00ce1c5c01a877880030164016800f00e601ac01180410132224c2a284a9000e0724000845f07aa0f5a007c02d00d6008c014813b004a007c0078081007501ce016813700cb022c2574033877623141c38792804f00b4019807b225e231400b800700b20a0c0448595004a081401386ed23ca151405a8fe3061246747b48f6b1ebe1b44827803a804f00b403d80330112001c00b872d004e013425684b30cfe04dc032808e806700b403d912f093601640398033004602ac1fc805b012a12cc2a28137061201e2055c02d07fe21b203dc02d16761c6403d40a985f600b2053c335202d02965298944814303fc0e5406f8e5a32cc037409d816a00bc1ec8057013a027e2a68b3a813b072405a802f01320f62001c02d000604dc2a692be8133015c59d4097810e02da04ac45f0127005c1ef88650d1d023e07191ba8117058c8dd4085896246ea03dc5e7237501ce27691ba80c3356c8dd405fa1ca46ea02bc7352375015680d91ba809b1abc8dd40498d3a46ea020c699237500fe2ec91ba804b17248dd40238ba246ea00fc5cd2375004e09c802c80131ac48dd4007861646ea001d1bb0006001c2ec88be800f00f48dd801f117e00240238013096a000c016830b20363b7c39a86710ce6132c0118025000e3abc0998cb70c3a1d641954007896a12e4770927308be001a012d1bb117e000c39a8edf005a0c2c00f8013096a02a48ce8ee10c3a12e40998eae80470d5c0e18ed2803f46ec00984b5000600b43b0854510ae04ec2a64013a376000c0098d5b1302005636c803c80272314897808713721b540124009a376179c00183f90965000e8dd800306ee00248ea8ee1005a00fc77180151c4a021411e8ee5007a1b44769830b233900260018013002e03643768ee10a8a0022009d1bb007e3b8c2ce8ecd0b9217342c28003002a38941bb83c108760eec02a8ec5085e004c0e78fdf1da21d7c14191150486201200ad1bb06ee2c0c05a8a9f23ca172400b888a800746ec76f8ed9019a38947408003003e1cd4630808908860e1a001d1bb005a00fc7718edf1db20334712840b1d9a01047688e810026018400186af004600541c0837f1dba044c0248ee50b2a01ea024cc7f17aa11543838b7d20b6090c02b8ec4802b46ec016803f1dc63b7c76c80cd1c4a04cc7578073016a02cc058840b1d9a01047688e810026000c3578c7f214e0f5c1ec8ee5096a16142e481cf1d8a081486a8209003a012402f8535002a0864049820324423ae2011c0411da200fc7718edf1db203347128e810026102c7668023009a429c7628ee5039e231430d803c808346ec76c803f1dc63b7c0668e251d02004c020840b1d9a018406390d3232e008c772808b0b9a0a1a045c01318c20f648ea8113040648441218536807f02542d7808b1da2365401f408b8116023c76c85af08c2021c8f240959db2023e0618ede811709c42d7865701323b92043c6192375021676f80cd153e3b6203fc0cb013901ee230863880970cd430683b50c1e02bc01081f9009501ae70c91ba808700bc0354005800a12b402d804280d733cc119851e80b746ec00284ad073a005c3b0809f00a349cc03f404b866a21d2021c0170dda028201dc20500a2016c141803b040a014402d82831ecd00f606a80258086276c01e89ab00b225648b28024808746ec0258990807b46ec01e80431172231439a8c610ea100f64c8806b2376264442a803d010901ae3038084808746ec80680590712010c8b2806a808746ec1c4805912b240344b5807b002e00cc80c916507662704043904f1182276c02180971286003c4bc83570dca023c074808b1b7d023e8dd8017095e0364254847d029a029c30a84e11e5e12e4775408ba03200cc42a83a1004201cc3f491bb0f0e1f9c4c883890086404c4f186e30e6a2312021c0170b5e02da012d1bb11820a9c03d8025011626dc1c980ed00d61aa434e865d0d6216bc0f24025a3760a9c01289b7072640340354025a376005c4e089910dc62314012873513c640348dd86930aa221544c882a700f625ac14689211286010c30486e5007a01dc2b6907f012a1ffa045d1bb10aa2644806896b0dc62314012873513c624844a18609007a022600b8c050fa1020e041860280db011c4db4059a3760c34016404b803e0212016d2bd005a26142b9802da37600b437788be805b46ec6b686b30d3220c2004c0090a12) (q (ReplayFast.packedGroup 5 0x400b8857002e0004048400d80be000600080ab0026003406084b28003003c4668059003e001400b800100aa009c0388083004200ac01782a1008608cc03a84290592006c945805a803703fc50e8073027d000600080570111000600785db0002027a007c0050d7a0044013874700950036009804f096602748274005919a0014003c001001a006c2594005800e14c400b800f04fe0012007c045000f001c000800f012a1512007c0070002003c00dc0730111003e00084b30142024a003c54d2429000e2c280070066184c30d861f0006233401a802900c600dc2ed8c610bfa003c2f985f70caa19f42b1807d0036424c02e801d04a2475401280230a96066c59780e50dca362446d4029919a001c001861b005a184c2c2861b0c3e000c00388cd006a02240298047005200de36c8a8a8053016463085fd001e17cc2fb86550cfa158c03e801b23aa009401180292126007412880d10336029201ac01105c6028c55e4033919a000c30d8007005b00fc36c8a8e803717f435c801f0072195490883d8801f0f7417080e0800f1b64003400b919a2572003c8cd0006186c2c2861315161fbc547400380b21b644a386d9005a01e42b4861b0b0a01942ed828d0d1a01e42a8800310561e3c01b861b005a019430887970a9e1e043b2803b058a187c309898b125a01ec2fe903f12da002c0038315006600d410880cf044e08b40f885f70eda100c00d80c906e9000e0168079051a11f4001897f095e12b40748389006220243c5800e800700b401d80790c3e186c3098002806316bc809400388fe260423e801f0b5e1544146868d0b0a00c4046858b0ffe203c37c800b00060d041a480810212023c01f920f0836262a018c55100ca006424184850b5e01340f880690df615b440388090f5e1f643c58041093a00c2032c03f118900b636c8585010e2604016847d090e022c037402d8db201e4016858701321a34146808713021f742a8854f0f020194074907f07121b2c25d84a1010a25fa026c25d0099026636c802d0b0e01e4346828d0aa220ac23e878300ca03a404c84af12fd02663c1828d0d1a15444158065093e12743e940319a4a034a016c6d900f20a341628031013225fc06e8981054e00b204cc079006201dc2a8828d0d1a161400b89810b162034415847d090e01ba047c5850a5e026c58b86c713f1022e4c0848708fe016c4bf4031807601e42a8828d0c3e1a34309808b00161e3c3c1882b08fa00c44bf847f010e2602018c2a7058a12b425786d700e603a42a6803113fa01ec59c408b8076187c30d8613010203cc496408186822d3450086c7015900ee03c828d0d1a) (ReplayFast.packedGroup 3 0xb2005445f80571312000445f803d0022452a000c001007a000c36c800a800700f40038005117e01840018009001a11fc06d400d80ce1b6445991651f3900261c986d912fa1d0c7ce40038aa200240018695051a4402004c0610db2022a003c007007a002404380da801301dc00c803d00122004018400980061a542a8880d0b11001e002828d01b9001600a8946800301b4000806b000a001c2a64005801a001400984ae800b00140008096800b003c0068001000a005c00484ad0e8a12bc0248673073a187405c80bb233a0d7c03f80d7202e2b7c0008009009202ec3398005014e009a007c01700a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38215 : (runProg 6 (evenMask 217) (s38215,get4 s38215 0) p38215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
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
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h8 h15 h20 h23 h64 h76 h84 h87 h96 h99 h104 h108 h110 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s38215 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3776,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z910,(R Z5244 u96 96),Z910,Z910⟩,⟨(R (R Z1870 u104 104) u108 108),Z5996,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u126 Z2806 126),(R Z6692 u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4441 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R Z5431 u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨(R u57 Z2089 57),(R Z6154 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2964 121),(R Z6912 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z480 76),Z4995,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1401,Z5581,Z1401,Z1401⟩,⟨(R Z2346 u110 110),Z6308,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3355,Z7248,Z3355,Z3355⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5118 u20 20) u84 84) u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5736,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2611,(R Z6478 u108 108),Z2611,Z2611⟩,⟨Z3563,Z7588,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5314 u96 96),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1911,Z6034,Z1911,Z1911⟩,⟨Z2837,Z6734,Z2837,Z2837⟩⟩,⟨⟨Z293,Z4644,Z293,Z293⟩,⟨(R u121 Z1279 121),Z5457,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,Z6186,Z2151,Z2151⟩,⟨(R u121 Z3059 121),(R Z6988 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z531,(R Z5053 u127 127),Z531,Z531⟩,⟨Z1484,(R Z5615 u96 96),Z1484,Z1484⟩,⟨Z2438,Z6348,Z2438,Z2438⟩,⟨Z3413,Z7318,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5137 u20 20) u84 84) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1743,(R Z5788 u127 127),Z1743,Z1743⟩,⟨Z2652,Z6524,Z2652,Z2652⟩,⟨Z3611,(R Z7707 u104 104),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4080,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1075 u87 87),(R Z5350 u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6070,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z2885,Z6810,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4920 u20 20) u84 84) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1339,(R Z5507 u127 127),Z1339,Z1339⟩,⟨(R u99 Z2232 99),Z6226,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u126 Z3199 126),(R Z7077 u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R (R Z5071 u20 20) u84 84),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1553,(R Z5640 u96 96),Z1553,Z1553⟩,⟨(R u64 Z2473 64),Z6390,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3451,(R Z7430 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z791 76),(R (R (R Z5164 u20 20) u84 84) u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1762,(R Z5842 u127 127),Z1762,Z1762⟩,⟨Z2683,Z6578,Z2683,Z2683⟩,⟨Z3677,(R (R Z7808 u104 104) u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4319 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,(R Z5407 u127 127),Z1119,Z1119⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6112,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6886,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4965 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1377,Z5538,Z1377,Z1377⟩,⟨(R Z2265 u12 12),Z6262,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7164 u104 104),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z635,(R (R Z5091 u20 20) u84 84),Z635,Z635⟩,⟨Z1612,Z5672,Z1612,Z1612⟩,⟨(R u121 Z2548 121),(R Z6434 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3501,Z7514,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5185 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,Z5962,Z1818,Z1818⟩,⟨Z2719,Z6626,Z2719,Z2719⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3783,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z914 u84 84),(R Z5267 u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1885,Z6008,Z1885,Z1885⟩,⟨(R u126 Z2813 126),Z6702,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4467 u96 96) u127 127),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5436 u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u121 Z2112 121),Z6162,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6927 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z493,Z5014,Z493,Z493⟩,⟨(R u76 Z1423 76),(R Z5588 u96 96),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2404,Z6316,Z2404,Z2404⟩,⟨Z3373,(R Z7267 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z683,(R (R (R Z5122 u20 20) u84 84) u96 96),Z683,Z683⟩,⟨Z1712,Z5741,Z1712,Z1712⟩,⟨(R Z2634 u35 35),Z6492,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3569,(R Z7593 u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,(R Z5327 u96 96),Z1032,Z1032⟩,⟨Z1921,Z6042,Z1921,Z1921⟩,⟨(R Z2850 u23 23),Z6745,(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨Z297,Z4716,Z297,Z297⟩,⟨Z1302,Z5471,Z1302,Z1302⟩,⟨(R (R Z2162 u46 46) u58 58),Z6196,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 Z3089 64),(R Z6996 u104 104),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5057 u20 20) u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1495,(R (R Z5624 u96 96) u127 127),Z1495,Z1495⟩,⟨(R Z2450 u127 127),Z6356,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3422,(R Z7358 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5146 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1750,(R Z5801 u127 127),Z1750,Z1750⟩,⟨(R u99 Z2658 99),Z6538,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3633,(R Z7736 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4139 u20 20) u84 84) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,Z5361,Z1082,Z1082⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6084 u104 104),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z2897,(R Z6835 u108 108),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z368 71),Z4935,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1347,(R Z5511 u96 96),Z1347,Z1347⟩,⟨(R Z2238 u108 108),Z6236,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),Z7093,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨Z599,(R (R Z5076 u20 20) u84 84),Z599,Z599⟩,⟨Z1566,(R Z5644 u96 96),Z1566,Z1566⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6400,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3469,(R Z7449 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z5170 u20 20) u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u99 Z1794 99),(R Z5852 u127 127),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2694,(R Z6586 u108 108),Z2694,Z2694⟩,⟨Z3691,(R Z7834 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4356,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1125,(R Z5417 u127 127),Z1125,Z1125⟩,⟨Z2041,Z6120,Z2041,Z2041⟩,⟨(R u121 Z2952 121),Z6890,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z440,Z4973,Z440,Z440⟩,⟨Z1384,Z5552,Z1384,Z1384⟩,⟨Z2295,(R Z6274 u104 104),Z2295,Z2295⟩,⟨Z3318,(R Z7169 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z646,(R (R Z5100 u20 20) u84 84),Z646,Z646⟩,⟨(R u64 Z1616 64),Z5680,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2560,Z6444,Z2560,Z2560⟩,⟨Z3517,Z7519,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5189 u20 20) u84 84) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1832,Z5970,Z1832,Z1832⟩,⟨Z2748,(R Z6658 u108 108),Z2748,Z2748⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3795,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z932,Z5293,Z932,Z932⟩,⟨Z1895,(R Z6016 u108 108),Z1895,Z1895⟩,⟨Z2821,Z6713,Z2821,Z2821⟩⟩,⟨⟨(R Z273 u8 8),Z4485,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u57 Z1248 57),(R Z5441 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2121 121),Z6170,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3031 57),(R Z6941 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),Z5029,(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨Z1447,(R Z5596 u96 96),Z1447,Z1447⟩,⟨(R Z2425 u15 15),(R Z6330 u104 104),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3380,(R Z7289 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z692,(R (R (R (R Z5126 u20 20) u84 84) u96 96) u127 127),Z692,Z692⟩,⟨Z1726,(R Z5749 u127 127),Z1726,Z1726⟩,⟨Z2643,Z6502,Z2643,Z2643⟩,⟨Z3579,(R Z7601 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3840,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1049 u23 23),(R Z5339 u127 127),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1925,Z6050,Z1925,Z1925⟩,⟨Z2857,Z6765,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4906 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5484,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2187 u110 110),Z6210,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R Z3118 u108 108) u128 128),(R Z7049 u108 108),(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5063 u20 20) u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1499,(R Z5630 u96 96),Z1499,Z1499⟩,⟨Z2454,Z6366,Z2454,Z2454⟩,⟨Z3428,(R Z7393 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z754,(R (R Z5151 u20 20) u84 84),Z754,Z754⟩,⟨Z1754,Z5821,Z1754,Z1754⟩,⟨Z2667,(R Z6552 u104 104),Z2667,Z2667⟩,⟨Z3661,(R Z7743 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4184 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,Z5383,Z1105,Z1105⟩,⟨(R u7 Z1987 7),Z6096,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2925 u104 104) u128 128),Z6861,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4945,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1364,(R Z5517 u96 96),Z1364,Z1364⟩,⟨Z2247,Z6244,Z2247,Z2247⟩,⟨Z3231,(R Z7123 u104 104),Z3231,Z3231⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z5082 u20 20) u84 84),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R Z1579 u15 15) u23 23),(R Z5650 u96 96),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R u57 Z2509 57),Z6410,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3473,(R Z7485 u108 108),Z3473,Z3473⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5176 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1803 99),(R Z5867 u127 127),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2700,Z6596,Z2700,Z2700⟩,Z3707⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4380,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1182,Z5423,Z1182,Z1182⟩,⟨Z2051,Z6130,Z2051,Z2051⟩,⟨(R u121 Z2956 121),Z6895,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4983 u96 96),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1389,Z5563,Z1389,Z1389⟩,⟨(R (R Z2320 u46 46) u61 61),Z6288,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3322,Z7200,Z3322,Z3322⟩⟩,⟨⟨Z651,(R (R Z5108 u20 20) u84 84),Z651,Z651⟩,⟨Z1659,Z5698,Z1659,Z1659⟩,⟨(R Z2584 u58 58),Z6454,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3524,Z7530,Z3524,Z3524⟩⟩,⟨⟨Z884,Z5206,Z884,Z884⟩,⟨Z1836,Z5978,Z1836,Z1836⟩,⟨Z2764,Z6672,Z2764,Z2764⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3805,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z943 u23 23),(R Z5302 u127 127),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1902,Z6026,Z1902,Z1902⟩,⟨Z2828,Z6719,Z2828,Z2828⟩⟩,⟨⟨Z289,Z4563,Z289,Z289⟩,⟨(R u121 Z1271 121),Z5452,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2128 121),Z6178,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3046 121),(R Z6955 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z523 76),(R Z5046 u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1475,(R (R Z5607 u96 96) u127 127),Z1475,Z1475⟩,⟨Z2429,Z6338,Z2429,Z2429⟩,⟨Z3386,(R Z7303 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5131 u20 20) u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1738,Z5772,Z1738,Z1738⟩,⟨(R u99 Z2647 99),(R Z6516 u104 104),(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3595,(R Z7656 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1070 u87 87),(R Z5344 u96 96),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6060,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6795,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4914 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1331,(R Z5493 u127 127),Z1331,Z1331⟩,⟨Z2196,(R Z6218 u108 108),Z2196,Z2196⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7063 u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5067 u20 20) u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u126 Z1544 126),(R Z5634 u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2463,Z6380,Z2463,Z2463⟩,⟨Z3445,(R Z7407 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),(R (R Z5158 u20 20) u84 84),(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨Z1758,(R Z5834 u127 127),Z1758,Z1758⟩,⟨Z2672,Z6562,Z2672,Z2672⟩,⟨Z3668,(R (R Z7787 u104 104) u108 108),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4212,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1113,Z5397,Z1113,Z1113⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6104,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R (R Z2930 u104 104) u128 128),(R Z6878 u108 108),(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4955,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1372,Z5524,Z1372,Z1372⟩,⟨Z2254,Z6254,Z2254,Z2254⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7147 u104 104),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R Z625 u15 15),(R (R (R Z5087 u20 20) u84 84) u127 127),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),Z5655,(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,⟨(R u121 Z2538 121),Z6426,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3493,(R Z7507 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5181 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5954,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2709,(R Z6610 u104 104),Z2709,Z2709⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4408,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),Z5427,(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R Z2055 u8 8),Z6146,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u121 Z2960 121),Z6899,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4988 u96 96),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1393,(R Z5571 u127 127),Z1393,Z1393⟩,⟨Z2339,Z6300,Z2339,Z2339⟩,⟨Z3339,Z7217,Z3339,Z3339⟩⟩,⟨⟨Z657,(R (R (R Z5114 u20 20) u84 84) u127 127),Z657,Z657⟩,⟨(R u65 Z1692 65),(R Z5707 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2602,Z6470,Z2602,Z2602⟩,⟨Z3547,(R (R Z7557 u104 104) u108 108),Z3547,Z3547⟩⟩,⟨⟨Z897,(R Z5236 u96 96),Z897,Z897⟩,⟨(R u99 Z1847 99),Z5986,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2770,(R Z6682 u104 104),Z2770,Z2770⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3778,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z911 u84 84),(R Z5245 u96 96),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1871,Z5998,Z1871,Z1871⟩,⟨(R u126 Z2807 126),(R Z6694 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4443 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R Z5432 u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨(R u57 Z2091 57),(R Z6156 u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6915,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z481 76),Z5000,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1407,(R Z5583 u127 127),Z1407,Z1407⟩,⟨Z2347,Z6310,Z2347,Z2347⟩,⟨Z3357,(R Z7253 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5119 u20 20) u84 84) u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5737 u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2612,(R Z6480 u108 108),Z2612,Z2612⟩,⟨Z3564,Z7589,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3824,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5319,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1914,Z6036,Z1914,Z1914⟩,⟨Z2839,Z6739,Z2839,Z2839⟩⟩,⟨⟨Z294,(R Z4648 u127 127),Z294,Z294⟩,⟨(R u121 Z1280 121),Z5459,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6188,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3060 121),Z6992,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z535,Z5054,Z535,Z535⟩,⟨Z1485,(R (R Z5616 u96 96) u127 127),Z1485,Z1485⟩,⟨Z2440,Z6350,Z2440,Z2440⟩,⟨Z3415,Z7322,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5138 u20 20) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1744,Z5793,Z1744,Z1744⟩,⟨(R u99 Z2655 99),Z6532,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3613,(R Z7708 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4120 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,(R (R Z5351 u96 96) u127 127),Z1076,Z1076⟩,⟨(R (R Z1972 u104 104) u110 110),Z6078,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u64 Z2887 64),Z6818,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4924 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1340,(R Z5508 u127 127),Z1340,Z1340⟩,⟨(R u99 Z2233 99),Z6230,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u126 Z3204 126),(R Z7078 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R (R (R Z5072 u20 20) u84 84) u127 127),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1554,(R Z5641 u96 96),Z1554,Z1554⟩,⟨(R u64 Z2474 64),Z6392,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3454,Z7434,Z3454,Z3454⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5165 u20 20) u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1763,(R Z5846 u127 127),Z1763,Z1763⟩,⟨(R Z2691 u20 20),Z6580,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3679,(R Z7810 u104 104),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z141,(R Z4320 u96 96),Z141,Z141⟩,⟨Z1121,(R Z5414 u127 127),Z1121,Z1121⟩,⟨(R u71 Z2023 71),Z6114,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2949 121),Z6887,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4966 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1378,(R Z5541 u127 127),Z1378,Z1378⟩,⟨(R Z2266 u12 12),Z6264,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7165 u104 104),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z638,(R (R Z5094 u20 20) u84 84),Z638,Z638⟩,⟨(R u64 Z1613 64),Z5673,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u121 Z2550 121),(R Z6436 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3503,Z7516,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1829,Z5964,Z1829,Z1829⟩,⟨Z2735,Z6628,Z2735,Z2735⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3784,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z915,Z5275,Z915,Z915⟩,⟨Z1888,(R Z6010 u104 104),Z1888,Z1888⟩,⟨(R u126 Z2815 126),Z6704,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4468 u96 96) u127 127),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1235,(R Z5438 u96 96),Z1235,Z1235⟩,⟨(R u121 Z2115 121),Z6164,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3021 57),(R Z6928 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),Z5019,(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨(R u76 Z1430 76),(R Z5589 u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2407,Z6318,Z2407,Z2407⟩,⟨Z3375,(R Z7278 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z684,(R (R (R Z5123 u20 20) u84 84) u96 96),Z684,Z684⟩,⟨Z1715,Z5744,Z1715,Z1715⟩,⟨(R Z2637 u35 35),Z6494,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3570,Z7594,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1044 u23 23),Z5333,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1922,Z6044,Z1922,Z1922⟩,⟨(R Z2851 u23 23),Z6747,(R Z2851 u23 23),(R Z2851 u23 23)⟩⟩,⟨⟨Z298,(R Z4732 u127 127),Z298,Z298⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5472 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2171,Z6198,Z2171,Z2171⟩,⟨(R u64 Z3090 64),(R Z7005 u108 108),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5058 u20 20) u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1496,(R Z5625 u96 96),Z1496,Z1496⟩,⟨(R Z2451 u127 127),Z6358,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3424,Z7362,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1751,(R Z5815 u127 127),Z1751,Z1751⟩,⟨(R u99 Z2659 99),Z6546,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3635,(R Z7737 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4156 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,Z5373,Z1088,Z1088⟩,⟨Z1977,(R Z6086 u108 108),Z1977,Z1977⟩,⟨Z2908,(R Z6852 u108 108),Z2908,Z2908⟩⟩,⟨⟨(R Z386 u104 104),(R Z4936 u127 127),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1349,(R Z5513 u96 96),Z1349,Z1349⟩,⟨Z2243,Z6238,Z2243,Z2243⟩,⟨(R u64 Z3219 64),Z7097,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z606,(R (R Z5077 u20 20) u84 84),Z606,Z606⟩,⟨(R (R Z1574 u15 15) u23 23),(R Z5645 u96 96),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),Z6402,(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,⟨Z3470,(R Z7456 u104 104),Z3470,Z3470⟩⟩,⟨⟨(R Z808 u96 96),(R (R (R Z5171 u20 20) u84 84) u127 127),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u99 Z1796 99),(R Z5859 u127 127),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2695,(R Z6588 u108 108),Z2695,Z2695⟩,⟨Z3692,(R (R Z7844 u104 104) u108 108),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R Z4369 u96 96),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1126,(R Z5418 u96 96),Z1126,Z1126⟩,⟨Z2042,Z6122,Z2042,Z2042⟩,⟨(R u121 Z2953 121),Z6891,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z457,Z4975,Z457,Z457⟩,⟨Z1385,Z5559,Z1385,Z1385⟩,⟨Z2310,(R Z6276 u104 104),Z2310,Z2310⟩,⟨Z3319,Z7179,Z3319,Z3319⟩⟩,⟨⟨Z647,(R (R (R Z5101 u20 20) u84 84) u127 127),Z647,Z647⟩,⟨Z1623,(R Z5686 u127 127),Z1623,Z1623⟩,⟨Z2576,Z6446,Z2576,Z2576⟩,⟨Z3519,Z7521,Z3519,Z3519⟩⟩,⟨⟨Z859,(R (R Z5190 u20 20) u84 84),Z859,Z859⟩,⟨Z1833,Z5972,Z1833,Z1833⟩,⟨Z2757,(R Z6660 u108 108),Z2757,Z2757⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3799,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z938 u20 20) u23 23),Z5296,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1897,Z6018,Z1897,Z1897⟩,⟨Z2825,Z6715,Z2825,Z2825⟩⟩,⟨⟨Z286,Z4524,Z286,Z286⟩,⟨(R u121 Z1265 121),(R (R Z5442 u96 96) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2123 121),Z6172,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3032 57),(R Z6942 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z519 u15 15),(R Z5035 u127 127),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1461,(R (R Z5597 u96 96) u127 127),Z1461,Z1461⟩,⟨(R Z2426 u15 15),(R Z6332 u104 104),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3382,Z7293,Z3382,Z3382⟩⟩,⟨⟨Z695,(R (R Z5127 u20 20) u84 84),Z695,Z695⟩,⟨Z1729,Z5750,Z1729,Z1729⟩,⟨Z2644,Z6510,Z2644,Z2644⟩,⟨Z3585,(R Z7607 u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨Z1054,(R Z5340 u96 96),Z1054,Z1054⟩,⟨Z1928,Z6052,Z1928,Z1928⟩,⟨Z2863,Z6770,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4908 u20 20) u84 84) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1322,Z5486,Z1322,Z1322⟩,⟨(R (R Z2188 u108 108) u110 110),Z6212,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨(R (R Z3120 u108 108) u128 128),Z7054,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5064 u20 20) u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u126 Z1533 126),(R (R Z5631 u96 96) u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2459,Z6368,Z2459,Z2459⟩,⟨Z3430,Z7403,Z3430,Z3430⟩⟩,⟨⟨Z758,(R (R Z5152 u20 20) u84 84),Z758,Z758⟩,⟨Z1755,(R Z5822 u127 127),Z1755,Z1755⟩,⟨Z2668,(R Z6554 u108 108),Z2668,Z2668⟩,⟨Z3663,(R Z7754 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4187 u20 20) u84 84) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,Z5388,Z1107,Z1107⟩,⟨(R u7 Z1992 7),Z6098,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2926 u128 128),Z6862,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4950,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1365,(R Z5518 u96 96),Z1365,Z1365⟩,⟨Z2248,Z6246,Z2248,Z2248⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7140 u104 104),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z5083 u20 20) u84 84),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1591,(R (R Z5651 u96 96) u127 127),Z1591,Z1591⟩,⟨(R u57 Z2512 57),Z6412,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3475,Z7491,Z3475,Z3475⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z5177 u20 20) u84 84) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u99 Z1805 99),(R Z5868 u127 127),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2703,Z6600,Z2703,Z2703⟩,Z3708⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4392,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1197,Z5424,Z1197,Z1197⟩,⟨(R Z2052 u8 8),Z6134,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u121 Z2957 121),(R Z6896 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4984 u96 96),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1390,(R Z5565 u127 127),Z1390,Z1390⟩,⟨Z2332,Z6292,Z2332,Z2332⟩,⟨Z3324,Z7202,Z3324,Z3324⟩⟩,⟨⟨Z652,(R (R Z5110 u20 20) u84 84),Z652,Z652⟩,⟨(R u1 Z1666 1),(R Z5701 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6456,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3525,(R Z7535 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R Z885 u20 20),(R Z5222 u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1837,Z5980,Z1837,Z1837⟩,⟨Z2766,(R (R Z6674 u104 104) u108 108),Z2766,Z2766⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,(R Z5309 u127 127),Z958,Z958⟩,⟨Z1903,Z6028,Z1903,Z1903⟩,⟨Z2830,Z6720,Z2830,Z2830⟩⟩,⟨⟨Z290,(R Z4588 u127 127),Z290,Z290⟩,⟨(R u121 Z1274 121),(R Z5453 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2136,Z6180,Z2136,Z2136⟩,⟨(R u121 Z3047 121),Z6957,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z525 76),(R Z5050 u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1478,(R Z5609 u96 96),Z1478,Z1478⟩,⟨Z2431,Z6340,Z2431,Z2431⟩,⟨Z3388,Z7310,Z3388,Z3388⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z5132 u20 20) u84 84),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1739,(R Z5773 u127 127),Z1739,Z1739⟩,⟨Z2648,(R Z6518 u108 108),Z2648,Z2648⟩,⟨Z3596,(R Z7683 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u87 87),(R Z5345 u96 96),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6062,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2877 u87 87) u127 127),Z6796,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4915 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1336,Z5499,Z1336,Z1336⟩,⟨(R Z2210 u35 35),(R Z6220 u108 108),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7064 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5068 u20 20) u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u126 Z1545 126),(R Z5635 u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u64 Z2464 64),(R Z6382 u104 104),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3446,Z7409,Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),(R (R Z5159 u20 20) u84 84),(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨Z1759,(R Z5836 u127 127),Z1759,Z1759⟩,⟨Z2677,Z6566,Z2677,Z2677⟩,⟨Z3670,(R Z7788 u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4248,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,Z5400,Z1114,Z1114⟩,⟨(R u71 Z2018 71),Z6106,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2945 57),(R Z6879 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4959,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1373,(R Z5531 u127 127),Z1373,Z1373⟩,⟨Z2256,Z6256,Z2256,Z2256⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7148 u108 108),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z629,(R (R Z5088 u20 20) u84 84),Z629,Z629⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),Z5663,(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨(R u121 Z2541 121),Z6428,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3495,(R Z7508 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5956,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R Z2715 u84 84),(R Z6614 u108 108),(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4416,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1206 u8 8) u23 23),Z5428,(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨(R Z2056 u8 8),Z6148,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u121 Z2961 121),Z6900,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4989 u96 96),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1394,Z5577,Z1394,Z1394⟩,⟨(R Z2342 u110 110),Z6302,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3351,(R Z7223 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z663,(R (R (R Z5115 u20 20) u84 84) u96 96),Z663,Z663⟩,⟨(R u65 Z1694 65),Z5715,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2607,Z6472,Z2607,Z2607⟩,⟨Z3548,Z7568,Z3548,Z3548⟩⟩,⟨⟨Z899,(R Z5237 u96 96),Z899,Z899⟩,⟨(R u99 Z1848 99),Z5988,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2771,(R Z6686 u104 104),Z2771,Z2771⟩,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z912 u84 84),(R (R Z5246 u96 96) u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1876,Z6000,Z1876,Z1876⟩,⟨(R u126 Z2809 126),(R Z6698 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z247,(R Z4453 u96 96),Z247,Z247⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5433 u96 96),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u57 Z2093 57),Z6158,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6918,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z482 76),Z5008,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z5585 u127 127),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2401,Z6312,Z2401,Z2401⟩,⟨Z3359,(R Z7261 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z679,(R (R (R Z5120 u20 20) u84 84) u96 96),Z679,Z679⟩,⟨(R u65 Z1703 65),Z5738,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6484,Z2613,Z2613⟩,⟨Z3566,Z7591,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3825,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z969 u67 67) u87 87),Z5320,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1919,Z6038,Z1919,Z1919⟩,⟨(R Z2848 u23 23),(R Z6743 u104 104),(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨Z295,Z4688,Z295,Z295⟩,⟨Z1282,(R Z5463 u127 127),Z1282,Z1282⟩,⟨(R (R Z2159 u46 46) u58 58),Z6192,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3071,Z6993,Z3071,Z3071⟩⟩,⟨⟨Z538,(R Z5055 u127 127),Z538,Z538⟩,⟨Z1487,(R Z5618 u96 96),Z1487,Z1487⟩,⟨(R Z2448 u127 127),Z6352,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3417,Z7344,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5141 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1746,Z5799,Z1746,Z1746⟩,⟨(R u99 Z2656 99),Z6534,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3620,(R Z7729 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4124 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,Z5353,Z1077,Z1077⟩,⟨(R (R Z1974 u104 104) u110 110),Z6080,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z2888,(R Z6825 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z365 71),Z4929,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1341,(R Z5509 u96 96),Z1341,Z1341⟩,⟨Z2234,Z6232,Z2234,Z2234⟩,⟨(R u126 Z3206 126),(R Z7090 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R (R Z5073 u20 20) u84 84),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1557,(R (R Z5642 u96 96) u127 127),Z1557,Z1557⟩,⟨(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),Z6394,(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128)⟩,⟨Z3456,(R Z7440 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5168 u20 20) u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1764,(R Z5849 u127 127),Z1764,Z1764⟩,⟨(R Z2692 u20 20),(R Z6582 u104 104),(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3689,(R Z7813 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z4328,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1123,Z5415,Z1123,Z1123⟩,⟨Z2032,Z6116,Z2032,Z2032⟩,⟨(R u121 Z2950 121),Z6888,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4968,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,(R Z5550 u127 127),Z1379,Z1379⟩,⟨(R Z2267 u12 12),Z6270,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7166 u104 104),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z641,(R (R Z5095 u20 20) u84 84),Z641,Z641⟩,⟨Z1614,Z5678,Z1614,Z1614⟩,⟨(R u121 Z2551 121),Z6438,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3505,(R Z7517 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5187 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1830,Z5966,Z1830,Z1830⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6654 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3786,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z916 u84 84),Z5288,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1893,(R Z6012 u104 104),Z1893,Z1893⟩,⟨(R u126 Z2816 126),Z6708,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z270 u8 8),Z4469,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u57 Z1239 57),(R Z5439 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2117 121),Z6166,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3029 57),Z6932,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z5022,(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R u76 Z1436 76),(R Z5591 u96 96),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2413,Z6326,Z2413,Z2413⟩,⟨Z3376,(R (R Z7283 u104 104) u108 108),Z3376,Z3376⟩⟩,⟨⟨Z686,(R (R (R Z5124 u20 20) u84 84) u96 96),Z686,Z686⟩,⟨Z1723,Z5745,Z1723,Z1723⟩,⟨Z2640,Z6496,Z2640,Z2640⟩,⟨Z3572,Z7595,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3837,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1046 u23 23),Z5336,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1923,Z6046,Z1923,Z1923⟩,⟨Z2852,(R Z6760 u108 108),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4904 u20 20) u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5481,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6200,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3091,Z7044,Z3091,Z3091⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5060 u20 20) u84 84) u96 96),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1497,(R Z5628 u96 96),Z1497,Z1497⟩,⟨(R Z2452 u127 127),Z6360,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3425,(R Z7365 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5148 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1752,Z5819,Z1752,Z1752⟩,⟨Z2661,Z6548,Z2661,Z2661⟩,⟨Z3641,Z7738,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4177 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1103,Z5375,Z1103,Z1103⟩,⟨(R u7 Z1981 7),Z6090,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2911,(R Z6858 u104 104),Z2911,Z2911⟩⟩,⟨⟨Z387,Z4937,Z387,Z387⟩,⟨Z1358,(R Z5514 u96 96),Z1358,Z1358⟩,⟨Z2244,Z6240,Z2244,Z2244⟩,⟨(R u64 Z3220 64),(R Z7102 u104 104),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z609,(R (R Z5079 u20 20) u84 84),Z609,Z609⟩,⟨(R (R Z1577 u15 15) u23 23),(R Z5647 u96 96),(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,⟨(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),Z6404,(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128)⟩,⟨Z3471,(R Z7457 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z811,(R (R Z5172 u20 20) u84 84),Z811,Z811⟩,⟨(R u99 Z1797 99),Z5860,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2697,Z6590,Z2697,Z2697⟩,Z3694⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4371 u96 96),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1127,Z5419,Z1127,Z1127⟩,⟨Z2044,Z6124,Z2044,Z2044⟩,⟨(R u121 Z2954 121),Z6892,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z459,(R Z4978 u127 127),Z459,Z459⟩,⟨Z1386,Z5561,Z1386,Z1386⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6278 u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3320,Z7186,Z3320,Z3320⟩⟩,⟨⟨Z649,(R (R (R Z5102 u20 20) u84 84) u96 96),Z649,Z649⟩,⟨(R u64 Z1624 64),Z5691,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6448,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3521,Z7522,Z3521,Z3521⟩⟩,⟨⟨Z864,(R (R (R Z5191 u20 20) u84 84) u127 127),Z864,Z864⟩,⟨Z1834,Z5974,Z1834,Z1834⟩,⟨Z2758,Z6664,Z2758,Z2758⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3800,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z940 u20 20) u23 23),(R Z5297 u127 127),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1899,Z6020,Z1899,Z1899⟩,⟨Z2826,Z6716,Z2826,Z2826⟩⟩,⟨⟨Z287,Z4528,Z287,Z287⟩,⟨(R u121 Z1268 121),Z5444,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2125 121),Z6174,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3033 57),Z6949,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z520 76),Z5040,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5601 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2427 u15 15),(R Z6334 u108 108),(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3384,Z7297,Z3384,Z3384⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z5128 u20 20) u84 84),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1734,Z5754,Z1734,Z1734⟩,⟨(R u99 Z2645 99),Z6512,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3589,(R Z7629 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1058,(R Z5342 u96 96),Z1058,Z1058⟩,⟨Z1931,Z6054,Z1931,Z1931⟩,⟨(R Z2872 u127 127),Z6779,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4909 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1325,(R Z5487 u127 127),Z1325,Z1325⟩,⟨Z2189,(R Z6214 u104 104),Z2189,Z2189⟩,⟨(R Z3121 u108 108),Z7058,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5065 u20 20) u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u126 Z1535 126),(R Z5632 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2461,Z6370,Z2461,Z2461⟩,⟨Z3441,Z7405,Z3441,Z3441⟩⟩,⟨⟨Z774,(R (R Z5155 u20 20) u84 84),Z774,Z774⟩,⟨Z1756,Z5829,Z1756,Z1756⟩,⟨Z2669,Z6558,Z2669,Z2669⟩,⟨Z3665,(R Z7771 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4188 u20 20) u84 84) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,Z5390,Z1108,Z1108⟩,⟨(R u7 Z1993 7),Z6100,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2928 u104 104) u128 128),(R (R Z6874 u104 104) u108 108),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4952,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1369,(R Z5519 u96 96),Z1369,Z1369⟩,⟨Z2250,Z6248,Z2250,Z2250⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7141 u108 108),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z5085 u20 20) u84 84),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R (R Z1600 u87 87) u96 96),(R (R Z5652 u96 96) u127 127),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u57 Z2518 57),Z6416,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3488,Z7492,Z3488,Z3488⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z5178 u20 20) u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u99 Z1808 99),Z5869,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2704,Z6606,Z2704,Z2704⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4396,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),Z5425,(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R Z2053 u8 8),Z6136,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u121 Z2958 121),(R Z6897 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4985 u96 96),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1391,Z5566,Z1391,Z1391⟩,⟨Z2334,Z6294,Z2334,Z2334⟩,⟨Z3326,Z7205,Z3326,Z3326⟩⟩,⟨⟨Z653,(R (R Z5112 u20 20) u84 84),Z653,Z653⟩,⟨(R Z1680 u35 35),(R Z5704 u127 127),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6460,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3545,Z7540,Z3545,Z3545⟩⟩,⟨⟨(R Z887 u20 20),Z5224,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1838,Z5982,Z1838,Z1838⟩,⟨Z2767,(R Z6678 u104 104),Z2767,Z2767⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3818,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5312 u127 127),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1905,Z6030,Z1905,Z1905⟩,⟨Z2833,Z6732,Z2833,Z2833⟩⟩,⟨⟨Z291,Z4624,Z291,Z291⟩,⟨(R u121 Z1276 121),Z5454,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2140,Z6182,Z2140,Z2140⟩,⟨(R u121 Z3048 121),Z6961,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z526 76),Z5051,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1479,(R Z5610 u96 96),Z1479,Z1479⟩,⟨Z2432,Z6342,Z2432,Z2432⟩,⟨Z3390,(R Z7315 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5135 u20 20) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1740,Z5777,Z1740,Z1740⟩,⟨(R u99 Z2649 99),(R Z6520 u108 108),(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3609,(R Z7693 u108 108),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1073 u87 87),(R Z5348 u96 96),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z1957,Z6066,Z1957,Z1957⟩,⟨Z2878,(R Z6802 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R Z4916 u20 20) u84 84),(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨Z1337,Z5503,Z1337,Z1337⟩,⟨(R u99 Z2226 99),Z6222,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7068,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5069 u20 20) u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u126 Z1546 126),(R Z5636 u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u64 Z2471 64),(R Z6384 u104 104),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3447,Z7413,Z3447,Z3447⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5162 u20 20) u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1760,(R Z5837 u127 127),Z1760,Z1760⟩,⟨Z2678,Z6568,Z2678,Z2678⟩,⟨Z3674,(R Z7791 u108 108),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4312 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1115,Z5401,Z1115,Z1115⟩,⟨(R u71 Z2019 71),Z6108,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2946 57),Z6884,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4962,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1375,Z5534,Z1375,Z1375⟩,⟨Z2259,Z6258,Z2259,Z2259⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7158 u104 104),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z631,(R (R (R Z5089 u20 20) u84 84) u96 96),Z631,Z631⟩,⟨(R (R Z1605 u87 87) u127 127),Z5665,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u121 Z2542 121),(R Z6430 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3498,Z7512,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5183 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5958,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R Z2716 u84 84),Z6620,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4420 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),Z5429,(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨Z2083,(R Z6150 u104 104),Z2083,Z2083⟩,⟨(R u121 Z2962 121),Z6909,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4990 u96 96) u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1395,Z5578,Z1395,Z1395⟩,⟨(R Z2344 u110 110),Z6304,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3352,(R Z7234 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R Z673 u30 30),(R (R (R Z5116 u20 20) u84 84) u96 96),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1695 65),(R Z5731 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2608,(R Z6474 u104 104),Z2608,Z2608⟩,⟨Z3550,Z7578,Z3550,Z3550⟩⟩,⟨⟨Z908,(R Z5240 u96 96),Z908,Z908⟩,⟨(R u99 Z1854 99),Z5990,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u126 Z2800 126),(R Z6688 u104 104),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3782,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z913 u84 84),Z5261,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1879,Z6006,Z1879,Z1879⟩,⟨(R u126 Z2812 126),(R Z6700 u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z267,(R Z4464 u96 96),Z267,Z267⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),(R Z5435 u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨(R u57 Z2095 57),Z6160,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6922,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z491,Z5012,Z491,Z491⟩,⟨(R (R Z1418 u12 12) u20 20),(R Z5586 u127 127),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2402,Z6314,Z2402,Z2402⟩,⟨Z3372,Z7266,Z3372,Z3372⟩⟩,⟨⟨Z680,(R (R (R Z5121 u20 20) u84 84) u96 96),Z680,Z680⟩,⟨(R u65 Z1704 65),Z5740,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,Z6488,Z2620,Z2620⟩,⟨Z3568,(R Z7592 u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z5326 u127 127),Z1023,Z1023⟩,⟨Z1920,Z6040,Z1920,Z1920⟩,⟨(R Z2849 u23 23),(R Z6744 u108 108),(R Z2849 u23 23),(R Z2849 u23 23)⟩⟩,⟨⟨Z296,Z4704,Z296,Z296⟩,⟨Z1288,Z5466,Z1288,Z1288⟩,⟨(R (R Z2161 u46 46) u58 58),Z6194,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 Z3088 64),Z6995,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R Z545 u67 67),(R Z5056 u127 127),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1490,(R Z5623 u96 96),Z1490,Z1490⟩,⟨Z2449,Z6354,Z2449,Z2449⟩,⟨Z3420,Z7353,Z3420,Z3420⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5142 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1749,Z5800,Z1749,Z1749⟩,⟨Z2657,Z6536,Z2657,Z2657⟩,⟨Z3627,Z7735,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4131 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,Z5356,Z1079,Z1079⟩,⟨(R Z1975 u110 110),(R Z6082 u104 104),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u64 Z2895 64),Z6831,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4932,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1346,(R Z5510 u96 96),Z1346,Z1346⟩,⟨(R u99 Z2235 99),Z6234,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u126 Z3208 126),(R Z7091 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R (R (R Z5075 u20 20) u84 84) u96 96),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1560,(R Z5643 u96 96),Z1560,Z1560⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z6398,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3458,Z7444,Z3458,Z3458⟩⟩,⟨⟨Z799,(R (R Z5169 u20 20) u84 84),Z799,Z799⟩,⟨(R u99 Z1793 99),(R Z5851 u127 127),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2693,(R Z6584 u104 104),Z2693,Z2693⟩,⟨Z3690,(R Z7814 u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4340,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1124,(R Z5416 u127 127),Z1124,Z1124⟩,⟨Z2038,Z6118,Z2038,Z2038⟩,⟨(R u121 Z2951 121),Z6889,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z436,Z4971,Z436,Z436⟩,⟨Z1381,Z5551,Z1381,Z1381⟩,⟨(R Z2268 u12 12),Z6272,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3317,(R Z7167 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z644,(R (R Z5099 u20 20) u84 84),Z644,Z644⟩,⟨(R u64 Z1615 64),(R Z5679 u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2556,Z6440,Z2556,Z2556⟩,⟨Z3506,(R Z7518 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5188 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1831,Z5968,Z1831,Z1831⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6656 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3792,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z917,Z5292,Z917,Z917⟩,⟨Z1894,(R Z6014 u108 108),Z1894,Z1894⟩,⟨(R u126 Z2818 126),Z6712,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z271 u8 8),Z4472,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u57 Z1242 57),(R Z5440 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2119 121),Z6168,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3030 57),Z6936,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z517 u12 12),Z5027,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5595 u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R Z2423 u15 15),Z6328,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3378,(R Z7287 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z689,(R (R (R Z5125 u20 20) u84 84) u96 96),Z689,Z689⟩,⟨Z1724,(R Z5746 u127 127),Z1724,Z1724⟩,⟨(R u99 Z2642 99),Z6500,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3574,Z7596,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3839,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1047 u23 23),Z5338,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1924,Z6048,Z1924,Z1924⟩,⟨Z2854,Z6764,Z2854,Z2854⟩⟩,⟨⟨(R (R (R (R u7 Z317 7) u8 8) u15 15) u23 23),(R (R Z4905 u20 20) u84 84),(R (R (R (R u7 Z317 7) u8 8) u15 15) u23 23),(R (R (R (R u7 Z317 7) u8 8) u15 15) u23 23)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5483,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6202,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3106,(R Z7048 u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5061 u20 20) u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1498,(R Z5629 u96 96),Z1498,Z1498⟩,⟨(R Z2453 u127 127),Z6362,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3427,(R Z7366 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5150 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1753,Z5820,Z1753,Z1753⟩,⟨Z2666,(R Z6550 u104 104),Z2666,Z2666⟩,⟨Z3658,Z7742,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4179 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1104,Z5380,Z1104,Z1104⟩,⟨(R u7 Z1986 7),Z6092,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2917,(R Z6859 u108 108),Z2917,Z2917⟩⟩,⟨⟨(R u1 Z389 1),(R Z4939 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1363,(R Z5516 u96 96),Z1363,Z1363⟩,⟨Z2245,Z6242,Z2245,Z2245⟩,⟨(R u64 Z3221 64),(R Z7114 u108 108),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z618,(R (R Z5081 u20 20) u84 84),Z618,Z618⟩,⟨(R (R Z1578 u15 15) u23 23),(R (R Z5649 u96 96) u127 127),(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,⟨Z2507,Z6408,Z2507,Z2507⟩,⟨Z3472,Z7458,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5173 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1799 99),(R Z5862 u127 127),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2698,Z6592,Z2698,Z2698⟩,Z3696⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4372 u96 96),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1128,Z5420,Z1128,Z1128⟩,⟨Z2047,Z6126,Z2047,Z2047⟩,⟨(R u121 Z2955 121),Z6893,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4979 u96 96),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1388,Z5562,Z1388,Z1388⟩,⟨(R (R Z2318 u46 46) u61 61),Z6284,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3321,Z7192,Z3321,Z3321⟩⟩,⟨⟨Z650,(R (R Z5107 u20 20) u84 84),Z650,Z650⟩,⟨(R u64 Z1626 64),(R Z5692 u127 127),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6452,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3522,(R Z7526 u104 104),Z3522,Z3522⟩⟩,⟨⟨Z882,(R (R (R Z5192 u20 20) u84 84) u127 127),Z882,Z882⟩,⟨Z1835,Z5976,Z1835,Z1835⟩,⟨Z2761,Z6668,Z2761,Z2761⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3801,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z942 u20 20) u23 23),Z5301,(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z1900,Z6022,Z1900,Z1900⟩,⟨Z2827,Z6717,Z2827,Z2827⟩⟩,⟨⟨Z288,Z4548,Z288,Z288⟩,⟨(R u121 Z1270 121),Z5447,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2126 121),Z6176,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3034 57),(R Z6954 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z522 76),(R Z5041 u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5604 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2428,(R Z6336 u108 108),Z2428,Z2428⟩,⟨Z3385,(R Z7302 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z5129 u20 20) u84 84),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1735,Z5759,Z1735,Z1735⟩,⟨Z2646,(R Z6514 u104 104),Z2646,Z2646⟩,⟨Z3593,(R Z7639 u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1067,(R Z5343 u96 96),Z1067,Z1067⟩,⟨Z1937,Z6056,Z1937,Z1937⟩,⟨(R (R Z2875 u87 87) u127 127),Z6794,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4912 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1328,Z5492,Z1328,Z1328⟩,⟨Z2193,(R Z6216 u104 104),Z2193,Z2193⟩,⟨(R (R Z3123 u108 108) u128 128),Z7059,(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5066 u20 20) u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u126 Z1536 126),(R Z5633 u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u64 Z2462 64),Z6378,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3443,(R Z7406 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z5156 u20 20) u84 84) u127 127),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨Z1757,Z5832,Z1757,Z1757⟩,⟨Z2671,Z6560,Z2671,Z2671⟩,⟨Z3666,(R Z7772 u108 108),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4201 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1109,Z5395,Z1109,Z1109⟩,⟨(R u7 Z1997 7),Z6102,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2929 u104 104) u128 128),(R Z6876 u104 104),(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4953 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1370,(R (R Z5520 u96 96) u127 127),Z1370,Z1370⟩,⟨Z2253,Z6252,Z2253,Z2253⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7146,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z624,(R (R Z5086 u20 20) u84 84),Z624,Z624⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),Z5653,(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨(R u121 Z2535 121),Z6418,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3489,Z7502,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5180 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5872 u127 127),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2706,Z6608,Z2706,Z2706⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4405,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1204 u20 20) u23 23),Z5426,(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨(R Z2054 u8 8),Z6138,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u121 Z2959 121),Z6898,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4987 u96 96),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1392,Z5570,Z1392,Z1392⟩,⟨Z2336,Z6296,Z2336,Z2336⟩,⟨Z3328,Z7206,Z3328,Z3328⟩⟩,⟨⟨Z654,(R (R Z5113 u20 20) u84 84),Z654,Z654⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5706 u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2590,Z6462,Z2590,Z2590⟩,⟨Z3546,Z7554,Z3546,Z3546⟩⟩,⟨⟨Z895,Z5227,Z895,Z895⟩,⟨(R Z1842 u35 35),Z5984,(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨Z2769,(R Z6680 u104 104),Z2769,Z2769⟩,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3822,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5313,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1908,Z6032,Z1908,Z1908⟩,⟨Z2836,Z6733,Z2836,Z2836⟩⟩,⟨⟨Z292,Z4636,Z292,Z292⟩,⟨(R u121 Z1277 121),Z5456,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2145,Z6184,Z2145,Z2145⟩,⟨(R u121 Z3058 121),(R Z6978 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z529 76),Z5052,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1481,(R Z5614 u96 96),Z1481,Z1481⟩,⟨Z2434,Z6344,Z2434,Z2434⟩,⟨Z3412,(R Z7316 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5136 u20 20) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1741,Z5786,Z1741,Z1741⟩,⟨(R u99 Z2651 99),Z6522,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3610,(R Z7701 u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4072 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1074,(R Z5349 u96 96),Z1074,Z1074⟩,⟨Z1960,Z6068,Z1960,Z1960⟩,⟨Z2884,Z6808,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4919 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1338,(R Z5505 u127 127),Z1338,Z1338⟩,⟨(R u99 Z2230 99),Z6224,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u126 Z3197 126),Z7072,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R (R Z5070 u20 20) u84 84),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R Z1547 u96 96),(R (R Z5637 u96 96) u127 127),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2472,(R Z6386 u108 108),Z2472,Z2472⟩,⟨Z3449,Z7424,Z3449,Z3449⟩⟩,⟨⟨Z788,(R (R Z5163 u20 20) u84 84),Z788,Z788⟩,⟨Z1761,Z5839,Z1761,Z1761⟩,⟨Z2680,Z6572,Z2680,Z2680⟩,⟨Z3675,(R Z7792 u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4316,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1116,(R Z5402 u127 127),Z1116,Z1116⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6110,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z2947 57),Z6885,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4964,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1376,Z5537,Z1376,Z1376⟩,⟨(R Z2264 u12 12),Z6260,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R (R Z7163 u104 104) u108 108),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z632,(R (R Z5090 u20 20) u84 84),Z632,Z632⟩,⟨Z1611,Z5670,Z1611,Z1611⟩,⟨(R u121 Z2544 121),(R Z6432 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3500,Z7513,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5184 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5960,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R Z2718 u84 84),Z6622,(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3725⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4421 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1224,(R Z5430 u127 127),Z1224,Z1224⟩,⟨(R u57 Z2086 57),(R Z6152 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),Z6911,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4992,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1398,(R Z5580 u127 127),Z1398,Z1398⟩,⟨(R Z2345 u110 110),Z6306,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3353,(R Z7244 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5117 u20 20) u84 84) u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5734,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2610,(R Z6476 u104 104),Z2610,Z2610⟩,⟨Z3551,(R Z7584 u108 108),Z3551,Z3551⟩⟩,⟨⟨Z909,(R Z5243 u96 96),Z909,Z909⟩,⟨Z1860,Z5994,Z1860,Z1860⟩,⟨(R u126 Z2803 126),(R Z6690 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3775⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38215 ok38215)
