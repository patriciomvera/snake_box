import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s33404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 57349) (lf 57349)) (node (lf 15235113123) (lf 105565599039546) (lf 15235113123) (lf 15235113123)) (node (lf 55530505150531) (lf 134700509823002) (lf 55530505150531) (lf 55530505150531)) (node (lf 1099005867797004452) (lf 7969786154746709934100) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 221195) (lf 819740903416971292) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 9150422830154240180278) (lf 1417261) (lf 1417261)) (node (lf 129206375243971) (lf 5460866824533992112136) (lf 129206375243971) (lf 129206375243971)) (node (lf 13503521126143398363182) (lf 7231952423892539605018) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1204243) (lf 105557948628999) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497320592) (lf 8634103152771341254720) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430134419) (lf 7305739390291907379208) (lf 14430134419) (lf 14430134419)) (node (lf 16376365244) (lf 7969876235535350530084) (lf 16376365244) (lf 16376365244))) (node (node (lf 102814874558611) (lf 8855256896282189807644) (lf 102814874558611) (lf 102814874558611)) (node (lf 855787295844221082) (lf 1080989262411513956) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1558297154224275530) (lf 909804095509102604) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227943) (lf 972874282441506864) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335429) (lf 3277151) (lf 1335429) (lf 1335429)) (node (lf 3691307043) (lf 128655746220096) (lf 3691307043) (lf 3691307043)) (node (lf 1026937276964839618) (lf 1103475378200330276) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 57731273498697) (lf 1044916484390387732) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 112710479126669) (lf 981879286095626284) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915728511117) (lf 9150539923744552026166) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713566560397) (lf 7305577260705321746440) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175186152) (lf 765703198936973344) (lf 16175186152) (lf 16175186152))) (node (node (lf 1220629) (lf 128652189450312) (lf 1220629) (lf 1220629)) (node (lf 65425170161703) (lf 116555078336584) (lf 65425170161703) (lf 65425170161703)) (node (lf 9003002018649834406084) (lf 891787498379329544) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3227907) (lf 6789194543922755797030) (lf 3227907) (lf 3227907))) (node (node (lf 1279038238836817932) (lf 8043735265026314502172) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11732417495893935505438) (lf 1103490769484300296) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832853205) (lf 7231952416195958210572) (lf 14832853205) (lf 14832853205)) (node (lf 3457325) (lf 1044936275599687736) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630585349) (lf 3441003) (lf 4630585349) (lf 4630585349)) (node (lf 3825524745) (lf 128656551526476) (lf 3825524745) (lf 3825524745)) (node (lf 44535120453701) (lf 1103509463195516966) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121032777) (lf 8560117995003019984918) (lf 8121032777) (lf 8121032777))) (node (node (lf 647215) (lf 14362435670) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 1053944574500208698) (lf 7449468967) (lf 7449468967)) (node (lf 6375989319) (lf 765686706262507528) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 891820483057057824) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546408279781031942) (lf 1117012563684425818) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135801968320663) (lf 1080989262411497544) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415303) (lf 6493920523659648335884) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260685) (lf 7305793449980110340134) (lf 3260685) (lf 3260685))) (node (node (lf 6375612447) (lf 11543560236) (lf 6375612447) (lf 6375612447)) (node (lf 7084410014100092207262) (lf 1103492968776024076) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1827031) (lf 7305586274501646270484) (lf 1827031) (lf 1827031)) (node (lf 3350935) (lf 7969885260326791331908) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 58827831877675) (lf 125358956118106) (lf 58827831877675) (lf 58827831877675)) (node (lf 57730333810761) (lf 1103490773510832196) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407411962027) (lf 909811792090497050) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7600842271574581133446) (lf 16644137080) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62126769446959) (lf 8412634137495366893632) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396716465226540187664) (lf 7231871349203642138632) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16712130775) (lf 6789167521225479897124) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563844233) (lf 100066027552796) (lf 14563844233) (lf 14563844233)) (node (lf 136352328261814) (lf 1117004865827815500) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426882121) (lf 6272586616372495335436) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293463) (lf 8560172049193664806954) (lf 3293463) (lf 3293463))) (node (node (lf 1297071879269629980) (lf 9150539918246993887276) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 1597507) (lf 1103512760522489876) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 855765297221861396) (lf 7181492323) (lf 7181492323)) (node (lf 3375437) (lf 8191264204709729747014) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548869) (lf 3178841) (lf 548869) (lf 548869)) (node (lf 55528357404707) (lf 117660227125306) (lf 55528357404707) (lf 55528357404707)) (node (lf 55531042086981) (lf 134701583253536) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616135) (lf 7305766418486741418004) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1269899) (lf 963856091224653852) (lf 1269899) (lf 1269899)) (node (lf 26941055082509) (lf 8855301946572114755638) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058124478226456714) (lf 6789032397843495747592) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16175194319) (lf 8560117997202043240474) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570207763) (lf 981890281211904064) (lf 5570207763) (lf 5570207763)) (node (lf 3959873587) (lf 9150639008433912496192) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 8560117987306438590472) (lf 1744981) (lf 1744981)) (node (lf 16040845503) (lf 8191246171619522560036) (lf 16040845503) (lf 16040845503))) (node (node (lf 120409073868947) (lf 864776897207730204) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953559227) (lf 1103458883646619656) (lf 12953559227) (lf 12953559227)) (node (lf 122610379350219) (lf 6272631652368769122316) (lf 122610379350219) (lf 122610379350219)) (node (lf 3424553) (lf 8781505964177399201848) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1597575) (lf 3375461) (lf 1597575) (lf 1597575)) (node (lf 819750800901554310) (lf 14227767368) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412670172895966150788) (lf 1103490771363348516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500755017) (lf 7010456384819777716246) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112711552835717) (lf 12214255627) (lf 112711552835717) (lf 112711552835717)) (node (lf 846773498580123788) (lf 1080963973644075062) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 112713499443340) (lf 8559955857719852957704) (lf 112713499443340) (lf 112713499443340)) (node (lf 974947) (lf 891803990382395424) (lf 974947) (lf 974947))) (node (node (lf 10182981046450943836164) (lf 1053954472319729740) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 981902372551442504) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 8781541966586139164680) (lf 1761367) (lf 1761367)) (node (lf 3350935) (lf 7010591501604692099110) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186381) (lf 9150566931048665137180) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691405487) (lf 1103509461182251016) (lf 106115691405487) (lf 106115691405487)) (node (lf 1810637) (lf 8560117989505461846028) (lf 1810637) (lf 1810637)) (node (lf 3359031) (lf 8781695115361749106744) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 3288637449) (lf 119860995244116) (lf 3288637449) (lf 3288637449)) (node (lf 48933703852103) (lf 1103509463866605616) (lf 48933703852103) (lf 48933703852103)) (node (lf 16108036324) (lf 7969876227838769135638) (lf 16108036324) (lf 16108036324))) (node (node (lf 1302673) (lf 15301959780) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 9150666026733141884986) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 891787497707929608) (lf 14966972619) (lf 14966972619)) (node (lf 1108019663920054450) (lf 108857020432416) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12282224791) (lf 128652189450342) (lf 12282224791) (lf 12282224791)) (node (lf 9076626847213796245654) (lf 136347495743560) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068487) (lf 7305577262904345001996) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211535) (lf 8560172046994641551398) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 7527136367765052981292) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 1103512759985618956) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245099679) (lf 6272586620770541846548) (lf 122610245099679) (lf 122610245099679)) (node (lf 3342661) (lf 909834882237677636) (lf 3342661) (lf 3342661)))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 102816082665643) (lf 136354072559706) (lf 102816082665643) (lf 102816082665643)) (node (lf 99135754527527676485877828) (lf 134703462613062) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 130857656139946) (lf 6272631660065350516762) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 3288473613) (lf 1026920777309929483) (lf 3288473613) (lf 3288473613)) (node (lf 7583834161) (lf 7896161332227578953792) (lf 7583834161) (lf 7583834161)) (node (lf 6107603027) (lf 6494019600652427411464) (lf 6107603027) (lf 6107603027)) (node (lf 16577650871) (lf 792723699739787300) (lf 16577650871) (lf 16577650871))) (node (node (lf 118757323341960) (lf 112160655638556) (lf 118757323341960) (lf 118757323341960)) (node (lf 32439015923739) (lf 8855401042256591503444) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384981) (lf 7231817308207136849932) (lf 14564384981) (lf 14564384981)) (node (lf 3244315) (lf 8781541985277836836906) (lf 3244315) (lf 3244315))) (node (node (lf 1335331) (lf 102266795671606) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 1103483073842315286) (lf 13356277955) (lf 13356277955)) (node (lf 15772442819) (lf 81369229426708) (lf 15772442819) (lf 15772442819)) (node (lf 3178833) (lf 999907975236288582) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286731) (lf 3359067) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 136351925076026) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681115943860034904068) (lf 134703462531104) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 65428391780423) (lf 7453376399873705295892) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 42334217805837) (lf 1116978478555529244) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351106279510409228) (lf 981884780365283382) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 44535388921925) (lf 5534689829625983565832) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080995317913600174) (lf 7969876230037792391194) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 12013707411) (lf 112155286896647) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 1026932871938015304) (lf 12550824099) (lf 12550824099)) (node (lf 12544182333624451366932) (lf 855758701360300040) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 15973728446) (lf 6789167522324991524902) (lf 15973728446) (lf 15973728446))) (node (node (lf 8043618171440365453450) (lf 981870486714122268) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559197) (lf 134699301470216) (lf 12953559197) (lf 12953559197)) (node (lf 122610245066907) (lf 6789149493632830849036) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195179) (lf 8560172056890246201400) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3506533) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 835656) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98530627489893313900199942) (lf 1103503965503078436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454227529) (lf 6272631657866327261206) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7527046280383705464964) (lf 12885426187) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 8855301948771138011194) (lf 3288719403) (lf 3288719403)) (node (lf 1695823) (lf 7231799291609604079624) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 96762392346656) (lf 679987) (lf 679987))) (node (node (lf 10537312389) (lf 116557293076564) (lf 10537312389) (lf 10537312389)) (node (lf 135802505339063) (lf 1080981565829988424) (lf 135802505339063) (lf 135802505339063)) (node (lf 47834326425623) (lf 1044909887320621064) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178761) (lf 828753596270444582) (lf 3178761) (lf 3178761))) (node (node (lf 990895282651873428) (lf 102266124582956) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575599) (lf 1103466580496564236) (lf 12953575599) (lf 12953575599)) (node (lf 14832738461) (lf 8560172032700990390284) (lf 14832738461) (lf 14832738461)) (node (lf 3440955) (lf 8560172060188781084734) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074084997) (lf 3457393) (lf 11074084997) (lf 11074084997)) (node (lf 7046733833) (lf 131955623329876) (lf 7046733833) (lf 7046733833)) (node (lf 48933166964745) (lf 1103492971728814136) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925227) (lf 8560181045397803286550) (lf 1925227) (lf 1925227))) (node (node (lf 1433739) (lf 15704580202) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 981890277923422272) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 6493992579054663139336) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 111056043720736) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551422750854) (lf 1080992562758418538) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543159) (lf 8043735291414593568844) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061571270) (lf 8191020978444014092300) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326223) (lf 8191246172719034187814) (lf 3326223) (lf 3326223))) (node (node (lf 12819095707) (lf 954857684640268332) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421873) (lf 1103473178103300116) (lf 106115691421873) (lf 106115691421873)) (node (lf 14899970264) (lf 7305604288900155785236) (lf 14899970264) (lf 14899970264)) (node (lf 3260743) (lf 999906875724660804) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (node (lf 102816082649251) (lf 136354743648356) (lf 102816082649251) (lf 102816082649251)) (node (lf 58829979623499) (lf 1103509465611436106) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 6272640667264605274138) (lf 1957999) (lf 1957999))) (node (node (lf 5435957257) (lf 1116992772475125814) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607919) (lf 8043744292016778559552) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839151123) (lf 6789194527430081380360) (lf 5839151123) (lf 5839151123)) (node (lf 136904835801273) (lf 828752496758816804) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 118759605043336) (lf 10469818396) (lf 118759605043336) (lf 118759605043336)) (node (lf 105016045559979) (lf 9150639019429028773972) (lf 105016045559979) (lf 105016045559979)) (node (lf 16711885015) (lf 7969687071156861091852) (lf 16711885015) (lf 16711885015)) (node (lf 3473693) (lf 7969849220534656024624) (lf 3473693) (lf 3473693))) (node (node (lf 11208532131) (lf 116560447045686) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 134700241387542) (lf 13624729795) (lf 13624729795)) (node (lf 1603338648727339076) (lf 8560027921910960783380) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3293521) (lf 999910174259544138) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 117660629778496) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 134705073340448) (lf 125908377247941) (lf 125908377247941)) (node (lf 108203214755541699262988326) (lf 8781541973183208931348) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 81000834017453136398098442) (lf 819749699509993516) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 103915460059301) (lf 1080963973643829302) (lf 103915460059301) (lf 103915460059301)) (node (lf 1495239061920104460) (lf 6493920521460625080328) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856716849) (lf 1044919782925271066) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161207443) (lf 116557561364552) (lf 14161207443) (lf 14161207443)) (node (lf 34638441930775) (lf 1117004865827602504) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311307530389) (lf 7969876220142187741192) (lf 119311307530389) (lf 119311307530389)) (node (lf 925761) (lf 7453250308979743342630) (lf 925761) (lf 925761))) (node (node (lf 18143888236557) (lf 1116978477548503068) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244535) (lf 1103478674856214536) (lf 35738356244535) (lf 35738356244535)) (node (lf 999920078253801626) (lf 8560054939110678544396) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326251) (lf 8560181064089500958776) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1089541) (lf 3424615) (lf 1089541) (lf 1089541)) (node (lf 7046750245) (lf 117661435084876) (lf 7046750245) (lf 7046750245)) (node (lf 113263053914246) (lf 1103478676869480486) (lf 113263053914246) (lf 113263053914246)) (node (lf 7047258185) (lf 6789149499130388987926) (lf 7047258185) (lf 7047258185))) (node (node (lf 385041) (lf 13691347020) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 963872580610621498) (lf 3154468903) (lf 3154468903)) (node (lf 7449747535) (lf 6272586614173472079880) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 972878680487821344) (lf 2007251) (lf 2007251))) (node (node (lf 1237015) (lf 1026940568519524363) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 1080983764853276744) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151126) (lf 666609712812425228) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326217) (lf 8781478932684030279718) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 116559775957036) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 1103475376589717516) (lf 12819325103) (lf 12819325103)) (node (lf 1576312102153994270) (lf 7969903243938975268876) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3162431) (lf 8560181067388035842110) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13221601413) (lf 3424627) (lf 13221601413) (lf 13221601413)) (node (lf 7046897673) (lf 14362132566) (lf 7046897673) (lf 7046897673)) (node (lf 44535120437257) (lf 1103509464403476536) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630363545428901930) (lf 828746997589868570) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695879) (lf 16107266160) (lf 1695879) (lf 1695879)) (node (lf 8781505959783715651750) (lf 1080969471201968192) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843385361) (lf 6272640657369000624136) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986798679) (lf 6789149506826970382372) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416376969) (lf 7084324429206577840156) (lf 12416376969) (lf 12416376969)) (node (lf 12953526455) (lf 9150548943038434689100) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061472918) (lf 7231799293808627335180) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162391) (lf 6789194546121779052586) (lf 3162391) (lf 3162391))) (node (node (lf 14966841503) (lf 1080958476085690412) (lf 14966841503) (lf 14966841503)) (node (lf 106115624304824) (lf 1103489670777962516) (lf 106115624304824) (lf 106115624304824)) (node (lf 1802456) (lf 738671705165398036) (lf 1802456) (lf 1802456)) (node (lf 3162443) (lf 8781623064364780814404) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9731907717) (lf 112159246352395) (lf 9731907717) (lf 9731907717)) (node (lf 8633859947400709554314) (lf 131957099724906) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99740291233317385788735498) (lf 134706147213392) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856897071) (lf 8560036932408750424090) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9731940489) (lf 102263910350906) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607889) (lf 8412697187890150195264) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916739) (lf 792708306576998408) (lf 14295916739) (lf 14295916739)) (node (lf 1121530463204868280) (lf 7305766427282834440228) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 85231410240267290920763402) (lf 7527091322972686172188) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276699) (lf 1117010363385954390) (lf 105015911276699) (lf 105015911276699)) (node (lf 2040025) (lf 828739301008474124) (lf 2040025) (lf 2040025)) (node (lf 3211553) (lf 7453376415266868084784) (lf 3211553) (lf 3211553))) (node (node (lf 11476983971) (lf 12214648886) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 1103472078994309146) (lf 15235375299) (lf 15235375299)) (node (lf 128108474425541) (lf 747678907372978196) (lf 128108474425541) (lf 128108474425541)) (lf 3424597))))) (node (node (node (node (node (lf 90117) (lf 3408215) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 12482838586) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734412161093) (lf 1103509462390210586) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099004218327990436) (lf 7305739396888977145876) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 352267) (lf 837755301926486044) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 864791188845625398) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314784459) (lf 5682227753418909384712) (lf 129207314784459) (lf 129207314784459)) (node (lf 13503516619794991923246) (lf 7305739400187512029210) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1543675923) (lf 105557948629003) (lf 1543675923) (lf 1543675923)) (node (lf 1080969475564880016) (lf 1080969471202213952) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14698569923) (lf 7453313342881852227592) (lf 14698569923) (lf 14698569923)) (node (lf 16577847519) (lf 7453376408669798318116) (lf 16577847519) (lf 16577847519))) (node (node (lf 120409073885339) (lf 9150404801462079504412) (lf 120409073885339) (lf 120409073885339)) (node (lf 855787295844155546) (lf 1117018059967348836) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1558297154224275482) (lf 76971182915596) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260711) (lf 1044931877553176624) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 3691372583) (lf 131954281152576) (lf 3691372583) (lf 3691372583)) (node (lf 954875284410613892) (lf 1103483074781839396) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7047274597) (lf 1071938082557263892) (lf 7047274597) (lf 7047274597))) (node (node (lf 112711552868493) (lf 94567328956460) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460010125) (lf 9150548930943806783542) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849485) (lf 7453151213295266594824) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507124957360) (lf 828753594659684384) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 46731190509587) (lf 131950724382792) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730989123407855654) (lf 1053958868151468104) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834406036) (lf 7969885227341442498568) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3285391) (lf 7010555472807673069606) (lf 3285391) (lf 3285391))) (node (node (lf 1279039888305586188) (lf 9150539909450900865052) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11732417495893667069982) (lf 1103492968507588616) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832853197) (lf 7305739392490930634764) (lf 14832853197) (lf 14832853197)) (node (lf 3522861) (lf 1071957873766563896) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1409392645) (lf 3457387) (lf 1409392645) (lf 1409392645)) (node (lf 7046897703) (lf 131955086458956) (lf 7046897703) (lf 7046897703)) (node (lf 48933166964805) (lf 1103512761730449446) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905372803301) (lf 8781478923887937257494) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 81605370723245044590002182) (lf 14630469643) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 1080966172667084858) (lf 7449600047) (lf 7449600047)) (node (lf 7449731143) (lf 828737101985218568) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 107757508788256) (lf 1859795) (lf 1859795))) (node (node (lf 10671546515) (lf 125353654534244) (lf 10671546515) (lf 10671546515)) (node (lf 7010591510958326464662) (lf 1117018059967332424) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 6789068428839538032652) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293453) (lf 7453367402570055188518) (lf 3293453) (lf 3293453))) (node (node (lf 2080595991) (lf 128654404042796) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 134699570298892) (lf 1581121) (lf 1581121)) (node (lf 1827023) (lf 675621313334919188) (lf 1827023) (lf 1827023)) (node (lf 3547567) (lf 8191246189211708604484) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3375481) (lf 73735) (lf 73735)) (node (lf 90067113590792198824411146) (lf 14630568026) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933703852041) (lf 134703328395332) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411765419) (lf 84667764310042) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187857) (lf 837769595577647158) (lf 1187857) (lf 1187857)) (node (lf 4362477613) (lf 8633995066380284166208) (lf 4362477613) (lf 4362477613)) (node (lf 12396716465226405969936) (lf 7305658325498614562824) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16712130743) (lf 7010528450110397169700) (lf 16712130743) (lf 16712130743))) (node (node (lf 14564139157) (lf 102265050841116) (lf 14564139157) (lf 14564139157)) (node (lf 1531963) (lf 9150639015030982262860) (lf 1531963) (lf 1531963)) (node (lf 66526426865737) (lf 6493947545257412608012) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326231) (lf 7453376411968333201450) (lf 3326231) (lf 3326231))) (node (node (lf 10625612834976808796176) (lf 9150566939844758159404) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4765294659) (lf 134700240994326) (lf 4765294659) (lf 4765294659)) (node (lf 15772459235) (lf 882786895388737556) (lf 15772459235) (lf 15772459235)) (node (lf 3391821) (lf 8560199086184591867974) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 155655) (lf 3211609) (lf 155655) (lf 155655)) (node (lf 3020201989) (lf 119859250413626) (lf 3020201989) (lf 3020201989)) (node (lf 55530505150469) (lf 134702522892320) (lf 55530505150469) (lf 55530505150469)) (node (lf 61029942616103) (lf 7305793440084505690132) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1400971) (lf 981870490002604060) (lf 1400971) (lf 1400971)) (node (lf 11068262641749675245580) (lf 918834384642572342) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8634058123378647646346) (lf 7305541231908302716936) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194287) (lf 8781478926086960513050) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812127763) (lf 1026926277485690944) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 9150666030031676768320) (lf 12550856883) (lf 12550856883)) (node (lf 48933972254741) (lf 8781478916191355863048) (lf 48933972254741) (lf 48933972254741)) (node (lf 16510730462) (lf 8781541981979301953572) (lf 16510730462) (lf 16510730462))) (node (node (lf 6862900449933387776138) (lf 8855301932278463594524) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685107373) (lf 1103463281693196296) (lf 12685107373) (lf 12685107373)) (node (lf 122610379350171) (lf 6493992581253686394892) (lf 122610379350171) (lf 122610379350171)) (node (lf 3457321) (lf 7305793459875714990136) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1204363) (lf 3391845) (lf 1204363) (lf 1204363)) (node (lf 95668720124038) (lf 14362001480) (lf 95668720124038) (lf 95668720124038)) (node (lf 1026937276964839556) (lf 1103492970386636836) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 8121032807) (lf 855766396733489174) (lf 8121032807) (lf 8121032807))) (node (node (lf 112711552966797) (lf 12482723851) (lf 112711552966797) (lf 112711552966797)) (node (lf 846771849111306380) (lf 1116992771199909942) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120960038027404) (lf 8781316786604770230280) (lf 120960038027404) (lf 120960038027404)) (node (lf 974931) (lf 91264834125856) (lf 974931) (lf 974931))) (node (node (lf 1243039678052057092) (lf 1080976070084001868) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 101717107957911) (lf 1026938369496236104) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232775721031) (lf 909801896888844296) (lf 52232775721031) (lf 52232775721031)) (node (lf 3482023) (lf 7231952430489609371686) (lf 3482023) (lf 3482023))) (node (node (lf 103914386137229) (lf 1080949679992913948) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691405471) (lf 1103512759717183496) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810589) (lf 8560145011103226118156) (lf 1810589) (lf 1810589)) (node (lf 3424567) (lf 7305793463174249873470) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3309935) (lf 4630683653) (lf 4630683653)) (node (lf 7046832165) (lf 125358553464916) (lf 7046832165) (lf 7046832165)) (node (lf 57729796874311) (lf 1103486374658949176) (lf 57729796874311) (lf 57729796874311)) (node (lf 16644907236) (lf 8560172038198548529174) (lf 16644907236) (lf 16644907236))) (node (node (lf 1433745) (lf 1106022) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 918839882200711232) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 74772159660040) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 972886377069330464) (lf 2040053) (lf 2040053))) (node (node (lf 14429708439) (lf 131950724382822) (lf 14429708439) (lf 14429708439)) (node (lf 9076653869361651826838) (lf 1080992560946430024) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976533143) (lf 7453151215494289850380) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244303) (lf 7453376409769309945894) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 8855301941074556616748) (lf 6375596055) (lf 6375596055)) (node (lf 4362592289) (lf 1103466581033435156) (lf 4362592289) (lf 4362592289)) (node (lf 14967038159) (lf 6789095454835348815892) (lf 14967038159) (lf 14967038159)) (node (lf 3162439) (lf 7969903274725300846660) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122439) (lf 3473785) (lf 1122439) (lf 1122439)) (node (lf 129204361732267) (lf 15301656676) (lf 129204361732267) (lf 129204361732267)) (node (lf 1663051) (lf 1103509465343000646) (lf 1663051) (lf 1663051)) (node (lf 130857655943338) (lf 6493992588950267789338) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 5435957261) (lf 1026920779927552054) (lf 5435957261) (lf 5435957261)) (node (lf 91882494649641645491191824) (lf 8043735284817523802176) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5704933395) (lf 6789167505832317108232) (lf 5704933395) (lf 5704933395)) (node (lf 2039929) (lf 7969786163542802956324) (lf 2039929) (lf 2039929))) (node (node (lf 118759605059732) (lf 116558702215196) (lf 118759605059732) (lf 118759605059732)) (node (lf 1414164371814629418) (lf 9150548947436481200212) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14564384981) (lf 7305604284502109274124) (lf 14564384981) (lf 14564384981)) (node (lf 3277083) (lf 7305739412282139934768) (lf 3277083) (lf 3277083))) (node (node (lf 2617548835) (lf 105565330604086) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 1103486372377247766) (lf 13624713411) (lf 13624713411)) (node (lf 15772442787) (lf 972858889278324756) (lf 15772442787) (lf 15772442787)) (node (lf 3211601) (lf 1044943972181082182) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548875) (lf 3391835) (lf 548875) (lf 548875)) (node (lf 125905692565637) (lf 12885491776) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289283) (lf 134703730999328) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 891794095449096212) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 80999653353768227677749252) (lf 1116978478823964700) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 1026920777310076982) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 5682263782215928414216) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974385) (lf 8560172040397571784730) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 112159514787912) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 112157031759944) (lf 12550824083) (lf 12550824083)) (node (lf 1531270608053633044) (lf 8191210127429340741640) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 135255903944894) (lf 7010528451209908797478) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 8043618172539877081226) (lf 1026906483658915868) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12684992669) (lf 1103472077786349576) (lf 12684992669) (lf 12684992669)) (node (lf 122610245001371) (lf 6789167508031340363788) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244331) (lf 7453376419664914595896) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3539301) (lf 1597587) (lf 1597587)) (node (lf 3288653861) (lf 15704342600) (lf 3288653861) (lf 3288653861)) (node (lf 98531217785703672605851654) (lf 1103509463061299236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584161893) (lf 6789140491931134230550) (lf 7584161893) (lf 7584161893))) (node (node (lf 7527046286980976582794) (lf 12886040640) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 9150449853951027707962) (lf 3288719399) (lf 3288719399)) (node (lf 5436465227) (lf 7305586267904576503816) (lf 5436465227) (lf 5436465227)) (node (lf 1666396739890462770) (lf 972874282441244704) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14295474325) (lf 1080980468130512980) (lf 14295474325) (lf 14295474325)) (node (lf 101717107859607) (lf 1026940568519524424) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641372183) (lf 8560262102494514708488) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 7969822193439333613606) (lf 3211529) (lf 3211529))) (node (node (lf 990895282651873420) (lf 105564659515436) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575583) (lf 134699569905676) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 7453376395475658784780) (lf 1826911) (lf 1826911)) (node (lf 3473723) (lf 7453376422963449479230) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 3825606665) (lf 136353669906516) (lf 3825606665) (lf 3825606665)) (node (lf 57729259986953) (lf 134702523088952) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076604459) (lf 738675003700281370) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695883) (lf 15704612970) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 1026926274868215872) (lf 12819226791) (lf 12819226791)) (node (lf 1071978770998051014) (lf 6789140484234552836104) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147495) (lf 118753162035232) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659209) (lf 1117021359777448042) (lf 10134659209) (lf 10134659209)) (node (lf 66524816023607) (lf 8855392030659290234956) (lf 66524816023607) (lf 66524816023607)) (node (lf 8191327264458147414166) (lf 8559955859918876213260) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178773) (lf 8560181054193896308774) (lf 3178773) (lf 3178773))) (node (node (lf 14966579355) (lf 981879282807144492) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389105) (lf 1103475377126588436) (lf 106115691389105) (lf 106115691389105)) (node (lf 14899970264) (lf 7453178241490100633620) (lf 14899970264) (lf 14899970264)) (node (lf 3293511) (lf 1044942872669454404) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 15704342630) (lf 129205167055019) (lf 129205167055019)) (node (lf 99739700883462732043010058) (lf 134704670638160) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856929895) (lf 6789149501329412243482) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288604689) (lf 864793392365174842) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766673) (lf 8412679173491640680512) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107586579) (lf 7010555456314998652936) (lf 6107586579) (lf 6107586579)) (node (lf 1121531563521933528) (lf 7969822192339821985828) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1269787) (lf 128653330300956) (lf 1269787) (lf 1269787)) (node (lf 105016045559963) (lf 8855419057754612645974) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711885013) (lf 738667307118886924) (lf 16711885013) (lf 16711885013)) (node (lf 3490077) (lf 7305793455477668479024) (lf 3490077) (lf 3490077))) (node (node (lf 11476967587) (lf 117659958689846) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 1103509462121775126) (lf 14161600707) (lf 14161600707)) (node (lf 1603338648727339044) (lf 6789149498030877360148) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3342673) (lf 1044953867785797712) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1106053) (lf 3539291) (lf 1106053) (lf 1106053)) (node (lf 125355399856260) (lf 119859653066816) (lf 125355399856260) (lf 125355399856260)) (node (lf 117111747289221) (lf 134705744511008) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 909808493958610964) (lf 1908841) (lf 1908841))) (node (node (lf 86321394720901) (lf 837764098019508268) (lf 86321394720901) (lf 86321394720901)) (node (lf 95119232770189) (lf 1116992771199664182) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495237412451287052) (lf 6789068426640514777096) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129454063665) (lf 765702099425329184) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013756563) (lf 117653516124167) (lf 12013756563) (lf 12013756563)) (node (lf 31339772698647) (lf 963886874261880904) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510599237829) (lf 8191237149027105013768) (lf 121510599237829) (lf 121510599237829)) (node (lf 3162371) (lf 765703201487142950) (lf 3162371) (lf 3162371))) (node (node (lf 15944730714125) (lf 918820092736274460) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356211759) (lf 1103483072902791176) (lf 35738356211759) (lf 35738356211759)) (node (lf 990912328639266970) (lf 792710505600253964) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3375405) (lf 8781541992974418231352) (lf 3375405) (lf 3375405)))) (node (node (node (lf 872488965) (lf 3457383) (lf 872488965) (lf 872488965)) (node (lf 3825606695) (lf 119860458373196) (lf 3825606695) (lf 3825606695)) (node (lf 117661100425350) (lf 1103483074916057126) (lf 117661100425350) (lf 117661100425350)) (node (lf 66528037642313) (lf 7305658333195195957270) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 647185) (lf 14227767307) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 981886979388538938) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 6789095448238279049224) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 1044936275599491104) (lf 2007219) (lf 2007219))) (node (node (lf 10256632915856606773254) (lf 1026940571136852058) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642742935) (lf 1117012562409111624) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748167) (lf 6051198665889813790732) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178765) (lf 7305766428382346068006) (lf 3178765) (lf 3178765))) (node (node (lf 2214846491) (lf 117659287601196) (lf 2214846491) (lf 2214846491)) (node (lf 12819325087) (lf 1103483073171226636) (lf 12819325087) (lf 12819325087)) (node (lf 14967070935) (lf 972854491232206860) (lf 14967070935) (lf 14967070935)) (node (lf 3244351) (lf 972881979022901310) (lf 3244351) (lf 3244351)))) (node (node (node (lf 11074183301) (lf 3473779) (lf 11074183301) (lf 11074183301)) (node (lf 10920940896786848202788) (lf 128657222615126) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 57730333745221) (lf 1103512762938409016) (lf 57730333745221) (lf 57730333745221)) (node (lf 1630361895557480490) (lf 855768595756744730) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1433759) (lf 16643981319) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 1116998268757803072) (lf 1450033) (lf 1450033)) (node (lf 12396576851988690042896) (lf 6494001586253917896712) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986798647) (lf 7305658340891777351716) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563860617) (lf 774704902646890524) (lf 14563860617) (lf 14563860617)) (node (lf 136902151184567) (lf 981896875798642764) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777753) (lf 675616915288408076) (lf 1777753) (lf 1777753)) (node (lf 3211543) (lf 7305739408983605051434) (lf 3211543) (lf 3211543))) (node (node (lf 35736342749213) (lf 1116987273641525292) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115624304816) (lf 1103492969312894996) (lf 106115624304816) (lf 106115624304816)) (node (lf 1859683) (lf 747678904554356756) (lf 1859683) (lf 1859683)) (node (lf 3195211) (lf 8560289157077627813956) (lf 3195211) (lf 3195211)))) (node (node (node (lf 79174032212100) (lf 117656804573195) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633913991695816810634) (lf 136355146301546) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 113813212455107) (lf 1103509466550960216) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076833839) (lf 6789167515727921758234) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 11879456909) (lf 1053944576715079738) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 8855419045659984740416) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916691) (lf 8560081958509419560968) (lf 14295916691) (lf 14295916691)) (node (lf 2007261) (lf 8560145024297365651492) (lf 2007261) (lf 2007261))) (node (node (lf 85232590831888008332066826) (lf 7822239228152575868956) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911211163) (lf 9150639020528540401750) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 855760899175350284) (lf 1794139) (lf 1794139)) (node (lf 3244321) (lf 891809488611885104) (lf 3244321) (lf 3244321))) (node (node (lf 12013854883) (lf 128655075131446) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 1103473178505953306) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474425509) (lf 7969741118750436147220) (lf 128108474425509) (lf 128108474425509)) (lf 3473749))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 112162668904506) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 134701180551200) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099005867796758692) (lf 828743700665794580) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 614411) (lf 918820095219302428) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 7896071254737473241142) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043708269824413548682) (lf 630578716770140168) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194347) (lf 7453313352777456877594) (lf 16175194347) (lf 16175194347))) (node (node (lf 1812111379) (lf 105562444988480) (lf 1812111379) (lf 1812111379)) (node (lf 1080969475564863632) (lf 1116998268758048832) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14698569875) (lf 828737103596027912) (lf 14698569875) (lf 14698569875)) (node (lf 16577847487) (lf 891802891542118436) (lf 16577847487) (lf 16577847487))) (node (node (lf 102815008776339) (lf 864776895194464284) (lf 102815008776339) (lf 102815008776339)) (node (lf 846779546229620890) (lf 9150666049822886068324) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1558297154224209946) (lf 972854491231813644) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309863) (lf 7969849224932702535736) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204359) (lf 3342687) (lf 1204359) (lf 1204359)) (node (lf 6912663591) (lf 136352327729216) (lf 6912663591) (lf 6912663591)) (node (lf 1026932878448541828) (lf 1103486373316771876) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454243913) (lf 693636808134836246) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 95118293049477) (lf 1116987274916986924) (lf 95118293049477) (lf 95118293049477)) (node (lf 846773498580123812) (lf 9150566945342316298294) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121509793800333) (lf 666607517010395144) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175186096) (lf 855775192826560544) (lf 16175186096) (lf 16175186096))) (node (node (lf 46731190509573) (lf 136348770959432) (lf 46731190509573) (lf 46731190509573)) (node (lf 93696104703966975552176150) (lf 1080980466318344264) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002017000365523092) (lf 8191246156226359771144) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3318163) (lf 7305703377987562766374) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 8043744272225569259548) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732412989545260630046) (lf 134699301863432) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832853149) (lf 7453313345080875483148) (lf 14832853149) (lf 14832853149)) (node (lf 3178801) (lf 8560262128882793775160) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483134469) (lf 3506539) (lf 2483134469) (lf 2483134469)) (node (lf 7046750217) (lf 136353133035596) (lf 7046750217) (lf 7046750217)) (node (lf 57729259987013) (lf 1103483075184492586) (lf 57729259987013) (lf 57729259987013)) (node (lf 136355549880548) (lf 7305793441184017317910) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 1187979) (lf 14630871130) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 1116994970222919738) (lf 11879702699) (lf 11879702699)) (node (lf 7449862223) (lf 855758700152094728) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 999906875724562464) (lf 1859763) (lf 1859763))) (node (node (lf 12282159251) (lf 1053967664244621323) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 128649974825032) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976631495) (lf 7010429357724455305228) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326221) (lf 882796791798988838) (lf 3326221) (lf 3326221))) (node (node (lf 4228112411) (lf 131952938975276) (lf 4228112411) (lf 4228112411)) (node (lf 35738356228145) (lf 1103503963892465676) (lf 35738356228145) (lf 35738356228145)) (node (lf 1826975) (lf 6051225691885624573972) (lf 1826975) (lf 1826975)) (node (lf 3178821) (lf 8560181070686570725444) (lf 3178821) (lf 3178821)))) (node (node (node (lf 188423) (lf 3408249) (lf 188423) (lf 188423)) (node (lf 90068884478223274941366282) (lf 128657491050586) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874249) (lf 1103500669115629636) (lf 57729796874249) (lf 57729796874249)) (node (lf 129207851638955) (lf 972862187813208090) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1140957193) (lf 918834388870463542) (lf 1140957193) (lf 1140957193)) (node (lf 7583703085) (lf 8855355995265201438784) (lf 7583703085) (lf 7583703085)) (node (lf 1728595) (lf 747672310303211528) (lf 1728595) (lf 1728595)) (node (lf 2023639) (lf 6789194542823244169252) (lf 2023639) (lf 2023639))) (node (node (lf 14564139145) (lf 105563585773596) (lf 14564139145) (lf 14564139145)) (node (lf 34638576115739) (lf 8412679184486756958292) (lf 34638576115739) (lf 34638576115739)) (node (lf 1549287205854937160) (lf 6789095450437302304780) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3162395) (lf 891806190077001770) (lf 3162395) (lf 3162395))) (node (node (lf 1297071879269629968) (lf 8855464070661142249516) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 5033730115) (lf 1103473178237517846) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 891794094777696276) (lf 15369789635) (lf 15369789635)) (node (lf 3457357) (lf 8781560015069509140550) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548871) (lf 3227993) (lf 548871) (lf 548871)) (node (lf 6778363941) (lf 125356808634426) (lf 6778363941) (lf 6778363941)) (node (lf 97926090784102505085681668) (lf 134702925594656) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273252903) (lf 7453367392674450538516) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1663115) (lf 1053928084040663068) (lf 1663115) (lf 1663115)) (node (lf 1351106279510458380) (lf 954863182198407222) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8634058124478159274122) (lf 7453115184498247565320) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 7305793443383040573466) (lf 16040943823) (lf 16040943823))) (node (node (lf 10134659219) (lf 1053947875249963072) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 954875276826345544) (lf 12282388643) (lf 12282388643)) (node (lf 1531272257522516036) (lf 7231979435594699227144) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16510730430) (lf 972867685371740196) (lf 16510730430) (lf 16510730430))) (node (node (lf 8043492070650799079562) (lf 918820090991411228) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685107357) (lf 1103464381204840456) (lf 12685107357) (lf 12685107357)) (node (lf 121510733373595) (lf 8560027917512914272268) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522857) (lf 7453367412465659838520) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335435) (lf 3424613) (lf 1335435) (lf 1335435)) (node (lf 100066766635142) (lf 14630469704) (lf 100066766635142) (lf 100066766635142)) (node (lf 1630279) (lf 134701180911652) (lf 1630279) (lf 1630279)) (node (lf 7047274569) (lf 891795194289324054) (lf 7047274569) (lf 7047274569))) (node (node (lf 6346382602072256233604) (lf 12483387450) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 846773498580074636) (lf 864793387868880954) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990904631520952460) (lf 6272568599774962565128) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974899) (lf 891806189405683744) (lf 974899) (lf 974899))) (node (node (lf 10537312403) (lf 1117004865827602439) (lf 10537312403) (lf 10537312403)) (node (lf 105015777091751) (lf 117654589980744) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775720983) (lf 972852292208951304) (lf 52232775720983) (lf 52232775720983)) (node (lf 3514795) (lf 7305739406784581795878) (lf 3514795) (lf 3514795))) (node (node (lf 846763051944411276) (lf 9150638988642703196188) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575611) (lf 1103463281961631756) (lf 12953575611) (lf 12953575611)) (node (lf 14832804045) (lf 7305793435686459179020) (lf 14832804045) (lf 14832804045)) (node (lf 3359035) (lf 882809985938522174) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (node (lf 3825508361) (lf 14227914836) (lf 3825508361) (lf 3825508361)) (node (lf 44535120453641) (lf 1103489673193881656) (lf 44535120453641) (lf 44535120453641)) (node (lf 16644964585) (lf 891795194960723990) (lf 16644964585) (lf 16644964585))) (node (node (lf 1695889) (lf 835595) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 954868679756546112) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 6125057697579801018376) (lf 14966972615) (lf 14966972615)) (node (lf 2007269) (lf 1044943972181000224) (lf 2007269) (lf 2007269))) (node (node (lf 14429905047) (lf 136348502524006) (lf 14429905047) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 1117021358502264904) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068439) (lf 666609716033650700) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260687) (lf 891803991053746214) (lf 3260687) (lf 3260687))) (node (node (lf 6375858207) (lf 9150449846254446313516) (lf 6375858207) (lf 6375858207)) (node (lf 35737953509409) (lf 134700106776596) (lf 35737953509409) (lf 35737953509409)) (node (lf 14967038111) (lf 7010456383720266088468) (lf 14967038111) (lf 14967038111)) (node (lf 3211591) (lf 8560199085085080240196) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1237127) (lf 3506553) (lf 1237127) (lf 1237127)) (node (lf 129204227498147) (lf 128658162139236) (lf 129204227498147) (lf 129204227498147)) (node (lf 50033081294923) (lf 1103512763877933126) (lf 50033081294923) (lf 50033081294923)) (node (lf 129207784521898) (lf 7010501423015074758682) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 2214731785) (lf 1053942377691824182) (lf 2214731785) (lf 2214731785)) (node (lf 106114751783085) (lf 8412670166292385923136) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107619411) (lf 7010528434717234380808) (lf 6107619411) (lf 6107619411)) (node (lf 13872496543862660726840) (lf 8560081973902582349860) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 972878684649324680) (lf 117658213859356) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1414164371814629402) (lf 9150566961834990714964) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16711885015) (lf 7453178237092054122508) (lf 16711885015) (lf 16711885015)) (node (lf 3326235) (lf 7969822198936891752496) (lf 3326235) (lf 3326235))) (node (node (lf 2885984291) (lf 12214403126) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 1103489670912180246) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 7305649324896429572116) (lf 1876069) (lf 1876069)) (node (lf 3244369) (lf 1071965570347958342) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286739) (lf 3440987) (lf 286739) (lf 286739)) (node (lf 94569074278532) (lf 112163071557696) (lf 94569074278532) (lf 94569074278532)) (node (lf 125907840311491) (lf 16442327072) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798918) (lf 7969885233938512265236) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81000833945388945089052676) (lf 11543085067) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511147) (lf 100062403821622) (lf 103915728511147) (lf 103915728511147)) (node (lf 42336231399437) (lf 666607513789169672) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856913489) (lf 891797393983979546) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10403111059) (lf 116553870278663) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 1053954470104891464) (lf 1499191) (lf 1499191)) (node (lf 1531272257522401300) (lf 7305793433487435923464) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 991345) (lf 7231889380094826070054) (lf 991345) (lf 991345))) (node (node (lf 1286173) (lf 85768752660508) (lf 1286173) (lf 1286173)) (node (lf 864795044787617948) (lf 1103473177297993736) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 999920078253867210) (lf 7305676342096147333132) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260715) (lf 891813886658396216) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597603) (lf 3359079) (lf 1597603) (lf 1597603)) (node (lf 3825524773) (lf 16107044936) (lf 3825524773) (lf 3825524773)) (node (lf 98531217821735768226848774) (lf 1103512761596231716) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500738633) (lf 8560027923010472411158) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7527046286980775231620) (lf 1105992) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 918836583665827898) (lf 4228259887) (lf 4228259887)) (node (lf 5436465223) (lf 675614716265152520) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 855785088431357984) (lf 2023669) (lf 2023669))) (node (node (lf 14295408773) (lf 117656804704342) (lf 14295408773) (lf 14295408773)) (node (lf 135802102669479) (lf 119853613269064) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 5534689831825006821388) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227913) (lf 8191183122324250886182) (lf 3227913) (lf 3227913))) (node (node (lf 8117414155484147122316) (lf 11543314476) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105015911309487) (lf 1103472078054785036) (lf 105015911309487) (lf 105015911309487)) (node (lf 12913148743045081579550) (lf 891789697402585100) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3506491) (lf 891817185193279550) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000375941) (lf 3359091) (lf 10000375941) (lf 10000375941)) (node (lf 7046897713) (lf 119861129461846) (lf 7046897713) (lf 7046897713)) (node (lf 48933703852101) (lf 1103500668310323256) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630363545429098570) (lf 747682203089240090) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1302663) (lf 16107044871) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 105559961960512) (lf 16040452263) (lf 16040452263)) (node (lf 62127843418185) (lf 7305649318299359805448) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147479) (lf 6272640672762163413028) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416376981) (lf 1117024658312331376) (lf 12416376981) (lf 12416376981)) (node (lf 8120639543) (lf 9150539935839179931724) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061571222) (lf 8781316788803793485836) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195157) (lf 8781541983078813581350) (lf 3195157) (lf 3195157))) (node (node (lf 12819095703) (lf 1026915279751938092) (lf 12819095703) (lf 12819095703)) (node (lf 106115557171377) (lf 1103483073708097556) (lf 106115557171377) (lf 106115557171377)) (node (lf 1818844) (lf 693635711844433940) (lf 1818844) (lf 1818844)) (node (lf 3342663) (lf 1071964470836330564) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4899086345) (lf 3383707) (lf 4899086345) (lf 4899086345)) (node (lf 129205167022243) (lf 16107044966) (lf 129205167022243) (lf 129205167022243)) (node (lf 99740291179273090748661770) (lf 134705073340496) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929839) (lf 7231871359099246788634) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5436088337) (lf 102263910105146) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607917) (lf 963875880219361344) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430150867) (lf 7231916385199915925512) (lf 14430150867) (lf 14430150867)) (node (lf 1121531563521933496) (lf 8560118002699601379364) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 50031738724379) (lf 131951865233436) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916399583387) (lf 9150566962934502342742) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777877) (lf 747674506507845644) (lf 1777877) (lf 1777877)) (node (lf 3522845) (lf 882802289357127728) (lf 3522845) (lf 3522845))) (node (node (lf 12013838499) (lf 119858981978166) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 1103512760656707606) (lf 15235342531) (lf 15235342531)) (node (lf 1603336999258325028) (lf 7231871355800711905300) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375445) (lf 1071975465952673872) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138821) (lf 3162463) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 125357211287616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840311429) (lf 134706147213344) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454243941) (lf 7969903248337021779988) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 95117487743109) (lf 864785695783780396) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915728511141) (lf 9150503894947532996662) (lf 103915728511141) (lf 103915728511141)) (node (lf 1495239061920055308) (lf 7010429355525432049672) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 13577312605488242360368) (lf 891802890870751264) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14161240211) (lf 119856096297032) (lf 14161240211) (lf 14161240211)) (node (lf 34638307680295) (lf 981901273039798344) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311307415701) (lf 8560172030501967134728) (lf 119311307415701) (lf 119311307415701)) (node (lf 3187075) (lf 8560054953404329705510) (lf 3187075) (lf 3187075))) (node (node (lf 18143888187405) (lf 9150503880653881835548) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576148527) (lf 1103486371437723656) (lf 34638576148527) (lf 34638576148527)) (node (lf 999919527894007962) (lf 7969786150348663422988) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3391789) (lf 909828285167910968) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409359877) (lf 3359083) (lf 1409359877) (lf 1409359877)) (node (lf 3288653833) (lf 125358016593996) (lf 3288653833) (lf 3288653833)) (node (lf 117661570228358) (lf 1103490771497566246) (lf 117661570228358) (lf 117661570228358)) (node (lf 8121098345) (lf 7305703369191469744150) (lf 8121098345) (lf 8121098345))) (node (node (lf 385055) (lf 14362402902) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 1026922976333332538) (lf 7449468971) (lf 7449468971)) (node (lf 6375989323) (lf 7305604282303086018568) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 891817184522125344) (lf 2023651) (lf 2023651))) (node (node (lf 10256777031044682629126) (lf 1053962168901124186) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802505322663) (lf 125351171489864) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610110881991) (lf 6124985642184786214924) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195149) (lf 855775194034716710) (lf 3195149) (lf 3195149))) (node (node (lf 2214846487) (lf 119858310889516) (lf 2214846487) (lf 2214846487)) (node (lf 12819292335) (lf 1103489670241091596) (lf 12819292335) (lf 12819292335)) (node (lf 14967070927) (lf 8560262104693537964044) (lf 14967070927) (lf 14967070927)) (node (lf 3277119) (lf 7453376426261984362564) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221666949) (lf 3506547) (lf 13221666949) (lf 13221666949)) (node (lf 10920940896786848186376) (lf 131955757547606) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 48933166948361) (lf 1103490773108179006) (lf 48933166948361) (lf 48933166948361)) (node (lf 13355938164155175485482) (lf 882790193923620890) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695903) (lf 16644104312) (lf 1695903) (lf 1695903)) (node (lf 62125695688749) (lf 7822338327135587500096) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553901283135817486237712) (lf 6789149491433807593480) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7986667575) (lf 8560036937906308562980) (lf 7986667575) (lf 7986667575))) (node (node (lf 14564139159) (lf 774704904660156444) (lf 14564139159) (lf 14564139159)) (node (lf 16711622839) (lf 9150566957436944203852) (lf 16711622839) (lf 16711622839)) (node (lf 48934106603593) (lf 6051225687487578062860) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227927) (lf 7453313361573549899818) (lf 3227927) (lf 3227927))) (node (node (lf 10625612834976808796176) (lf 918828888829296684) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115624272048) (lf 134700107169812) (lf 106115624272048) (lf 106115624272048)) (node (lf 6913040483) (lf 765693303332274196) (lf 6913040483) (lf 6913040483)) (node (lf 3244363) (lf 8781695121958818873412) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1138699) (lf 774704907143184412) (lf 1138699) (lf 1138699)) (node (lf 8633913990596238000266) (lf 136355548954736) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410416455883) (lf 1103509466953613406) (lf 120410416455883) (lf 120410416455883)) (node (lf 110620845065368920025317422) (lf 7305703371390492999706) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11879456905) (lf 1080966174479351866) (lf 11879456905) (lf 11879456905)) (node (lf 1080969475564880044) (lf 9150566950839874437184) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14698602707) (lf 7010591485112017682440) (lf 14698602707) (lf 14698602707)) (node (lf 2007229) (lf 7305793448880598712356) (lf 2007229) (lf 2007229))) (node (node (lf 85232590957989897410068490) (lf 7896026204447548293148) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102816351084699) (lf 1117012562409209946) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909840411) (lf 882782497342226444) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277089) (lf 8560181059691454447664) (lf 3277089) (lf 3277089))) (node (node (lf 15235080355) (lf 131953610063926) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 1103483074110750746) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 7305703368091958116372) (lf 128108474179749) (lf 128108474179749)) (lf 3490133))))) (node (node (node (node (node (lf 286725) (lf 3490135) (lf 286725) (lf 286725)) (node (lf 6778298403) (lf 116560715481146) (lf 6778298403) (lf 6778298403)) (node (lf 55531042054213) (lf 134701314785312) (lf 55531042054213) (lf 55531042054213)) (node (lf 65428391796839) (lf 8560117993903508357140) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 1155211) (lf 954848891969896476) (lf 1155211) (lf 1155211)) (node (lf 24741897609229) (lf 864791190858891318) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634004080183119200394) (lf 6272523563778688778248) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507192090799) (lf 828746999200677914) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3422724115) (lf 918839886428602432) (lf 3422724115) (lf 3422724115)) (node (lf 1466419) (lf 8855491103254022799424) (lf 1466419) (lf 1466419)) (node (lf 8043744303020015894674) (lf 8191183105831576469512) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577716415) (lf 7969885242734605287460) (lf 16577716415) (lf 16577716415))) (node (node (lf 120409073901723) (lf 7527136358968959959068) (lf 120409073901723) (lf 120409073901723)) (node (lf 855786745484361882) (lf 1117024657037197414) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1558295504352788506) (lf 999876089398689804) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408169) (lf 8560145035292481929272) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 13690830920) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026937276495052932) (lf 1103489671851704356) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584161895) (lf 6051225692985136201750) (lf 7584161895) (lf 7584161895))) (node (node (lf 112710479093893) (lf 12214919222) (lf 112710479093893) (lf 112710479093893)) (node (lf 792728653582860428) (lf 1026920777444524086) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120960038027460) (lf 8191020976244990836744) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175136944) (lf 882796790993436704) (lf 16175136944) (lf 16175136944))) (node (node (lf 1243008891726479364) (lf 981896878281670732) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105015777091763) (lf 1117009263874179144) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002018649834291348) (lf 8560181037701221892104) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326211) (lf 8560081975002093977638) (lf 3326211) (lf 3326211))) (node (node (lf 103914386186389) (lf 9150548916650155622428) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691405495) (lf 1103503963624030216) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810645) (lf 828739302619283468) (lf 1810645) (lf 1810645)) (node (lf 3309873) (lf 8560289150480558047288) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630618117) (lf 3162479) (lf 4630618117) (lf 4630618117)) (node (lf 3825606693) (lf 117661971955796) (lf 3825606693) (lf 3825606693)) (node (lf 40136939708425) (lf 1103483075587145776) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355549880548) (lf 882787995705966614) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 1187975) (lf 15301640203) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 9150539925943575281722) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 882780298318970888) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 909835981346619424) (lf 1728691) (lf 1728691))) (node (node (lf 14429642899) (lf 1080989264223535204) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925142) (lf 131948912361544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976631447) (lf 7231790286609372577804) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162383) (lf 7969876236634862157862) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 136350985551916) (lf 6375596059) (lf 6375596059)) (node (lf 35738356228129) (lf 1103509461450686476) (lf 35738356228129) (lf 35738356228129)) (node (lf 14967070935) (lf 6125012668180596998164) (lf 14967070935) (lf 14967070935)) (node (lf 3227973) (lf 8781541999571487998020) (lf 3227973) (lf 3227973)))) (node (node (node (lf 319495) (lf 3424633) (lf 319495) (lf 319495)) (node (lf 90068884532267569981440010) (lf 131956025983066) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57730333745161) (lf 1103509465208782916) (lf 57730333745161) (lf 57730333745161)) (node (lf 130857656139978) (lf 6125057707475405668378) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 2214731789) (lf 981884783653765174) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446957) (lf 9150503900445091135552) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839167571) (lf 8560036922513145774088) (lf 5839167571) (lf 5839167571)) (node (lf 2023607) (lf 7305703376888051138596) (lf 2023607) (lf 2023607))) (node (node (lf 101165137297544) (lf 10469572636) (lf 101165137297544) (lf 101165137297544)) (node (lf 34638576050203) (lf 8634040113371674230868) (lf 34638576050203) (lf 34638576050203)) (node (lf 1549304248486494280) (lf 7010456379322219577356) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3195163) (lf 8560181056392919564330) (lf 3195163) (lf 3195163))) (node (node (lf 1297071879269613584) (lf 9150666019036560490540) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 5033746499) (lf 1103475377260806166) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 909808493555613716) (lf 15369789603) (lf 15369789603)) (node (lf 3490125) (lf 972886377069412422) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 155659) (lf 3277145) (lf 155659) (lf 155659)) (node (lf 55528357404677) (lf 131953878499386) (lf 55528357404677) (lf 55528357404677)) (node (lf 97926681079912863791333380) (lf 134703328296992) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808365639) (lf 882786896194338836) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1155085) (lf 1080949681804935196) (lf 1155085) (lf 1155085)) (node (lf 1351104630041640972) (lf 963870381587365942) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1679437) (lf 630578719991365640) (lf 1679437) (lf 1679437)) (node (lf 16040943791) (lf 882790194729222170) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403094675) (lf 1080969473014235200) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 981896874993221704) (lf 12282388627) (lf 12282388627)) (node (lf 1531272257522515988) (lf 7305766411889671651336) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16510599358) (lf 6494019617145101828134) (lf 16510599358) (lf 16510599358))) (node (node (lf 8043618172539944263818) (lf 954848888547246108) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953559213) (lf 1103466580228128776) (lf 12953559213) (lf 12953559213)) (node (lf 122610245066955) (lf 6272640659568023879692) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162411) (lf 882806687403638840) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597579) (lf 3457381) (lf 1597579) (lf 1597579)) (node (lf 100067236438150) (lf 15301640264) (lf 100067236438150) (lf 100067236438150)) (node (lf 56630687899719) (lf 1103500666968145956) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642341) (lf 1044917583901622294) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7526974222789667537028) (lf 12886007872) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 7527136375461634375738) (lf 1433647) (lf 1433647)) (node (lf 120960037978252) (lf 6789077433839769534472) (lf 120960037978252) (lf 120960037978252)) (node (lf 811091) (lf 891809487940616224) (lf 811091) (lf 811091))) (node (node (lf 14295408787) (lf 1117004867103031372) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091735) (lf 1053959967663112264) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106488855) (lf 999873890375827464) (lf 48934106488855) (lf 48934106488855)) (node (lf 3383707) (lf 7453313359374526644262) (lf 3383707) (lf 3383707))) (node (node (lf 990878240020267148) (lf 100067101294636) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575607) (lf 1103464381473275916) (lf 12953575607) (lf 12953575607)) (node (lf 14832803997) (lf 7969876222341210996748) (lf 14832803997) (lf 14832803997)) (node (lf 3391803) (lf 7969876249829001691198) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000343173) (lf 3408241) (lf 10000343173) (lf 10000343173)) (node (lf 7046897701) (lf 128657088397396) (lf 7046897701) (lf 7046897701)) (node (lf 57730333745223) (lf 1103490772705525816) (lf 57730333745223) (lf 57730333745223)) (node (lf 136355549880548) (lf 7969885235038023893014) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 1302667) (lf 1138790) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 963875879145504832) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 6272631650169745866760) (lf 16040714439) (lf 16040714439)) (node (lf 2007253) (lf 1071965570347876384) (lf 2007253) (lf 2007253))) (node (node (lf 118209782145171) (lf 136348770959462) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515577) (lf 1117024657037197384) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 7969660049559096819724) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293455) (lf 7969885243834116915238) (lf 3293455) (lf 3293455))) (node (node (lf 10671579287) (lf 918828887084433452) (lf 10671579287) (lf 10671579287)) (node (lf 106115691421881) (lf 1103472078591655956) (lf 106115691421881) (lf 106115691421881)) (node (lf 14967087321) (lf 7231817312605183361044) (lf 14967087321) (lf 14967087321)) (node (lf 3227975) (lf 972885277557784644) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 129205167038635) (lf 131956697071716) (lf 129205167038635) (lf 129205167038635)) (node (lf 50032947060803) (lf 134703731048522) (lf 50032947060803) (lf 50032947060803)) (node (lf 1071985919098699946) (lf 8560027925209495666714) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3288473609) (lf 1080963975456096310) (lf 3288473609) (lf 3288473609)) (node (lf 132503030849709) (lf 8855392024062220468288) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839151171) (lf 7305676339897124077576) (lf 5839151171) (lf 5839151171)) (node (lf 136905775456441) (lf 7305739405685070168100) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 118759605059720) (lf 125354795368476) (lf 118759605059720) (lf 118759605059720)) (node (lf 1414162721943142426) (lf 9150611997831264501844) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1777879) (lf 693631313797922828) (lf 1777879) (lf 1777879)) (node (lf 3440925) (lf 8560118009296671146032) (lf 3440925) (lf 3440925))) (node (node (lf 2886000675) (lf 112162400469046) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 1103490770423824406) (lf 15235326147) (lf 15235326147)) (node (lf 57731139018789) (lf 738671708118220820) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260753) (lf 8560262136579375169606) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548883) (lf 3473755) (lf 548883) (lf 548883)) (node (lf 125355869642914) (lf 116561118134336) (lf 125355869642914) (lf 125355869642914)) (node (lf 125908377182403) (lf 134704670638112) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798886) (lf 8560181044298291658772) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81000834017446539126980612) (lf 11543863340) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 1053942375476953142) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 6124985639985762959368) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211025) (lf 8560199061995336056858) (lf 7584211025) (lf 7584211025))) (node (node (lf 12013723795) (lf 116553870278667) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930791) (lf 1080976068271767624) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311307530437) (lf 882780299124572168) (lf 119311307530437) (lf 119311307530437)) (node (lf 991297) (lf 7305676356389798494246) (lf 991297) (lf 991297))) (node (node (lf 18143888236565) (lf 1080949679992668188) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 1103475376321282056) (lf 1564735) (lf 1564735)) (node (lf 999920078253867162) (lf 7453250294686092181516) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3309867) (lf 7969885253729721565240) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 3408231) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2617548809) (lf 16643981384) (lf 2617548809) (lf 2617548809)) (node (lf 963883583311200390) (lf 1103475378334548006) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121032805) (lf 6272640665065582018582) (lf 8121032805) (lf 8121032805))) (node (node (lf 253969) (lf 13690830859) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 954865381221662778) (lf 7449485359) (lf 7449485359)) (node (lf 6376005711) (lf 693629111553441800) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 891813885987192864) (lf 2007267) (lf 2007267))) (node (node (lf 954848892909928580) (lf 1117010364661170262) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642841239) (lf 1053962166686400584) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038939215151174) (lf 5682263784414951669772) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260681) (lf 8560118003799113007142) (lf 3260681) (lf 3260681))) (node (node (lf 990895282651824268) (lf 112161729380396) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12819325111) (lf 1103473177566429196) (lf 12819325111) (lf 12819325111)) (node (lf 1576312102422429726) (lf 7969885229540465754124) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3522875) (lf 7969885257028256448574) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074117765) (lf 3391859) (lf 11074117765) (lf 11074117765)) (node (lf 7046832137) (lf 125358687682646) (lf 7046832137) (lf 7046832137)) (node (lf 57729796874309) (lf 1103503966845255736) (lf 57729796874309) (lf 57729796874309)) (node (lf 1630363545429098538) (lf 765696601867157530) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1433735) (lf 16107044875) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 1053947873035092032) (lf 16040583343) (lf 16040583343)) (node (lf 44535388905489) (lf 8560027915313891016712) (lf 44535388905489) (lf 44535388905489)) (node (lf 8121147447) (lf 6494001601647080685604) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563860629) (lf 94568469331996) (lf 14563860629) (lf 14563860629)) (node (lf 8120705081) (lf 8043744298613848326220) (lf 8120705081) (lf 8120705081)) (node (lf 9076770979996205891734) (lf 5682272791614206427148) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227925) (lf 972868784883367974) (lf 3227925) (lf 3227925))) (node (node (lf 14966579351) (lf 1053936877918814252) (lf 14966579351) (lf 14966579351)) (node (lf 869299194305118384) (lf 1103486372243030036) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1818840) (lf 7969687075554907602964) (lf 1818840) (lf 1818840)) (node (lf 3408201) (lf 8560262135479863541828) (lf 3408201) (lf 3408201)))) (node (node (node (lf 9740205138888510980100) (lf 85770966892555) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6862972516324592599178) (lf 16643981414) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99740291233317385855918090) (lf 134705744511056) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856897103) (lf 7305658335394219212826) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 5436219409) (lf 918836587893719098) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833297) (lf 9150548936441364922432) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698586323) (lf 7305703361494888349704) (lf 14698586323) (lf 14698586323)) (node (lf 1121531563521802424) (lf 8781478931584518651940) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 50031738740763) (lf 136349911810076) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911276715) (lf 1080981565830119510) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885013) (lf 765688905285763084) (lf 16711885013) (lf 16711885013)) (node (lf 3178785) (lf 7969876242132420296752) (lf 3178785) (lf 3178785))) (node (node (lf 15235063971) (lf 125356540198966) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 134700509429786) (lf 14161633475) (lf 14161633475)) (node (lf 1603338648727093284) (lf 7305658332095684329492) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3391829)))) (node (node (node (node (lf 1204357) (lf 3244383) (lf 1204357) (lf 1204357)) (node (lf 125355869642884) (lf 12885737536) (lf 125355869642884) (lf 125355869642884)) (node (lf 125908377182341) (lf 1103473179177041956) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755045) (lf 972858889278717972) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 95118293082253) (lf 918828891312324652) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 954863183406465078) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849541) (lf 7231790284410349322248) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192074417) (lf 1044925280483049504) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7748434236364146507923) (lf 9328967752) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 1026937269984591944) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510330671253) (lf 7453376393276635529224) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195139) (lf 8781415882289246978086) (lf 3195139) (lf 3195139))) (node (node (lf 1279039888305635340) (lf 7896161312436369653788) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 96111964126363120197550110) (lf 1103489669972656136) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1810651) (lf 7010591487311040937996) (lf 1810651) (lf 1810651)) (node (lf 3440941) (lf 8560199078488010473528) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2483101701) (lf 3391851) (lf 2483101701) (lf 2483101701)) (node (lf 7046832167) (lf 13691043916) (lf 7046832167) (lf 7046832167)) (node (lf 963883583311200390) (lf 134701315129382) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584161865) (lf 7231952421693516349462) (lf 7584161865) (lf 7584161865))) (node (node (lf 647199) (lf 14362001419) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 102261427077178) (lf 4228243495) (lf 4228243495)) (node (lf 7449731147) (lf 693629114774667272) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 972881979022753824) (lf 2023635) (lf 2023635))) (node (node (lf 10256777044239291965446) (lf 1080983766665396314) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135802505322647) (lf 1053967664244621384) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610110881943) (lf 6272559594774731063308) (lf 122610110881943) (lf 122610110881943)) (node (lf 3244301) (lf 8191210143922015158310) (lf 3244301) (lf 3244301))) (node (node (lf 4228128799) (lf 125355869110316) (lf 4228128799) (lf 4228128799)) (node (lf 12819292319) (lf 1103490769752735756) (lf 12819292319) (lf 12819292319)) (node (lf 1827035) (lf 5682272796012252938260) (lf 1827035) (lf 1827035)) (node (lf 3309887) (lf 891820483728162884) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221798021) (lf 3539315) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 136353804124246) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 134702925742142) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411962059) (lf 891797393312579610) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695919) (lf 16643981323) (lf 1695919) (lf 1695919)) (node (lf 4362477615) (lf 8043699256020504772672) (lf 4362477615) (lf 4362477615)) (node (lf 12396716465226540220432) (lf 7010510420318724866056) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2040055) (lf 6494019616045590200356) (lf 2040055) (lf 2040055))) (node (node (lf 12416360585) (lf 8855211860285916020764) (lf 12416360585) (lf 12416360585)) (node (lf 16711688377) (lf 9150611993433217990732) (lf 16711688377) (lf 16711688377)) (node (lf 66526426882133) (lf 6125012663782550487052) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277079) (lf 8560118005998136262698) (lf 3277079) (lf 3277079))) (node (node (lf 1297054836638056464) (lf 954857685848326188) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 106115490054320) (lf 1103509461987557396) (lf 106115490054320) (lf 106115490054320)) (node (lf 7181475939) (lf 828743699054985236) (lf 7181475939) (lf 7181475939)) (node (lf 3342667) (lf 909835981749305414) (lf 3342667) (lf 3342667)))) (node (node (node (lf 106507) (lf 10470121500) (lf 106507) (lf 106507)) (node (lf 8633913991695749628042) (lf 837769591081353270) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129206509478091) (lf 1103512766159634536) (lf 129206509478091) (lf 129206509478091)) (node (lf 13503521126143666798638) (lf 7010591495007622332442) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 96766755176584) (lf 1116994971498381370) (lf 96766755176584) (lf 96766755176584)) (node (lf 1080961229026328720) (lf 1026926275002662976) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134467) (lf 7231952413996934955016) (lf 14430134467) (lf 14430134467)) (node (lf 1810621) (lf 882795692287361060) (lf 1810621) (lf 1810621))) (node (node (lf 102815008792731) (lf 819740900933943324) (lf 102815008792731) (lf 102815008792731)) (node (lf 855787295844221098) (lf 9150639022727563657306) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 50033349713947) (lf 891789696731185164) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326241) (lf 8191264192615101841456) (lf 3326241) (lf 3326241))) (node (node (lf 12013887651) (lf 136351656640566) (lf 12013887651) (lf 12013887651)) (node (lf 42336097181763) (lf 1103490770692259866) (lf 42336097181763) (lf 42336097181763)) (node (lf 1099005867797004484) (lf 792714903646765076) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3539285))))))
set_option maxRecDepth 524288 in
private def p33404 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d2058c087016118063668600890f0234243448b811a122a118c06f046108b6037822c845701bc115422f80de08ba13fc08b04fd09de045827684f3022c13c427b811609ea803c08b200d09f6045827c8de71b2c37945238d9e148a0a8c06d02a102be04380ae815b021c05640b3810e02ca2ffc6cd0bfd181636686048c071b3430145278d9e149a290c6cf0a41149636785248deb1b2c37a46f78d961bda7ffc0891ffd0636044818c831702240c541918112064221dc071087510f6038843c886f0fc421b510f80a240627fdc06f1ff544360408105032e05e26f3c5e9006d1e8642987a0835f0e3c15241ad835e1bfc0d64d819b0206640cb8d4a9b0336040cd8de690e3071443890bb03b9430602680f9202d21c60e28067063e43023a3c3c903c90b9e2fe84248187030c25b874710de1ddc3f481e505ce137a3b3c76710e21de40ef476b81021daa21fc071087d442e3ae87ba8ed705f43b58266a2130e2c1c150b98d0a1c423b5d0b90ed51efe41187be8fbf1f043ef50ab8e761d9643787648e3b03cc042871d215504ee081813aa20f1c640f25105828a047a3c8c79104cd40260459008818703dc25b80c28e9b1d34061510382b20d32855c4b32155423e033908ea14b124c07590a4a203009c010807aa147428c04b50ff8d32137287ec3c903b943ee04190aca1f31f2c398472980c6021439490e2a1bf42ec0f247cf87ce43623a5c0c30e9621843e7874710de1cc422690df21c91f6e43887daa1ef022c16280e08913023424450f585ee0382878c06321e11e9e06187a7027943ce06187470e9621bc43087310f9e43c603b8009086143be2b785d8891b023424650ed80de0b1c07050eb88b2136a874c3c91309439e01d8096a1c712cc03183e721c5439603190e3889a10ca870c7e909b9437e00480768ea31d4406150dd80c604f286dc149068d43663298478a1af1cd43f650d58e8e030a42bc87310ae1aca869c1f305591ef642487bca117030c84581e4a1a30a0417d508f8216070c0418367063e05e4860875d0ed11c7e00c80c3211e1c7a3cbc8230f2d1f1e43087c6a19f086c0f982a88fab1f043ea50cd87a6432e34f8302a147428c06150c983e608523a4c749018542461b380c3212205e2808c0c309c240443a350c781f60bea114c1f10451431603180e5012601dc861c7350e7d4306085813a84c70d9c13150bf8106098a3c5c78b10d51ebe43987aea17b018c07681bd03ba04ec85dc75d0ef542e64248794a16f1fcc3e08744a16b1e5c4118742a16703ec14f82faa153021c07d829f21511e2e429878a8e5b1cb43fe481390e6204a433c86910cd1d3e3a780c28fef21cc3fb47918186423c3c8478f90de1e3a858c1ef0c26089a3c0c8610f0142be3bd873590c21cd2856c06501861e9c0a050ab81ee030a3d6c8750f591cf6438873ca0571acc8158828a153015c05650a790e21e42852c1bb0332030c04a90a38e8e21bc39d47298faa030c3948750a1431d2c061509f90c21f3a391c0650e45427602890168e4b1c94061509b82161c8a84cc0650275425e3d380c28e471c8c061475d90c21d723d3c75d10c21d2a391c7230e991c963a782eb0e4a1e9a3acc86f0eb141fe061907f0e6108a6169806f065a08a23afc8490ed51c8e391875f027542560e1813aa12721c43b347cb90de1f2a848c767211f21c43a4508d8186422e83f8776831f02240c7508981920bea843c0c30e3b1d1c38e90858eee077a841c75f10921e0a840c7790eab21c43aa502b90ea215241fc08d20551e163928784843f21cc41f4217842e008410f4193811204540c9507f90de1d1a428c06f05a607c4115472b8e56214283ec023006a085283dc089032541e60fd81fd0d911cb6396886ca0ef05341a45075814212ba839c6d9085e14da838c6e30d960d6c37b506f83ee00da3d4c8750f5141b636784f50ad616bc0998522a0d713a4287485990b21aca3fcc8690ff141a636f870c9023170c82a472f8e5e20442c050678af21762832c819104e1ed2831c7f520c321d4408505f82ea0dba82ec5ab0365416e2c186b3102a21a442c50598a6e1fd4400c8751001415e1c08383062209e282ac2f905e20382828c5b120a1414e10082d104f1414605081b2a09f0e44380504d859e09da825c2cd04f141262d68419094d411e2d18483094d41162ae904389ce1432820c01f0066108a81fc381070a022c0f982cf04f10a660f9829904ed40f61d68380a077152c2a2811e8ab30fc42ac5039811a131c1f8848c889f113c696844b1a45113e8198d31089e348281bc38b07091ee643787b8a06b0e3c380503388c21124693443980e210e2818c7d1205f21243af502d81a6036401b41f783ea07dc364443780e2131c21b502b89921232814c6a10d4e0b2c813c4d101c140960898506a04716a425550218d7a1b0c2aa501f8966137a40ec86f103940762d484ae8df31b2c37c501b8d961b7c37b501980d603f403d501780d601ea80ac4db20271f2c808c86f0fd1156604684c70909154e2ac86bf0aa5403e03883e9087140361c98700a01716c4380500985a209ea803c1f904ed19662388658a00b2194415c8731055400e2d48700a00311c42c34fff823a063227dc4f909f600da7fec30907320daa7fdc1f9059a08c27fcc4ed0b013fde112835104b5) (ReplayFast.packedGroup 6 0x8aa92cc6130869495e08587a6a4ab121c24685a32401494e04284bd104d494607d82970161493e0e8837b03154936267843ca4970b14149924983e609da922d24519f6090479352479b52010c703524584aa08ec1298ce6a487177c2fa5241a46203840448384a47f124c2488d46a47b43e4218523b899e1c2a913c6e1244d48e601d8493012948de2be84728f331f043cc50b583de024c85a90bea44f15b491341798386042c0bc523585920f0288dc04b223548ce329867ea463022c16780e0a45f046c1bc922d8b8e41ea915c103021634da914c11b20f5489e2e085548f4f01943d3522585e60e3c911c0a30551488615881ed0506099290fc4c30c1210ca90ec0df019a4406880822aa437073c08a8150a43314f490bc4cd087947e626391f8a12f06f484b813ea42b07441bd82cf07810c1607d80b085fb0c1406582fca4270e9c185837ea42316c405581b6a41f169c2ec520d8bba17ca905c835105148262d585d2a40f169c38052058b4e1482901c6e30c861bd2900c4fd0b2d47fe087818aa3fb13dc290429985a20a628fdc35f0ded47e61f88438a3ef17c4215c82d108110862108023085547d602c84a123e70fac21151f18fca126a291c5a109ee148a8f7c7f7105617c4357850ca3db13dc29251eb8dd20d1a1f6c6c30c0217fc02f83ed084547a627a8522a3cf106430151e58dd205341a351e38ff21ec28f0c5e30ccd477e2d281830b2d47762f38036a3b7179c2f28036a1eb0bbc87a51d987161c028ebc68b01c147562ba85d0a3a704cc29151d185ae1a428e7c5bf0ba9473617a83daa39709bc33451c982c606c28e3c26f06fd471617a86a4a38707cc13c51c1810a020c8dfc5df0cb546f62748586a377007c10a51b98dfe129a8dbc3e9087d44e60ee9139012546d602c80aea3670d9c1d251b1891212341f5901ca35f016c10d51ad8e7a1f328d5c04300ca039c8d3813b23531d6439d51a7833a024a8d2c2b507920e7a8d1c6cd043546862d581b6a33f0104223843321f343e403b519d8b3e16a40c6801f015d466e02680aea33302242e185bf01c200940c65197839e04540c551958b223ffa8c9c6950c1219f28c8c6e50e19463e07e918d80a6405a8c5c1c9063e42628c4c4fd0b3e16ec2ca518782a214fc0b8518587d2152c895518381d6011c24b8096a303062c0c7811d0b29379e2f58de69fe33fc425b84c11fbd3fc67f884b51fc145fe2d78700a2fb0a84380517b8dce1c2a8bcc3f507e61b22848c083057642423c8c08305760d9c3c851778b52129a8bac3ef084545ce42388150b0145c6344870aa2df0b2417d516d89d21602024c105009145ae25a84391f2545a625b8826a2cf01b40ea80e0a2cb0f5438051638dca170438751618076116424b807722bf430c04a515d8e721fcc270515b8d1a1c2a842c7592109456600e9016a2af178c2ff515583aa0b241e9832f0781454e342866aa2a3013c80b514f85960bea8a6c2cb0d3e0bfa8a5c2bd214145260ec83c0a28f0e4c1555145875603828a1c1d9204d45061f18430a27f04340a8513d80be108a89dc1df012a44e639e877880930124093502785ae409a897c4cd225d44de2f1866ca26b1d5c39f51338332077a898d0d709b544be2a5843ca25b0fa429e912b899a10fa894c6930c91449e24b8094a10704f48418226a147428c39b512587d2108a891c6cb0e0144863ac8752828314cc0a050e1904e438288fcffd223b1edc359511b8a1604a288cc4cd201d445e2ad85d8a22b133c8075113896a3b1a888c3e3086543ae3f484daa1cf209c3f484dea1cb17f421350dd900e216a86cc10b03761cfc39d87410eba1d943be909902f2077418a836307860f0286ac77d03c943161f48426a163024c3a090a38efa077a1f7c3ef07da1b22819c6e50b821c2a43ac4e9080614321a5c3c9037e07921a1c3430d820d2a061c0f7018521ce03f90a28e5312ec39442638106098a437c0f121d521a625b84e090c3021486c47cf810a1f3a42fc0692161217603f90c4889f186c227413b837a04ea03dc07100f521660de90dc90a712d4872484d80fe439a425c05b04292126231903280ef018c03b4179810205e204bc07f012d0996041826482f702040bd417d810205f2219c0690865024e03f809288eb021423a443180d210c221ac0690869089e0338226828301940a0413d80ca04f209fc065027d11ce042847288ef021423b409580fe025204cc07f0131099e041826688f3021423c484790d2216241cc8691071201643488048f5721a43d5478990d21e22416c86910591f8e43987e28f3b21cc3ce472190c21c82406c86110191d5e4308756904f21bc86a471b90de1c6a3ecc86f108d1f0e43787d88f6f1f0c3db47a38f861e8a3c6c7c30f191dd63e187749033209c40c4807904e201a3fec8270ff91f9e41387e68ee7209c3b9484390a6210a41dc85310751f9642987e4905f214c417472790ea1c9a41ec875107920d643a88348f831f0442648258f8220923f9c7c10fe51f263e087c89047208c425482190922082407c849101d1df6424877c8d67217c359485b90ba1aca42ac85b0d651c9e42a86b280331c9c00c47218e42006238dc71b003142560858065212944360dd910ca0a7022c829504b8116412a826c08b20990a660458298890b023424240b5810e)) (q (ReplayFast.packedGroup 6 0x2382447c355044a3cda441c1b5115a220c4a5862d1245220e31f8627123d06d60da889711fe238c1aa888f0416226c043905d1096220c47b80911b52190447a48939ebe36a41428f6e911f082c0da889711fe238c068802d04620d54447822511f1223e44d808d010e0074045802d1e22364479782871db208642fe84a91e623cac24888f6836b082c442905d114606d410588a51126212c93a80d1010e00b4044892f012224ec447894091cf08342fb48e5805a08c2451c1b511e2225e1058884911715cc80d48858dbe22062bc86f6836b06d482e88851102222c49d88e6911705d4043808b01121c544778dcd11da09846b0809110962392442c20b036a222c82e88970b4e221244bc5a7112e1c5446c8dcd11a5225e13088fd2535222e0da905d112e222c105927525263a6c38a80d1010e00b404488a3125624fc048888f82ea223a451cdcd124e228c771826111f9249e0458089124e0d5449482611cf5228e0688087005a0224048888f8462228a446c08d011644dc043802f003a250a445c20b110b1c544478e9b2526221444589331b9a2232499c08d011609844a34897841606d482e808d0116167c2d4889704c224cc4458885128f11c41aa8f5c92670984045808911fa249c1aa8e7a91fb021c045809106aa364a44bc1b520ba16a42cf8896914735946ab831b1abd225e0468087005e007404580890e2a225c4478951126624fc495913702ea02442148947081235a244bc8971b9a3b8a44bc20b1b9a24a41aa8896913f102442dc85b11331ff4286487d844a39ca0dac899041606d41aa905d10fa212c44f48a19bbe372c0cc8d42913f227c44b81751276228244bc08d010e00bc00e80891aca3a1424a84231d01212e2d48e9a836b082c0688087005a022494488a10462169c0da889906aa02240ba8e73044a228a0dac87d072204cc0da420ba4ea0d7c470820b11fa212c44b4943884e12b2425c9430e2a0344016823107a622b41c788ef109625245e586cd0e0216ac4474bcb832a49e4903928e929322b41e9884b071e021c045802d235e0aaa425c087011206b44478d771af60d9c4254943871e24f6043808b055123f6105835f11c2226c47e88ad871e021c04582f50551082e10588ac9277167c94948eb90461d3a141cdd9033234ea105d27520ba0a0c0168281003a085410580d1005a08c4062801d01163b5449d88eb1dbd24ee044808b1cd20344016823107a62f2a105c0d1005a08c414080c5011a021c03e808b041624ec49e89431c6e336478c8d8f00ca09441248f1d1e1e45341e98f1f1e263a8478d84bf058642924a1c087011608dc6748cad190e0f4c6768cc1063e0664440493d82be35dc43f493b818a007404580891ce208dc80b8cb891d708f480b8cce850724f493a835f11c24174068802d04620a04062808d010e0074045826105060f4c49d91370cd608648a688eb06ce25243158637128525266d582871df523ae140802d003a08640688231010e02244a488eb0c6e0834737494992920a1c7138e6c9293355c6af831f1acd24ee476888d1ac6212c2d3928e9097021c0448dbf1af50a0e130893d06be238482e80d1005a08c4140808d003a022c49d82831cd60864425913711da22349438225129124ee37f905d07b60984140808d011602247338d63226e19ac3368dcd0e121b0c2ce893b0b52249a6b1c59f1dc533a611b823319d12f2e7188d891101249e4428175124d24ee94c8d8b12750a0e0438089050e0a0c6b1493da0ba21fc140801d005a2f2c10a83d5079e4174046808b24da4a746bb8d7b127a0d9c89b92911cd54a769479289118949b6140801d005a0854936929b9d3622e2948c20d11913a6e046808709552f2e82e8bca9bbb08346e4c5df0be524f66bb8261011a0224948893c9aef022c6e48d770332066c6ee4d779b92021c0458d3f032e35da6c4c087011636240cc8e9a9797023404487010d7249e42cd887f118a021c044817517622f2c0ce8bf69b17021c94c888b127e0244172820d1b154a669368715111d49b6043808b011205d40488e6b1ac60a0c6b04ee3a4da2232718cee31c620c7c76a52978bbe098432b529588e21602944c08d011216849445293811a0224948c5bf0b314a3e015801d026d4a362ef8261251711c432d4e6b810e022c0448d5d1cd20a14735528989ee166a733c01d005a0852713ce67063e389a6dfd287063e36fc712819d1aad4a1e04380891caa371c0ce8d5ea50b0e3c043801d011600b481a91a3a3460aaa941c26106de195c940c8430f6549fe41785f09caf08349064dc9810e022c0448d611cae06746e4527d81a2031417f526d82ea24f273fc56f24e53736046808b22a5367e6cf8e7e9af7021c0448d7b1b9937862f088469af749b46f0819b1af537366e68e5aa4f717042e95279805600743678136a18700ec03b90c3109941761c8905ca4ef0e441ec505d810e022482e52758056033c0a8856f24e935be0ce81971add49d6067802b02a249ce2e085d6a4e31bfc1ef526f8d0a1a9247ec71511f937366e6819d1acd49b60cb81991a8949ae0cd8d849d6b1b842b886f69b3f367c0cc8eb4a4d30b34933c1f904554996163925aa4c7016405846a98d521abc29b44f5829a13d4290855524c344642ab525f83fe0804364525d81060ac43a7525b83e2) (ReplayFast.packedGroup 6 0x379449a807100d632840378df70b66123c2d180c31a9212842ca84f7192d030e038806d1b8201ac6508e09039612dc078806100fe00ec3a8874d10e61fcc3be80c309be07946fe86930786329a704c06f00e237dc15982bf058237f47048e1907a6385634f8ca69c230364038807f010a35246c48e109c0b069c701c163234932ee06a802520f632be1c6818c993701b40358166834f4694038806b034e147464d8e03089a38120d3c06b00de38540d38e6b1a09069e2888e15242201ac2268c9b00d601b46578533039613046618701034e32ec085813d24db1d8c92bc8250b7138560388f9500d601c470a8d00a45b250c3765211a34a00a400d851b1bdd1cb6396850ca34b1444866c5b30bad3186634845918c121e6228844d08a63fca288c51110f248448d2844d088e114491690cd1f9d48b643c85d8a34b144443c921100e248b422e8463234a3efa916c0711fce11648d28fc089eb1ba427a521385b608f4771521190f21444038806b2422348c6908455234a3452908c06b242234b422091a51a31484603584490886345c8d2c5d9219b00a400d851f1bdf16a42114d2b997a341e1c5818a99fb1b7c3794ceb837a0792661c029003632ae36786cd084d21e6655851100d621e40b18d06994f035c063830290f314446558ca71bde035c063806f00d6173c69581630aea33745cd8cc30e0221e415c82bf056633ac67e8cf1052a0f4417d4879888201ac67f80290036108c247887900de337468490e519a603d40368caf037a12d406b80c700c2209c3bb87e903ca137c1e1869304660c0c6784d2b8a2232ac03591a4991f34ac24a8c8e9bdf01ac22591a4994f32ac6538510995714446f7845907fa01c46554def8a2201c403781630aea37bc70a8f951cd73cc42298fa121ca08dc7784e1580e201bc22684651f323cb48728e6a9bdf3d747c74ded9d8211347614cab82c6468a653c07100d6058c6804c9d863e3ed264ccc9908c611947f74c999fce119c7f545118a2201c40358ca11c26119470b84631c2a327c0378df70aea325e872894d846e37b249ac07100d632842318e15126a327a288c511089a114c7108511088e1144226806f1bf2383c70f857521ca08dc6f749358052006c498c57508451446288806d00d621ee2b781688a6b01ac0378c9701ae031c16082bf056632ac64e90cd193114c6376872710c514460358c9500d601bc64b8ca700da32440b4855b0af215d4652844b088214c465586130a2114c6035806d02d232942ba80f50882112c25a85790ab63244298842f0a2114c6035806f192e01b4648806110f6340c3848c9c8a23253449889350a6214d428891f78e5a1bb28f9c7d1213e40bc850800f027911162228d16a35f208c34051ad8d861af42ab4cfb99f6339a8d2c1631a09468e7ca919f888e3e3a872c029003643920d3c0250036069c09b422380fe00ec04a873f0e761d744138223213132260ce8c889ad735ac72f819b1afd35ae0ce81971ad51ab635886ad0a6d44d624186669a070c7c15f9096996f02ac2574c9387ce11ca642c1c324ad320e6418c95190206646494c83990632140cd8cb6990706740cb8c829913025489a812890f301ac03f808510f232242508d02a1e33d7468046f58dbe1bd2855c48f085142962ee85f0a05b0e3c17a83dea0171c243524f5d889a11647c54c9f80e2327c22684591c15327e038806b1942110464f4f1fa35a025278ec7f309b53c6e371835b0de93c661a7901a9e1f0d7c80d46f78dc60d7437b4efb87c6467a771c07100de01ac6718edb9db609247924edf8db640aa67dc23319f53b561c992109d4316bc2d884229d3701c40378453048a3d32742c29305f53a061d6838907b539ee2d287009ce30bd410a4e6d847a08dc7724e6b80e201ac734cd01046e3bba733c42f080e3e2a1a1c06f00da0ebc1a14e378dfa468a718c7370fa211348784e27837e46926efc6c30d8e080a6e5c38b0701359e07581c7033615f489390ab1acd36fe1f18443086136ae3e387dc9b1f40b421c4d8b899e10e26c4c4a11af70fac2424d778192171c0a84d67820a066c0bd4d638dce1c326abc3ad245933a683c823099b30e348054ccf8afa05f21d2c1cd05860e92660c3f90d9132e606380c507d6017401b4cad8b261562643c2b9044d23ae475867c97972aa43644b7787262c0e0d991a1021e41ea554c4cb0cbe0fe424349558ad249ea4a8c8430ca9252e4218816929346c481149438da61b5436b87150e2e250c5bb49478712484a4a1d16315520ebc581493f80da01ac0b4493b80de08ac01680e092670c240ba905a92570e24380492989f21092493c6e30c921bca491c407123f177c2f848ff8b56175247ec6e7075e1c3a47cc40723dd0a662f191370532199a47bc483095923d630085ff00be47ca477c5e304d619a2476c5df23ee1952471c5df105220f432a48a58ce6178432a48a3841a0b8c148489780b202d2441c20b036a220c36588ad071e034c068808d0116225c89b86910e021b7c38585cf0ded225e10581b51106225c36f8882912f22b444b489b8dbe225e32486f4910703440168231036a22b410580d3011a022c4418647226e1a4444b88ef129625544a88355044a223e7888f2f0ca63ce2441c88301a200b411881b5115a082c44b88ef1296223c4aa48978e2a))) (q (q (ReplayFast.packedGroup 6 0x35ac0c5836305ce3af40e482bf063e462c3b082370f7e3a741cf83c305f60a0414980611d590b9e01280d503160d8c06b80c700e20f4c9278ead21a2018603780711d5207bc15c80e500fe0184014801b217e1e4c3cb87210e8608dc42682451d3a123c1ff8ecd05ce3b02111c3cf02f201bc038823d1d5105e61e7807100de01b44988179044606f45ff8e3a84470f3c038806f1a0e0f3c06180ed007a01c4037806d08b211940ef877b0eae32f428d823d1c763d041118f528a3701c40368f731efa38f4111d0e5020614240944179993605e41e7846308b2146c4988223018603b401e812101ae031c03880610052006c3b38103037a16941e981df0ef60bec3ab875d1daa04a409d8509062a108c1b085791f811696111851b079e05e422c84650e5a030c3b38103126200f409080d700e216941e188710a1216bc09481b70ea642cc3ac918b046e3be2438c0c3079e24c40bc845908ca088c28d872d0ece040c2d283c300e2048406b80c70052006c17d8ed508463184403c5ab0e011cb6038806f0052006c61e872d1e811d9e038806d0052006c5f78e450e5b3a8438045a581da00f403881bd217a077418f877b046e3eac7dc87571df204a428490e482f3146c4988223079e030c038806f00da3e547a68e4d02061d9c0bc83c307a6327485e417980e205e474a807101ae031c18185a51d363faa2d2c06f00e23d3463480d5004a1a7c3808fed0b4a0b0483d83631a5505e603680711c9a05e41b188068a3724c411183cf018603b4090807100de01b4035816702d2146c3968f4d1c9a3a543b3817906c6201c1e183d310e23ed2403c03d00da01c4726806f1e9a03b406b80d5018e08dc78282fb053e492c1408db51eca024c84790d91f691d9e0de80ed0ecd1cb62ad83cf08b211942ba856f0af2221c444889109ce1b5439686ec8a3721dc1e780c301da03540308025031a359c22c84650a36317440381c1096e421a28dc07100de146a62ec0d5004a063403882bf0572317492783d3198e38547b34c5d80e2317465d8faa9acf009406a818b06c601c40378f4d1a560afc15c8fb5249e3d92695c07100de3d34076803d0036009c11b8f05042a0a0414f82931b6a42d47b24931879e030c038806f032a06744988f4d1b6a34ac85482371e0934ae038806f1a0f3d34665c23d1ef52ffe11e8e3c8a373d04038806f0a3630f43804931818603540ca8025079e1164498818d08c60674111807117fe36b45df8db719771c0428dc0290036168c28d842297ff088c1e78bff018e006c05780d5004a06342d18071094231843804bff818e006c05780d5004a06342d184a719861c02498c197032a01c4063806f00362ffc6b58e771d063a3405784a5129a08f473e4223879e030c03880c700361bf437f85d50bb2088c65d8195032e332c22c89311ad602b41518e83129a32f2665c0711b6a332c74a4cbb879e1bfc2ec85d50b66201c1c8839301ae031c683493180e200a400d8cbb1996164c6d690231261088e37f85d50b6617641e780c30242035401480250036023c0ce8807071a06b483d8593204634ac22c8931033a03b4038806f00da01847a08e451f7a040c0de84930966088a403c55b079e15d42b78579110e222444884e70daa14dc40188070fee21b4376845f2089326e0618121193534ae03780711e9a035c0638393072208f417d8f7a9a0f0bec6548cbc999703540638025003606a468380ac998f0b0415c8f68997b484c0388ee3196b08dc7734ca98036009c10a4ca5833a039c04a4ca38b5e47a21e7c06b00e234841e78d2308aa345465185d88ed304a43ab8768994700a400d85a71bdd0f3e03580711a42030c06c80d5018e00a4012801b0aea0f3c2e7859f0b5216ac692818d084612140578cbd1a2a347c6458c9f8096359a1e7c0c300d601c46808cc91a4203d41e78ba10e010f3e035807100da32cc0de810300de338c06b80d500c2327c0ef877b0ef21d74849813b23160c5468783cf07820d8c1b9910d1979327e038806b033a322c06a80c700e201ac012801b032a065c69580ac992f067489d4c898086039c6444c958bfe14d63618524834f331c66584411991030e0d380c300e201ac29a8d0119fe11046824535a34a030c0d381630a6932462208cb4888b112c222453580d6327c65244d98dfe17520d3c53508b213640d38e0300e2384a0d3c53508b2069a49ac289012d14d626c80c3234a01c47c581631c1514462da88250ec513668d280c3088e11347078163089a069e06180712345030e8d28029003624c40d391a502c6030c26c85110a6a114c710453580d63292288c4d900d632940d385110186136464881cb0b52123c2608cc3126a14d46ff4935929a45946a6803b01ca24d2648c06d1b85253606b80c722ca45f417d493580de37e406b80c700c2329c17d869f0502388c16088728a6b01bc11e8df889b3144406184c1034e01b4035844d08963244654853300d6253429a806d1922072c247806109b2439c07a8c9489b3136449a494d80fe021464084a1194524d6035853500da32440e5806124ae1d42061c1a7234a14440388e051c2601c40358ca108ca385c70486f100da37040e584b701e201bc6fb80610052006c0618e110ea21fcc49a8425091e137c349864e926b17f44a640c380e201ac65084651c2e) (ReplayFast.packedGroup 6 0xcc3608d6704f2175437f85ab031a0e1295ec4e716e9359e8d9848909963eec06f848b006a08c481983eb08d60e2c1b092bd144a287450c8a1509ce157c6b352bd8e2e29c453b89ff148a0d4420482251e554aee2658488a5630e241d687111c42132c34592b1091941d62d89074a57310248b052b790461f4a95ac05f084d4ace20491ee9acf102428687fb105e1f944218d67093646fc102808f04be0aaa958c03504f1492e92592ab09114abe2d2924b09194ab606680df05f54aae2d485d4a553294c953c717142d4a9612f91bea5470eb471052a18ab633f294fc225085e3c9294ec2251db94a6e538862114ed4a6636989f8a3bb1814300841d23b91b862b886e10de549761c6818324b94a4e374814d0aa94a4636f870aa51f0d3c37a52898ce21a9205ac05701694a1e273850e99830fdc66052798c861a8293ac1bd0f4d169601a80230b49492e06f80cd249549ae048849aa4bb165c35c8700a4b30e2418583a70701492e17d913a8b4b0fe41f585a4a487108c301522380ae02ba8d9c59f0ba9414e3608e7c9f770edc7dbc6e70e1d3ebe20490429c773eec7db84411f5d00a68298e3b0052488c1c583bb249646ca911c38b1c4138ee82985a323b21b341c586bb06fe490c71d8187224611f404683b9244622bc92bc71711b9492e04684cb05ae488a710ce210e1d490e2d1847d0716023481a82f5244a1ae435d82a50552165c1bf80a9030e0ea407080270435488e87a922301c147361c791cca483020403f88cd24d2184c6af51a38dca1b228cec0cd0919465614a86a4a1630e3c8915053a16249048295193a0ca0dba829d195233a468c829870b059e1ad48c9894ca483492c134905306ee0eec1c580290b5246cc265848d24820fac921524b8716492c35a9002a4970e2c134802922e21c3c246837707760fdc1fc83eb0d92490437d9243814612ba917ca7b24271c5c5105211858a09fa8cac0db01ba4652900c02304352c1e018907a81b31c5c5834029805203628ffc4ff006d036606c848c8e270edc38951b3a0061ad438551a7a1ea1a92389c6e70e2546963fe8830a347467438882cf04fe00d424680dd238a25328cec4cb05a246528cdc94b0b0d46661fc83eb0bfd465613f80350919464e2d49034a30f073c08a818ca2fb0eb4829517b8a021b22424c6df22e1113e2278848a2c313a48de90630a19438607b90e0a27f1ad4380513b89961a9289cc2f30559449e2178614a1e7211c420865aa1cb101c82250bd8426180a85ac847108142c62d185d4a12f1074257509180ca425a847c2d10d4507e60fc82cd04fd414e6f78710a0971b7c387503f821e04da81ec6cd0e012dde2d58b76a04f039c858500783ae461a7dcc1c521211e460e287908257012c0954d0781e2341a063c0f3018d38c60788e309efb03b40ef4f69896e16e227ac56b09e93d9e0ec922e9ebf0aec8d94ef98986464a773c1d323311ca607887289a57021c6954935808a24d2736c2411cd911162298444999f071c66748f78b4623da771c4c324b13b6e07591269d9b16ac8ce4ea18086469a74ec0eb22c1098e15d826290d303d44344861897e21823e7c4bb0f9d217e15e885e90bb00ec42e4e0383f6380a65dc05f1975325e2598c969d37074c3a9487181f621c2652c043194932de2d88cb6911b16a4446413b80ca04ea741c0fd00f539f61c4903c9cef0d7c75a4e6b83a64652732c66120a5395e16690069c7b0eb41ed4e3b8b2e1b1c1c24e2389a20b440704e218d820dfa70cc30b0689385e1d6870c9c2b19c4709c3af1ac538463118e569c170b1c117478790561e1a095c50b02553826018801f043538168798003002648f2701c329045937fe0f8822c9bfb178c3004df7a27e05c26f7c4cb05a2198c3484c8783de321a6e1c5c72401370602d81369ae33e7c7d486531ebd359e204924287ff0ffc9358e6490f31134030444f90f2113a6abc0fd060532661c28293207d212643c8d31109234ca43cc879193134ae03580f9204d341e23184e0997b03e48cd4cbb852617f465ac1f3043132760e991fe993703ac25c8872992f0f94248847298bb07e48254c3d83a20dec167832f022a05441e0815d20f613f46ab86e50aa1304676d823d19692ffe8429094929b45ec1e0493f8bd21204333493192ae08344b743418b56403219cc08d00da0d0419c90790d920fe401b48cb83e208c2448c26f0549222635e86b70d8641e4443c2c7045521de15a80f70d364042438c297109b016405647bf8b6206da063c19d018d1e4e2208d2e8ecf13a428647618de2193a3a9c59303191d0e02180e7192d1cb60de80f30f4d169610a86028a4742fc3cb925c8187067407391388037006c061856f117a10bc465451b8a0e1b221ffc19d032e35c2061c0c3024224fa1e7c48f0845088e0e581798a6604f206bc523084503562fe821a818f0a24049406180c2116422f8fea80c33efc2328fc480370f3c061807102f23adc1118eaf00c20354063801b015e01c460885ab129903560388c11129a129406a406180e201bc754803d1afe039403080d70e7e024c1408ca9073f08dc74e42e78a12108a06bc06100e201b4716810300de3aa401e8757046e04a41228e9d0a123b3487280d59d821164764406180e235fc0368e2d020601bc754803d01ae03540638025032a)) (q (ReplayFast.packedGroup 6 0x4dc69b88360a6e70d149b8c15d06994dbe169822aa6db06940b852bd899a10e27bdc53319093dd61718ff699f333e47ba84471ef52db65b592bd16d94dae89d84889cdb00f403b4cf199e2334c7368ed8a6d30d5c50c536786ae285a9b2c34902321b229b1ca1104c229ea9b0c44b08ca34028bdc6e922f54d7e336868704ed4d760d48700a5270c349ae4cf1a52633c29aec30f006d4d6e16a822aa52709241198cdca0ef34247b7823d1e6d3e163748501061e1b2227fc14d2526154c27f84389d731ba483b4eb39f0a3db41e48eb8878b0f141e38eb299e33c847368cf09c0b01a47025245a48a096412a824319b54d6608881130d914d5e9a88f21048a33c29aac1ef0f212dde070809f16ed4d4e1658302a6a308fc12b8cdca5cf425c973534d8d9a0d02973c9ff06a228928a2c78f0eed0ea61d49144a4bb140c24351df858a0bfa8d8ca5d0ac228d223dd023236211ec41f4b6796ce158c2af8b2e96cf2c8c2b08b66a2c32b342b08ae8a0b7156c4f14cd98b56445c0c14cb19c8e32c42268e448c5f187c3178a7481b31c5406c4b738d32439a4f1c5ab0bb125261f4843a913f177c32a481188e22d620c1c1830beb16ac101c5750bb1060e44f82030bea060c38a8a788307227c10181828777219437642038b560e341dd86bb0e01060e2fa87150bbe227c1c6934920ae250c0b9818304060c1c36092c90b662944408905b14cd080e44f838d075a0f6c82b818302fe17d438a837f18ba0b1413c8a5114ce45841d6838d06fe07cc10083d920ba16ac52188ff0bb2170c4f18202902313a42738b72877741741c683bb075a0dfc1ed82f104f223fc0138810913f17d4909894906161aec18385f50bbe4d4438b8cd923be286c4f58a1509d21b5c44f4949a69a17d49a892130e2e0eec92e838d25ce286c8b08a15115e25229a8d2a70be9252666c86b520a225229a6c5f5269a4d3e38b8a22a69b1c542fa49cb8e2e1c544e54af189d2139c57845f58bea1aec9a5c5ab071a1c02379c5790de5477e36385bf23bd4d261d69162a68f42dc26f45f596fe17d299ec465172548be51291fb8e3229f25bfc5c111fd1e8e3d1829096bb15e48fd45f587760e3497385ab0bea0eb41ec83db06fe0b1413c8021004e2d74928933d036d2d762d588ff0bb2170c07089e38142058c3df48a38ff620bc70843bb871a0eec0bf83808beb228c9a285f5071a294c5229161245d17d692e8b7f16da278c5ba8b5d0bbe139c204850d0ff620bc10685f4a68b16ac83353438c364d062bc8cfca66f102499b48a3a6824d0c5b588a2929323fc2e180e101422522828c3b90d161c32451c5ab14a6237451289c720a205cc47f85b30b06205440b87f90f421d9c1fe88a3095d4d0e92e8a68a0a30e341c0838520a20eec91885c311fd4d061c685ab22454cfe2e18710a67b0eb41ec933b82c6176299cc5b311fd4cde2038b0e96d713a42768b6aa59b0ee4966837ea4bb16ac2df925c9297252c8005335a0aa0f7a999c4b9057a1d32998c655265f252c2c2532d806a0862995c7f30efd4bce2d992f2a65342dc26d45238562148a451c08f11454c9e82a83daa64b10242038b16a6474bb424e480589da2012990c55b0ffa1d9a402c8050b051cbe3978828a63f1d3441085b4a543186c950531d82e606c23eec721097e1f74239531b8bbe195a3d1c7a310654c661689068a62f178436d8673262b089430b4805900a14e2989c94b0ca94a9601a8506a2c311c4204876722c21fec0b98843254a0e12988d179087d4c3e2048767261b46942fb530b8812226234ec2e50d394c262ff805f04293fbe2178feea60f19c42d99290a60b1324244530389fe1b22980c46b07fa129a97fc7550f994bf68308582a5f716cc32a92f98ce24a4282bc3ad20ad4bde2648486a5eb100c82252f38ce21c2a978c1f3259d4bbe360870ca5af160496b8586a5db1f943fd52eb89d24002974c021006a108a56fcad108062b7a84bc35506ae27aa54fc6d70da62a7a053c5b1014e425a45ac62b1461006e00d88b484e30c441bf4203804e080c13880e0a5cf022401691b2a5cb1224971c4c909964a4296bc17325ad4b862f086730cad4b7e36b86d513e518ee31d862514ed4b7631e92db8c5629d296cc3810706022c18852d78b66414a96ac08901160e0a188c311062600da82bc3830702022c3609056a5a7037c06682fea0a7414c96452d1875a0f62967c2c504f1415e1d6905707064b36168870c9ccb0dfc73286c8a59704a484081dea5930eb4387509b80ca426a963c4cf087d4b163668cd8a58707dc10a52c186160edc1c052bb86160edc1bf52a387d6122a402c805102945f61c4917d25453f4602a80ac9a5f3f447f484471a5d4ac616386a2a49700a48eac5a723a946ce1c28381059e09e2802c6cf0b5a24aa6b3c6c506fd212680286ec80534ac401447878f0e096a014c0292366492a014c0291ace46cc42484889acf4ac46b352af8912122c26591c50b494aa618583869acf4aa495d8d67256248ba6b3d2b123664aec6b386cd255e0e2c01491d90912122c2d580dd22e244ec01983f907d61b040c68c990c054aee8d992b110921224014924aa56346cc1d692b10e2200a495d4d67a556359a44cc899123d4afe2738923880e248c44cc8991061359e8d984890916037c06e9171006a) (q (ReplayFast.packedGroup 6 0x1aec37e86cb250a0f648f292e6a50b03f403582c903b24a1445985cb01c14a1607e806b28ee05349425477869e04842b7816aa50b0eb42e5928525a122f61a781210dfa28641ec88bd28ee059a45ec2c9117a1b3452b86cf148e23042d981210df61adc37e86b9290606c44b68d7d01f6450c8b384c90cce166c52d8a55075a0ebc2ef84e9141227cc96f8932a9070ebc90d5477917a230407e91431c2651daa40c1c103c951fe38c8a24a50b1bec94281b4a8fb22b40da547b889a31aaa3cc103039604f2a3bc35513e551d636686cb0c9d51ce14f8216a8e31bec877546f81da01daa36c6cd00a2086c0f982170dfa430488782a8a8d71f2c4045469a7820f6aa33c5dd205740ac2f854658e7a3292a31cb250e2a2c9a3e2c7cb0f89518625084289e3f03ac9f284931e3d517e078923ca8bb1c5c8b0545b8b9645c2a2cc0532189515e36686cf2189515606e9028a87b03840e9943ca8a7156c9f0c6fb0bb1466e02593e08cb34cc423886590d5e466a998c47126615146130836ea62b1b6c98a544f86fa39ac732544d813e0ab28bfc6cf072645faa25c53d086d33a61698ce8a89316b420c85208b9b1b942e6870e8703074c1c04f27844a0c241914cfb9e4e33ec66b4f279e4e08f411b8eec9e4f3b741248f269d6303c40768eb0a88f018c07782b10e9951161d783dca597040c0de92caa887167c2d5818ca8831bfc1544dab87ca11d46d5840e9ee301347b8472f89d2177c20485f108e21cba82cd04309ce416294ac4ed252950ee137838306fe1b1408d8e9b0cd92e16a1d8b8503363962a1fc69f1bdd044e08781130b2d50f637e86fb036150ee0ce8b849abf06740cb8d5ea8730b4c1185437837e03d43a854358d221344387543385a209faa18d433286a50c47b782331e6d50d6a1a824b04723c82a1acee5047e3b62a19d43304aa093c1218ed6a86750c411a82471e4d50c67768edd04763bd2a17d2d10e1d39762d685269bb710142f84d7d9afa2fdc0ce8bb09afb066c0cb8bb29ad335a40cd81971af935a66b4819d1cb935e66bc8d489acb359469e4dd79a9e375c0cc8dea9ba3373c0cc8de29af337940cc8dd09acb371c0cc8dda970b35e40cb8d648c7b18f45c2542d803e405a5c0c20d14e118f631586370c7a2e025c3c05125852e165c38b850c4e2e0a5c3c6230c662e1a490c6531241239647280e0a85700fc03b5429845e08ac19a9078a84f00bc2125425821604f2a11c3910365508692f8276a83f13242c98d7aa83b13246bd541b8b6a0404a0cc57b0319505e92f904ca82b0ad484547618bfa1d82714c1bf1c51504e15f8826a8230f9c25d8432a81f00ec03b53d7a7ae0792a06c11902a1502e184836c9ac3020c0408d60a1bf06f486f90988407169c10154099c2606d23e4c7c90e89501e02885ff0435501607a81dea80722249328602a803112426d53ff898a1a0a9fec59f0b7e165a9fdc2d5045d4fe625984dc93bb277431689cea7ef0ebc1ec53f586460c940e4813ca7e7132424253f180be4e22832d0650b0543fe07b90fea7df06940c653eda0f208b29d9c03d020a065c076817b276601da9f5ce03087e4c4401a833504594fa60e5852d26fd36fe2608dbea7cf12d42978dbea7cb12ec1f3843084f704140dd817a840309ec13b82010ccd4f8e08a8e9a8283072c0a053e187c6110c285840ca7bf178c33453dd8d0a1a8a9edc6850cd11f5e3fb87d68a73040c2788538a3a716bc8e953d98cc6121a9ebd0af00ed4f562238fd2a7a716bc82753d18a6621629e7c68523c14f3617a86a2a38f0e2c8e353cb8a6a180a9e4d1cb04de359a9bdc73500ed031e02180c69c6312d47184f5f838a3d7a695c5b326f524d60ec8d2a91230e2c44840e981d224d2750c0e71d4147f62cf8dc292ab16848fe48818b4e2552371c6e306ba2202681c0671a0545ae259916aa3e701948f953c7837a4dfa91ec459008201da42cce31089a40bc42c8017000a48f29e2c08119094f0e028906ea7830bcc17680e0a39f167c8e753bfa0aa1a929dec05d08453b4e0cb84911da54eee2e285d4a59b1c3416892cd0706046c0c651d78d12475a968c3b30762038289cc38925a1155e04f91388aab016402e81ac895b021c04684ac829f053c2ab92bd0aa94ee60a283489ee303e40584ebf8bca105c2ff43c5878a3dc41e68ebea76f181430085e508454ed636286bd068d4ece8498732a76306b40b881670ade486a9d7c39123414eb62f382110c014eae2d8903ca7530c3c83d53a78bce4e0a0c0c03703024b62981c6e926054e9615582ad05de09fa9d1c35714254e8610a81f11d714e7e34393930d494e763158ad4a2c345842af8563159d4e6e50a840314253d6620b84f90a493b86044808b0709364e7ac8ee10512364a583cb0704ed4e16301805d27094e260469388870307641c05385a70a490a9ccc0c501a20bea9cbc2c504f54e562d28486a7270b141658668a7230b1413b538f80be17fa844c0db21113b6e0238edaa71b07cc13e53098d8a07d4984538b83a241ea8ddc031237520465ba881116f54e261f58036a2770fac89d8484a70f122c2f2938587d6180a9c1c021006a490a9c0c13d001e209a9bfc10302794df617a82aca6f712f47f85363a6c6271a9bcc65304c94dde1fb8484a3ff01b40ea811923fe05429bac5750a4d) (ReplayFast.packedGroup 6 0x50c1408693177e37048618bb9176e2eb415c803d00ee1cc439c878f0fe6099443484dd184219445e280bf176220fc2bd93b2977f1b343678ba10852123c37d86fd0d960bd41408195036621745dc8bb718421fb43c0824504822f1c5dd869f218a0d845e48bbf062a217a610c69310d213745e284b103a6308a5e7c6cf180a309c5da885d032a06745e78c1f80ba04da1c0c0a90d9a1b3c14f8c2700b20e045fcc3eb28c10e06054829f184e01640a186cd0d9e1a4c615838100ee00f45e78137015610821c0c4b30d9a1b3c39c87f309ba123c21040a985de0bd4140869307fa01046558381053e30b422c80770e6a1ce43f680a9262630aa054c29f00ee1cc43b28c2d052e30840a186cf05de1a4c3ea87f310d230c4264915d183e123c65b80a909ba04dc74d84b9179e2fe461a910d0e120d9c6124c1f8d6e122460f86690d3e30ca8aec57b0b2645745fc4c1f890a156401a83e1185208ac25a84330c1a307a8aec1bb0d9e01dc9d98737179e1df402a8bc1826e0654a02438185020bd41778cab00820ff40a186fb0dfa1b3c34984af07022f0c5da845905262e8403b87390fe621a45e2915d09a24c4c5e084850af6164c5d881b303764ecc6e08baca62712449fc515d8d6e2f2433484b925ee13742488bc08703050c36686cb0502515c020915d070230b28aec0410d9e01dc42e8733032a067439e8dc123062f72655c041180a3054859845917660e061c0918298471b3437e82f721ea43dc5fec08726260aaa1c0d37b0e7d050e1c081431747058c9f0438185de00c435a86bb0286043417a86cb07024b9c115834887030e045d180ed18152e8e1c086cd1746009401590f5096200cc00f86cf0d26314c2138c4d26ae11648ae4ba381ba050c08686cd1c12308c1c0803105de2e8c0ec8c5719562ff46264cab8066007c6554bfd8702050c086810f17fa302c0768be90386040401993570e621d64111813d189e14a421f5357a47a314a5d1c6b50d760d1c118949a82872e8c35d86b90286047c0e99356a93708dc61d4ba38d9a38241c08025005643d4a1e8033003e1a4c5d18c2d09621b343678427184e525e22c915d24792e8e1c08025005643d4a1e84b10d2600fca4b9499117a2e8aa4cc6cd0d96192aa4bc3810d9a1b2c128864b18ed515e32588bca87b03c40768c14a68703c42318ba389c2435c03b4381803e0bdc80b838117492e7e569871716850e0636686cb173e192c1c04b9f97220bd45d5831505ee04043498ba3021a043c5c68b8f038642643b187f3173d2eae365836117552e7e0968b9f01ea138a5d5d2e717352e7e019801f0d9a1b3c2478429015e2e7c24b8b8897472e4407a86cd1c122e4c17b801f0066009401586cf05de1a4c9ab93430d3e2eac25c94570fd613742478429173e124424b8ba317121324a1e80aea8af2eac5c58033004a00ac35b86bb0d720a04853873d1d422e2414b8669172e0af40f682650ca62e8c264883f01c2164c0a1811ea6af1bec2ea5343804a00ac35d86b92052075c0e9811e998742dc26e4c138926067460948bd85ee0e0445e8cc318ee318c6348453231a2e9271bd26924ca0aaa661c8bd07021a8488a8c62917b0e0445e845f18ed31ce0ad8348917b0e0445e8ba4974300d40118e36917b0e0417b901700a6318c1c082f7202e31dc01086b50d761b2c17a845b0d4231cc9ad816502b60d249738c5287030bdc350838108ae110422a845918d631ec5d48165202e013c62c802317be22f429492c687030e048608ba118ca319c2328b9e98cb0164a2b4ba1a3ca112c2328ba087031a8437d86cd0d761bf436782f705de3194210934309560aac3318cc307d6132c87b8427004209fc1c0924a98cb319c2328461173e3194a368165184e093c62653438df61b34367842100be12ac1f58426a4670af491952458f4e47cc76ec0170861339e6738ef51e6e08dc6844ce799ce091411c8cd299cf3b641288cdc84b3339c76e82591999339e126824f19cd41de922935720ed415e0e9858b031d39860b28cfa9baf046c0c54cfb99f63984a4b8dd719f63984a4b8cd09cc333ec12582510472336a6ebc23f1999374e22684411a3923d647a84208b13127c2c4941c9b8b1a1435048cf919e18ac6e249058e2e24126c0c38920ad35b6273855f0a1d21fe462887f1172234c2388d6c87ff0ffc6eb490d8e2e37344864d6d811a021c0448d811ba639840ce8d6c9ba7023404380891b02374a256c5ad083212b28a3c0870116451a989c01d005a086a487c7170e2a243a770c47126261602729c2bb0e4537661c48ee0893b024424e40618c36114c0304dc5a6862382141c2831b8935ce6b98e5303363762a4bc24504ae094476b4d75833635d26bcc38f06b24fda6b5cd6b1af1525606880cf036a0f028acc0c522b1524e0458089076e4aa2a48c51d084d523ea3e948d81160224a45510981160224884548b87120e0a8cac685232a4f6aa44d1f90955479e2d78391207914d62d684190a6a479aa34c39328d1521e045808d226d42f620f90bc912309bc1c58891290b0aaca41c0fb015d51ee2f3821123cd51de1be86c8a8e71b34a3948bd8d9622f4a388a5e917b0d3c37e88bd07be51c49b448bd8e2e1bec45e85d4a50b102448f51e5975251ec63b48bd869e048445e91e502e214fc0b351e5869e))))) (q (q (q (ReplayFast.packedGroup 6 0x95411f824b1a8634f469d82291a720f246a247a58c120adc34c84b50f4a1f643404bab975632040ad8d4f089235325d5c44d1a992e9e0ac815d190211446a74b9d9a7206ec0e081bf1a6e35446a2921b0a8e15345d68b9d19d234f25ced21b0a9630f469f8d4902b232040ae8d4f08a214a45ce8ba58e1235525cecb9d1dc6002487c4b9d8986184c04182c100da019c5d68433046e1f4c84f87d51a761e1439c885f062a2e5c8508efb00ee34e46a38039037607040df8d371aa235140448115243615342a381f71ece0fbc01b4b9781da34e25c9d10f1a76056411a8d42972305646a14b8f86e20e4c8264b85a3ae1a92450c8a11a3211347e748a18882111c6964541970a228229dc5410a761b225c6c5450a9241e25c5cc2d184e125c5da4b898a9e1b2256ed29323d51ae62768ee0878b2bac56e929515d10bbe2d884a6834b0f147594149a47e383a09dc13b1c3612546a6413b892e12446a54049806a07f49c18428805300a409d80491721050e32586a0809304ec36582f500920d849738c0a809304ec024816528a6305a024d3e1062a2efc09d81430d6a1aec0ad8be306920d1c5de90c1180a2f3437d86fd055606dc9278bf71afa42548908048827700a417b82f502760c545d5915105ea1b2c09d831525ce0d845ea828102922eec0148bab0df606945f4815b0bb106960ce8043037a409a0a4c2f502760c5401486b8827700a417a8281029201bc5e182ef17562e945c680f5037a06940b38b8b065a46ac081813b173a2e243ad8297053e429c5cb8b9303da2ebc13184b1096e2e3c61181d3174d06965e1802905de2e345d2814902861bf471b81bd01ea1b3c5d881a5032a2ffc5c742ef82920bdc1779100977b01445de4bc3a7c2052401482ef05ea0a040ad8bab02ba055c19d8b9b17162e741e381bf17862e4c8598bbd171200e40614bc38d6a093c5d4869f0e192efe02782f7202d22f626788bc977b1b340f8821a917b4d6c01a843e8293052417a8029172a4f8435a86bb0d96059461d8c7325cd052601486fb0d9a1b2c17b82f5117a01b45de8bab0292308c06985d50c9651525dec8bd02b64f825dcc1bd0a5e04fa5d0c4b50892138245ec8bd00521bec1408ba117722e345c491ab26762e2a5dcc8bd174205949f04bb3804610e25d0c0290d6a1aec36582f705ea0a041a492e717562eec5f491ab22a22f5245ed49900520a7c45e90c104722ea245ed0c117251ae68608baa8153040c391402982861b2c17a80a900520a5c35c8361062a2e84196832f176622f434f823701da018c61b8be5177230fc6218083037a40bc99948bd976603b435c82f50d960d845d0832f065a0c5401480a9028622f4a1587310eb208dc5dcc6cf17ca04ec84a8bd117f606945d84bb38d720bd4365836117420cb40548237180d2e860548ba11766094460d4bb38d721b2c17a93e102ba2e845f18163179a040c60681c917720d8418a869f182a50f460e84b9175d2e865dc80830d724f840ae8029015200fc03180ed17422fac0df82bb17661a7c5f88bf50972428439a8077247a11345f68c6517dd2ece35c93e102ba2e84054825117e52e8607680a9177207b435c93e102c600a414081bd17662f5c15d8ba104a22f7a5d0c08300c61a7c5ee8be109721d2485090a70e6a099491e865317b22e845ed4bb381da02a417a86cb0d720d8418a803f0d9a2ecc09d4bb985ea1b2c35c836127c205740b1831500520a5c054803f0d9a2f9c5e98c09027603b45d9d02f0e6e515c03b4baf8106394a5d1c5c322e11ae601481430d9e2ebc5d98c0b17462f540768c5317d22ec40de81950156077c85786b8976709340544baf815201cc0908167049a2e8e03686fb00520a5c0548063188a302c0f680ed18a617540eb8c23096213442668c5b189e2e8c226873128552e8e15e808305021e3c4138265037207043298c2318ae132462846b98d9a1b3c91e8bbe805302a401f82f5177a2ee407880770e621d6401486b90d960d845d18315175a4f840ae8bb302762eba35cc24d177500a65dc80f1177a02a401f80770e661cf414090c32306123c014824d178500a65de828110ba2ee407880a9007e01dc399873d2306430c39886fd040a0aac03181430df600a499d8bbd05022ee407890c3091e02a401f80770e661cf48c186cd0d9e10845ec4029832a123c03f86fb0d9e1ae40ce8c131afa303c74d924f07d630646068029096e07343318827058630725e1c6cd0d9e2efe2108c4c97732ef437e80a9040a0aac0a186cf05022efc5e28137004601745e180e521862174a0787311772493c60a819918012ee624780e500fe018c37d86cf0d72317c60a8bb9037e06640148c010cc63a6c63c8c75058613144134bc5832a21745e14bbf97ba2ef41408bc310ba067460a4bbd8d9a1b2ca2b4bb998c612546374029890e4bdc24580dd00522ede0c585969763015409b4ba180b21b343678bf88703124498986530fd61f6c23a40a985de0bd405480ed01ca30148598bb281531b34365945701521b3436782ef05ea0a041c08c2d18c642cc149805f17862e8485590c2870302a40a186cf05020e045e78bb1181e2ef442e8195033a37045ec4bb185262e8437d86cd0d9e0a0402f8429091e12ac5d890c317652ec6366805f043607c40f480270d9e0a4c5d08429091e) (ReplayFast.packedGroup 6 0x6f48978d34878f052c15782b717e6350211cc7091a8905e611c823f1a76443c6a0414b83722e3469e8d4d02f235242ce814b1aa2075c0ec81d31a6a351469b922b057e0c7c0408723096607568fc8d4a829735342718c811a7212dc2ce8b8d1a7a019c0dc814b1a6a07540e78d451a6e0afc040874d0efa07941e38b908297353425b8d390b3a05e46a48b8d1a7a03740a581d11a8a0afc18f843d23f214a46a580852121052e2718c810296353406485c91a8605946a7918d08aa351a2e4cb8d1a7a138c64085c9056631722e4cd37010248ac6a684b709c632042ce8b8d1a7a06e49e28c570e45138e0a58d4d02f2352406e8459201e351a0a5cb8d1a7a35340a584b71aa207646a281d71a6a0c7c69c81d3245605e46a484b31a960fc425c8d550b3a462c86f876318b61fcc34984e3091e15642e492c698bb350488782351a75052e6a6859d0295316e06480db07860f241818d4097ab1c64434459d81ea34e20a5cd3902f235246a68b8d1a7a037421c843d23f20fa41f985291a9612a4042923f029634d46818d4503a2076469b859d1aa215f4587476180ee00242194179971a34f40bc8d3503aa351415f81b9039e34dc0408d4d1a7203d40eb8d5100ce316c640844d17fe1a4c25a90a1213e2f5462e8433046e090412283e31a76350c6a987611a8d31766a681791a6a34e407a81cf1a6e02040dc8b8d1a7a019c0ea8d45057e075c6a88c5b190211345ff86930c1a354c825864c98b705e469a815b17a9310e220914097ab05e469a81d70bad05e66a684b5171a34f40dc8d3901ea05e42998d5103b2074c6a28d3724560afc18f8c4282f3353469c84b501ea216464081791a9e032484e8d3b182a05946a141799a7235340dc80f502f21d8c3ae87f30ef6441c5d04179971a34f45dc817917a9315e18d852d1a8631460b28d4e988b15f42db4c3fa4be09fa5eac31f1a8905e60dc81d503a2076469a922b02f235425c6cbd5171930f60e9870e97ab032406d9100971b036c640925b045e34ec5ea824d1a6a350c1968b8d1a7130d62d38524971b036c5c68315045d2e3661a8d53190203b46a280dd01b62eb461e8d3b049209346a08d43188a35541618c3f1a9208ac93493eb1a7e14a45c680831aa213148484c458192036c34f914d060649a41c782aa987f06e416184c3187e14cc6a881d31a6e48ac621c0810e4530fe84880830f4930f606d925a986b320461a8251186f499469d4c359a82095c6404c3185260bfa615c3150461309e80b8c80984b07540a84c23837a34e2610c4c91aa130761639265045e2f5469d4c1b81e2520260cc4b3182f0f9423a4c15846a34f41238d41182703f41639100981f003c84c424f9a76093c6a14c0d85ae362c267802f01c1089e1b3817c802b0724032831f002242848568781002a089a008c00f0022420a3dfc2d30f7e34f2604c69921c1301e1258d40980b1a6c6a64c018e1235425ffc4b720212fee25c8d4c97f3194413f4bf78fda1fa43ae938097eb487421c4bf380d603f40704bf1a7c6164c8d0838d03252fbe34982fc8b7307042dc4bed9a9a038c6a3923f247a11648984beb837e0ad44134be980e603fa5f3c083057642825efcd4d029a12d42598d4917af10dc6a54bd5849a08dc6a183331a792e9603484b3010a03d45d284410892351c6a7918f1a822f845ea882717bd2f560de815b1a692e9607a8069096602145eb8d4117c22f543f690a1037e07040de8d451aa234d45d28ba117a52e9634c8ba497c70e348d04bd781ea0f9c259806b01fa463c91f8bd71aa22f8c0df81bd0376351469a8d3702b602246a79143280235543f6909f27ca10cc294861324360cec69e4be397ae35448c7923f1a8e03f407a83e700d212cc0428be308661f3484f87db0fda428423a940126260abc6a786930cea059417f83031aaa0e3c38483d897c7463c91f80fd17c6353c0b2909d202e350c69d8021046a221c69e4be381ea0f9c03484b3010a50043f587e90fde1f6c413877d08ea0abc0f2867b0786432c6aa4bd7a31e48fc07a84b309b61fb484f8bd697ab427c9f28be317aa35425f1c4b307ce427c21993e50a522f8c0df81bd0376351469a8d3724360cec69e8be58c262e925f1cbe10966427c9f280f500d2021441387770fd22f6c07a8d4f174214bc3498d350c9a056480d4be1855e0ac41598d3f24ce34f25efc77717b52f766a78bdb82ca350c5ecc3cd03c92f5e9f28bd58a6614ac69a8bd382b6353a5e8c69909c12f3e0a88d3483f72eb4010803503fa07ec5e780cd006a2eb421f8b8d0bad2f3e29d843f019a405a5e6cb931a791e6615e82650f3219f25e4c3e5231a351a5e2c3151a7e485469b47d99a9a1efe1608613098603dc34c823d190208ec6a181651a9e34e45d084490fda1fc484f8823086610d433e83e107ce1f6429586511a96354426487bf090d2f0e25a8d4c977f03cc69c4bbd9a6e2eee0dd8d38975f070469c48778a5204f23dfc1b9037a06ec69a8d37022a164c9f1907b071a1efa3ecc013056e1a6407b84b500d240423d2d2691a7d0bae25a80690896095411f824b1a8634f469d82291a7235140df82eb243e004c43b42eb8f4a1f641258d3b04aa350c69c823f1a7a08a46a281bf0d3203dc15b82eb050212d403487d3213e208c8508ef90106194462e8d3e8fb3)) (q (ReplayFast.packedGroup 6 0xd8c0be857b0d06194424642638066045408b8119034600ac012814b01c22eb464c8d3d1712038c0a38d4500ce34dc04080b90e0a1b243848d51038e1d3441082631a96197c7414263838e31120d1c1471a8a326469e8067022a34dc040811701720334258878303460f2c6a482630fb235045c98c810482350c8aa83d3206e0bea1e5cc991a7a1e0c0d18d3f03de12c406681471a8a019c08a8d37010202e408084cd098e133c6a88d4b1aaa071c2be86530ea21dac3ef836310c22f246408241047a350c8aa8d4084c7355426884cb1aa2352c0e3857d04c61d321d0c4c91a950c865cb8c808347045469b8bbb03450c761978b9c834712c406681471a8a326469e8067022a34dc04080b9175a1d343a790a10ea21d7c411909f0fbe068c6aa831d098e13246a48d511a9a184c19083e31a8e1f646a083a10ca219f4349918f0606317464043a1820200cc018827f06c60dc40be857b0916127c3804321896210cc429844917a6320218ec1151a6e020405c84b1193234f4033874d0ebe1d443ef81a31aaa428484f81010062352c18e827f06c6333c6a884cd1a92184c1f38bab08650c766a58d550962020405c80670ea21f7c850909f0e9e208c32891e1063a15f46a884cd1a92353430983e70cfa10cc26a8474863b12c4019801f08f211dc1f2848f084a351a0d1c4b1020200c426784d1099635246a88d4b0afa333c1f38bf8828f326469e8067022a34dc0408117017204040188397038a051c3c187950ebe068c25884cf09a2132c3a88d491aa2352c3ef857d199e0f9c1b384c508f1089e0a5823f048a35045f98c8083471e543af81470f06045469b81c5072e326469e8119022e0404019803117123acc0d18d4b1c3635f441f8d3f0af6089a0d1c033028e3acc3c181151a6e02e40e28c991a7a019c08b811917121e543de875f072e04040188bad195635f469f870306ce3ee47af86c902fa0e84190831d0bb615fc423876f0796068a655c067175a194438186c90cc232aa759c1470f06045469b80810172071464c8d3d00ce00cc08b811917121d443ef87950ebe0e5c0808031175a35447598d4b0afa333c1b38d3f1afa198432886c908f20f9c6a4854f258d3ace69b8e1b1d07123424385a30b2d386e03386510cc632ae9aa8d3e97132eb470d8d51098212f46a48d4b258e32ac5c44e1b9c36394e5e18d489c37152c9634795828e1e0c08a8d37038a326469e8067010202e4019874d0f2a35446a684b5096635246a58e0f8a9610da5d3c65f0e061b223cac4c11b1635220a3c1470f0716746a644c58ca235f469f4263904216da0a3cd55028e045469b80810172071464c8d3d00ce0c5c3a78823006613146a882630c2610ec6a4426381724ffc3288262898b326469e8317006644ac6a484c51a8608d43ec82411a7635048878c80898b326469e861300ce045469b8081017207148508735213e05645d3876119010c5e08b8115098a130c25f8d511a92352c81d843684c7045469b81c5072e326469e8067022e00c46be8d3f03de0d9c3c18795062e098c6a1828102b2320411b91bb1a751e5604080b902021e54853875f0e9205f426184bf0af6352481c8d4a9afb09fc6e582788f07321c3c187bd1ebd32660a28c9897f311e41b18bf8993300c411840b9855e02e4060c031045502e61578033003e0094015814b1a7a0afc15982b91a8a350469f8d7d17e6320405c831106f60dc40608c99180308dc69d40c19a7a0afc6a282c11aaa300469e82b91a7e0b046aa86631a96194415f8d4501720dec69b8363018202f408080330afa333c3b687df104a11e42da83e70a524b1c6a440b99a7a0acc6a0814b00560abc6be8bf319020afc6a280251a7203846a682b91a7e0b046aa80c1017200cc0188bad04fe413433082f307820c3c8bd87091a06354408c92c71a6a4f446a44d7d9a7a0b046aa84cb1a9613446a882b91a7e0afc6a280c1017a0abc08080310d1a09fc1b1837b1a6e15f4667876d104a16da681c7050cc21b22674c6bd0ccd32ae265865f24a9329e0e68b9d065e3512642d033006a10ea63cc1c117fd22f616591d701c20c0c26888fc8a770724032859d18f214ec39887350eb204fc84c8529001e31d46aa88bd1a9212d43d2cbe70f4914ee2ce8bad247a351c1f78077089a118c6a48d4f111214ec21d4c79807e30da63ac4b905864282639c0671a7e020c398882718df35140df8d3898c70f24a0a4c5f899e052c1658bf3003a3a0a606c085096e167469c806b029614b46818d450e3a350407e8c0c8e3b14b40338085038212dc2ce814b05661c743a88c850f4e0654412941b1a6d3076294857b0b692ebe5f38d3e8e972ebc226859d098601a415e80830e9a1d4481787d50e96184c69e8e0b062a307469a85331dba05023a5c083057a130c034859d0e9531761e1859d1a7207048468c1a98b7194c3414c0f857a4de23c8c7911a7a0b1c18182ff071e38da3ddc24d1a851e4625a859d00d2052c3098d5509a20b2c34887090ca235141d190f701c234fc04481ef0f2234da1d1c2bf00da34d40e4831f194e0f0c1d187bb0f7a1d74607874c98af42740b280cb1a86496c5c6c23b1a7924468f984308b934af4271c0231d0635045f08d3901e60fc46a5808507d2351c6a684a9027612cc90c8d4f08aa136c48887e9104e) (ReplayFast.packedGroup 6 0xc84922909108820c546a3918d02ca032c1178d43063634f2190c2211a822f8418b8d351a9a34e40de859d0452353c007813d0eba1dec5ed4229896a06f4224852f0642004c92241d5844235045f08d4d0b3a34e418b8d35037a019425c869903aa35241148d4f174214bc5fb432188920c820eac339010a075219cc4791a9a167425c83171a6a01941108d4117c234e40de8751104a19c419c833d1a7a1a64873848f079a352c29dc437183a15621e6c2211a82353418b8d351a721c74628433d975a2fd490e8e03190a0fd421e930304590ce66a684b9044235045f0859d1a720c5c69a81bd00ca350c1e683390eee209c041800f047634fc86f8d3d062a3fea110d1590a76355419e910f0442350a29dcd4d1a72052c62f83331a922e946a5433da2b2463c6a383171a6a05946a7833d0a5e14b46a484798b92354219ecd4d1a9e115469c84b90b3a0c5c69a81bd0bae17246a48ba507c624446a584c9078d0ce65df8bd8866b150c2eb433389960b2c5f943179a9a0c5c6a08c1317990ca669c814b038206ec6a88bf11a6d0c5e18b8d4902b617242eb431782b605646a18b8d1a722e9418b8d4a864306f42978910862f0d3c046806b00222eb41238d3b03e24274028803701960fdc465833902d5099e1ef86ff0bb108a60b28d43045235041238c571a7508e625a8441222108a68878221982a34ea0d1c1a31c1507e68038d508347499469d8d4d0f76050618a8333065a0cd41948d350a763512060cd4f08a208a46ff8d45066634d429781c9248902e62f1860280f70b5449d4025897e48ca00ac1c124a500465d680330346352403d8d370236047400884b10986130425d8d551aa2352c2c98ba70919004669c80150022355418b87830282009469a80b9020249d2008c0111aa200543c18141034635240128d3501720404015814b018235046a68d39037a21646408bf30992352c04287a68183068c6a480c10fb234f200ac141018234f40d18d49004a34d405c878303f2355430980151a8a0b246a087bf1a9907e60a080c11a7a009469a80b902020b5c1688d451a7e072418f90fa82831e0c0128d351846030469e81a31a92099c6a2814105920b5c6a087d91aa905060a0831703f235520a0c0251a6a030469e81410636350c18a82671a8a068c6a4852f1a9e00446a8807b1a6e019405c814b0ea21d243e090a717ca088411c8d410e120f4c6aa9215078234fc1b190bf0d020a045f74239847a08e20a0c0251a6a02e4080814084cf009469a80c11a7a02e4080831f028305041338d55062e1c8a133c0251a6a02e4080872303f3068c6a480c103f234f20a0c0c11a7a068c6a48141010634fc1688d5503f3184c4664141804a099c69a40c19a7203041668d3f010602e41638d41177e009469a806505a635140e488270eee0f240e481e4802300c40088d3d02820b4c61580111a7a050416980251a6a072c0d18d490a6601ec69b811d023602e40808031175a1e0c8568083010a34fc6a5837b03f208c4332833d0d9105066a281a31a9204040128d35064205043ae80111a7a072c03287830f490c860088d3d062a00c41164011804a34d4008831f06423512008c1a31a9211e46aa8613004a34d40e58533017204043c1801121590c8669c83211a82068c6a4807b1a6e009469a80b90202007c18a831b1a860f4c90a8d3f010615fc07180ed184d15fe0e585330f4d11e61908d41004a34d40e581a31a9214cc05c810105961e0c3d3831780f634dc01980310106021469f83171a950c860128d350396068c6a48533017204045df8d3908f235543d380310106021469f8d4b06421316331943288f3068c3ec8d48864301ec69b81a31a92009469a810106c60dec6a2831f0282442c71343178996198c13f8189091908e60b28c8080f70c5c6aa807b1a7a009469a81c30102068c6a480b902021e0c6a684b51ef61c8c11c8d50862f01ec69e81a31a9211e418b807b1a7a009469a82c91a8a0c7c3c18320862f1e0c0d18d4900f634f418b84798fb2350218bc0251a6a01ec69e83210636350c18f8d450346352426181c30172020403287510faa1d3c411874921260c5c30981010066052c1e983c106c61a04341817d0d2619442bd8d5719020c0c0668d4d091a0f2e8718d4a8643068c1908d48862f068c6a484c3004a34d40e180810172040418a87830e4501ee018807b177e221c6a0407b879600c403d83168797068c729432189860c5e0128d350102070c133c10101721c8a131c23d190108e618f8238834700cc21c80251a6a02e408084b1099a131c6a88d4b1a9a072c042859d0f4e00cc294843a80f70c541164025804a01ec6aa82cb1a820b5469e823d04762e446404147847e354a03dc1a3004a01ec6a082c71a7a019c08a8d37028e020405c83170e922e4c19041a3822a34dc012807b1a820b246a282c51a7e0d9c1638d3d03de051c06f80b9020200cc853909304ce05f432886530af612346a5407b80f634f40d18c810062094c6a183330459068e01280cb285901ee01280cb003e08f43ec8c8100f635220a3c115177900960d18033004a10e46a44025805600940a581a301c2038c0a38d45193234f403381151a6e020405c81010066098c6aa86130fb2130c6a08bf3190234e46a682410376350c3a6874f0e5245543af88231a96))) (q (q (ReplayFast.packedGroup 6 0x42843c08c87062a1d444128141004e01c4008814b02f2352c04680e10592351418f8d3502a214a42a58f691aa105e66a0825100de34fc15c8d4d0b3a051c640806302ee020c3a887c118b505de0a0806f1a7e07bc0a38c810482350c6a0802700e209440ea8d53029602fc63782c907a6038418b830305f602346aa86930502352c3298798828301bc69f81ef0572051c64082411a8635342ce8d41004e094403180df0962133426384cf1aa2352c6aa8141194e072c69a41418ca6020c3a8874f0f821e5c33e8c0f0d260a0417f406f828e32041208d43046e34ec6a6859d1a82009c03881d51aa6018c0a590f7064205e465d84cd098e133c34983d31a8e35446a58d551a72351422c8085058206fc5ff40278282352412881d51aa6051c640814b1a9a167422684b5004e352c871909f0fda01bc69f808b21ee43b469e8177058a1a4c26e923f197630020bbc06d1a6a051c6408c230e520afc6a283d300f709046a1406f9a9209440a38c811a9a009c6a590e30fa61e142ce822100de34f415c8c8706721ca418a82411a6a2e746a1406f8442097c6a48251028e32046a680271a96438c3e687db0282052c0378889058e239403d90ed0cde251c6aa8089057a194c3e78d370e5205dc47d422184be009c6a58d49028e32046a6844d0282052c1108d3d111201ec876866f12423552110c251028e320487187cd214e07546a981ef05721ca418b8d5518de303c16490d0804f35246a684b5028e3204226859d028209440ea8d5300c600440a5808d21da34f41108027058a34fc1818317059235546a28c6f17ce427c3c0843510be14a418a831f179d0b161628302804f05040a5808d21da34f46a484b50b3a09440a38c8100c60ca46aa82cb01c2009c0368d35067234fc331827f075a0e8c6a24339896a051c640859d00c609046a183d31a8a31bc18f833397ce1e046434329896a051c640844d0b3a094403182c1046e090469d8d4307a634e46a281bf064234fc6398be7213e1d82190c2c5186108860a0814b011a43b469e8d49028e320411b8d3b04420bd465490548443051c64081d51aa61a7c6aa8d4d046e34ec5d681791a7e1d2c6a882210e020a7410b907d27be17f425792f68443051c64082371a7605e469f874b1aa212d42ce82510b123bec6a34179858a3a120a0cd4904a207546a980df02f21bfc0a08221062e0c0c6aa8d4d0d260c8471b8d3c86430a042588147190208dc69d82931a7e1d2c0f7832884430504128814719020f0c1908d3d1a7235341108d5509a20ccc6a887d10efa306a110c14719020b0411b82411a76350c14983d31a7e31bc3a5872904410cce0a38c8109960f2c6a6432182821bfc71b414183aa094406f8d53229a0bfc6aa814719023534226859d0d264ab42588063064234f49328d3b049a350c1e98d391a8a05040df8ffb1a7e50ac39a8be68643051c640844d09620b041208d4307a634e46a281bf0e52352c2648d5110d246bc3f841799a92051c6408bad06424ab48b28d43049a09040bc43218502075412884b101be354c0a38c81175a0c8418b83031aaa35343498701052a0a7469f8d3b03da1d2c194c7991aa2194c1d04321975a40d2128cd4d04a2092c69e814719020c8416282fb05263002190c59d03aa354c12883171aaa092c69e86131a9247e46a58147190234fc18d8d4707d240cc21d431b8ca612fc020845902760f946d583810bda44a218bc69f26a509461258d3d03aa354c18b869f05e235546a682c10c2635240a58bfb028e3204031825123f213346a58d51010a317218bc1d51aa60c5c8a682ff059241a43264317849634f41768d4d028e320403183171a9212d43c88d51046e34ec1498d3f01060ae462e431783aa354c326814b04a2133497c84cf1aa9094603880e1005e10e2125c147034632020fdd079045507560a38c81048a09440bccc371a79051e0ea8d53119e092c69e814701960334113414782f235240ea8d53049634f430681fb1aaa233c69c806b02960c5c0a38d4105960ccc6a680e11a9612d422584d107ce3544219901310d1051e69e81d5028d0c5e0bc8d4903aa354c1258d3d0c1a1a4c18b8c051a810c5e0bc8d4903f635540ea8d53119e34e4035814b05960ccc1818d4d01c2352c1e1859d096a112c26883e71aa210cc0e090d50fa1092e0fd8d5505aa4d6c92d80211a76405c0ea8d5301fa301a0fdc1d51aa6092c3048d490c1634f418b80cb03f608aa18bc1d51aa6092c3048d490c1634f480b921d1765093e15b90a0849735340bc8d4903aa354c1758d410496353c0b2910f049d092e46681791a9207546a9844b0d2a16742618069119e2e843f687f3213e10cc21a83e70a5614bc6a58d511a6a0ca426483c70ea108866108d4a82f308840ea8d5302f2487469e422183aa354c467806b002208846a0823f049634f469d805103e200dc1f483f5280d08860ea8d53119e052c07e90ed02f234f20eacd4d0b3a34e418b8d35037a01941108d4117c207546aa831b1a92362c8fc803509c6352c9ad8d5124a634f43bb8c0d17b90c6e6a68d39174a352c18b8d350022052c18d85331aa20c840408d371d36164c5f1907a864308846a08be1062e34d40328d39037a35342ce84b5104e1ddc1148bdc863734e418b8d351a9a16741108d4117c208a46a784b5037a) (ReplayFast.packedGroup 6 0x1f4e21b84a68f9f158c43a47a38bba4c52175c2eb14f21e8c1758a790dbe1c645ae8a208f471c5453d42eb8f46175c175857914f51f262b7855285d7484c3e487a3255629045198a730c521b4c47e89fb0b4e167c5278a650ac6100c17587668f931e8c2ea47bb8d9e481a3d1c7c90bb2156c3dd8a7b0b6616fc2e08a6514b629cc276862b0f46218c400907314651f263dd8a7b0b66169c2d585a90b3e173c52789731482299427485c114b6157c539862b0f4621943fb8813208635b47fc8ed30b051eee2e087ba8f8349fc3fd47bb8af21eea3dfc5dd0c4218523ddca5b11a2234c53986d90b7e171467e861b0c8628cc90b8a6d085e17743dd867123ae185441b882b1c22376c4e18a410f7b028c23d47bb99fa190c5368a330b86171446888d320d21a9487a82c91386085c5f9820d1e0a33542318f068f4b18b41128f528f47234446985c10b8a170c52d86d50dda1c5c1a78a21277e1e662e285c320aa1c241ee4227844e3f9a125c38f04951e5e53d835714410d4e5118a7d06a627f23cac20d14dd14862d685208f230174a484785a37637023c1c627262d1e061a3834905a607ea3b7c471129619523b5c6df16b91d860a6907d02da4a4c9d0474b8612215a394c047081a1f2404a472386ba3ad238ed05501810cf686782168487090c19e4695a64a2c942028b528d0312d442c467d837a077a0eac5e303de02e447b81f300ae0a6c0ea45f3a5a217348eb45c9831606440e985948b3b023c1428d928aff00c401a92e923ba109a271ca2f144e10245144479895e168c24684a8886b0d641ec43f58d0a384a05dc565101220343e5877b086202fc05d81de87af1304295843128d615921e6d4052102446a1e5c4bd246d06ce0d9805503610f1e13092e086d7195c940836a874f043c0c643a380aa02ba1d0d1790875096633682ab09963622121cce70486096219ecce704b2090411a8cd686771ad481a427d806a09dc13e82d1127d0ce63d185f2866709bc1c582aa865b510c380432987f2122a190ca61137a3844531431d8d0a1c3218dd259128e0e9c08a926906990c5e17a86a685d70d548fb42cd881217c2162c393036105b602d805102d90ae61d7916284c732bc1bf42518dfe0f62127c30b2751092e17a83d6844f228422c8d2284431d5c094420b8abe3eba0fcc26f0cd907be241866c83ab02b4065904704f1068e36286bd068905e682782fa82ef03ec02b80b1215216c482790b2828f043c9f7414181e6093a060c39107b501ee07a916880e301649c4402786c21bc40b440118022009c06680cb018a051c64080c11a7a0acc16082bf0572089c11b82411a8235546a28d3f1aa634ec6a183d30d3e0a4c17e401180222f0c6a48bfb1a9a35542598d4b07e2362a037c0cb24b500460a38c8100e2004469e806f065a350c129824d186e3502037c027019608ba008c071002234d401380e3019a032c06281471902018c11e8227046e09046a08d531a76350c1e98d4d1a7206f4037882721421cc484f923d00f6351c00480050e461e9c112852910a646dc6a4406f802234d469c81bd010602045e2806e80f7009c07180cd028e320491e80771a8e118c22685fd00be353c6a490c50ad646da038c0111a6a009c07180cd028e32040318d45039201ec6a08d4d028234f418f8245046e354c0388d3a828301ec1258d4080f701ec0a38c81049208f40a08d3b03e234f20a5c0cb0461050601380cb028e320411e82311a7901ee03d8d3d0183051c013824b01fd01ee18a80111a6a35140e4802701c603340a38c8100c608dc122823d1a76354c6a08d4d00e301bc41387230e62001491e80771a8e11348078d4880df009c6a680111a6a038c0a38c810106003c69f9099197640bc6a3873724790046038814d00f6051c640806f00e200446a4854b0669004606087cb004e01ec69c8d4d00e214a407181471902004422684b51dc64f9421a8d551a9618346a9943f1a7e0ae470281c1173a07e2060c07b028e320403788090e62009c03d8d391a9a01c429480e3028e320412282370482354c69d8d4302ba353c231946f247a159401c8d470a1232ec2fe8d3f218a0ae46a484b51c0a0c74637407180e201ee0a38c8117d2009a038c011029605440a38c8100e2351419d832f00f634f2038c0271a7235340388d490022052c0a88bdf062a038c0a38c8100c606fc1258d3d046e34ec06086130c1a35546a9869f0282351c5f6923d1a961cd46f78bae828317f432440c1804e038c0a38c81046e34ec69c81bf00c63bec1228d471aa632ec1998d3e80e300440a5815117be009c0668147190246dc5f68bd6804f009c0388d3d028e098a038c1471902009c5df8071055e0b546aa82cd1a7e35340a08d49049234ec1758d5305b612e404182531a86030437886a50c9905066a68071059a34fc16a8d5501be009c5df8147190205048078d4723f20c6c6a54141804e051c64082571aa501c601381471902496c1248d3a804f051c6408d41004e01be0d18d3c804f35346a0802700e2052c0a0806f097212cc6aa8d4b05960234070406f82ee05040378d3f0572020c0a38c810482350c6a6859d1a82009c038825103aa354c031814b21421e04643831502f23554165831701c2082c1e9948c82f33504128806f1a7e0ae46a6859d028e320403181770106)) (q (ReplayFast.packedGroup 6 0x4294337c8310ffa1d9c2ad85208c231b7c5a0871916ba2b4a1b3c35f113509b61368d41084234fc31e8645130a518c32884e908123d845c78e931f9a11b46a3836706d23ec4384866f1fba176c2f482bd20564af47e286110d0650426a3c409158a2afc3e085c1157109b61368d470d961b7c834925f0d1e2ab413b4d479a8209b469f86450c7a10846a389851a922adc0ba8e931d2e124474c4d4989d210247d88e9302ea340c1b24d47884218f4322898528c613a42048fb11d260d94601cd4518051a0e95b868286cb2b0c5a78b4706ca1b4ca334d458e2a1c644cc839115b5340e38a8ac498fb2f7c1c98715132d300e633870084db09b436586df282e2ab685885eb94261c6451a426d84da2ab469f82cf04ee17ac0ff863d0c8a199c3848d03180631c42be8c7c955b35046a2838f1a7e1084a3186450c7a26142048e9302ea2b0c38c8aac9a8b1084380863d0c8a350e6388c67092231da6a0cb190e2a2c5a69fcb391a7b1c5459d4b8f9fb63f342be8e92930b2d0c38a8b4089c728dc5148a3109c628bc3e08a2a84db0b3c210826d04ee08040ff87091a061b2c69f426d84da34f436590b10e022e3c4c28719132d34f62108d3d0d6e199c3848d3f8c7a19146388c0318fa319c2be8b33266e2c7269ec26d206a1c045c78bdf0e2e261269dc26f1ace07e232fc59f0b7e1b0c35e85950cbe237269cc59f0b7e1a1438893db11ba0dc489f4d378036379a457c5a10aea22ba46ec5bf0e15189e2e1915a865b17a49f941898c4e18cc59e4187a5921ad41c490530312061c19648af8b7e174a290c64919f9104e2098520914f0dec0c7454f8a9e10fa3f8c4471e89079e1c883de83c3079c05b81e080db111c764406b880e17743f8401b80360d3c035806d11b90d0e048829080db006c1aa88af069e0d0c453406b80da01ac2bc816e9a6b188c8524d278b3e1c02691c5a123d9339e25a843099a319cc17548af915e0d3c00d4ccf8382077a457c8af110a495a65dc23b19a132be7778ed90c263bda2f8c5dd0c3a17c2655c6c906fa50825c1ccab170618e45a44cab8c5a188c5a1487990f234c49ea8fea9953199c33682d128412e461678ba090f321e45c88d26994f49a470c4c999dca1bc47754c95883216b464a4c938b5e149a643c5e703e218022f9c5f325a24642642c3b70639320629e816a98bf15bc2eb428398be0a0a639cc73033606646f44c738022065c6c14c6fa2ee32f262fcd73033a065c6ae4c5d8b3e169c2834c5b9b52067475d4c578dfa0f7a628ca37188b1c5451a406f80a201bc80b4c4398862b6438a8ada98871c5c38c8b4e812f025c26f4c378ab6175a488c3b70e19004e92280131221163e040909a84c7163c2649376849f093c131907a93cf0b8c17489e6986312cc24984db012f42dc04b4c2b810601fc0428d96984f3724417886b2459149627d8524950b2a141a8835515ed2a165518357150914162768aea8a07141428142c58b560b12281c503006d308e25a84b909663f92610c38f07b52f4625c8bd0983b0ba44c44c1b8bc219cc7704c199b82307c3014c15894a46d2609c1f90996472a606c94d0e2130262f5826d0cd1301e60381c3037a072472d4c07980e06ec0e28e2a980f38a47124c05871609bc154426384c60e1a600c4cb27b12ffe0458e2297f712cc07a801521d52fe60e883791bad226630f889897ef0eb45fac38906fd2ef65de902097e307040e58e2e8297052c80b4bef825a06b25f6c4b918112fa604182b121412f96041807f1b292f8e07680e51afd21362d486a7095603ec255884d094d2f8627681750edd1f5e34f93de88d3157482287d708d12f7e1c9897697bb18842ee8dda97b71b9c2df870e97b30c3c8824bd78c9a37f25e9ca1b12ca05d45004bcf83a6063a5e6c01d284d2f267798f6d04663cca5e2c5e126292f0e04382a6977f00cc0118136977b4af48d642d99bfe0b625ddc17509d22ece832940a975f15bc37f927a975b410460f4bab81ce025a2f7ce411c6617bc71f4ba78732502a3c0c6c50f010aee15f82bb1e212e9655485948b8f13f42e38dc30dca1c3c8d181d11bad2e8636086bb0d8e30fa2e5c5cb24752e7608b8c248b9317242cd412f825e04d401b493b837624ea18dc30f06352e5e0dd93b2845303d41144b9381ea2e825c8c44b1ba52e361c5943a9713020ca234b53897243fa2abc3910aad29ee25d8c9294f3124460c48618d6e218219dc5a90675243e25a8c42921b24344874a7381de3ac2536c0e5281d06be17a81ae94cb14ac6df427b832e09ea52dc6e528b5293e03f8d608327073c0c94a4187724b32519c06b278506061c6818094430c3c9b249fb896245aa4e1c38f26f9095612a93508a2314449bf4973886e12aa4a3c217043607cca20493f80b641ba49dc0e72265248625091f520da32f247dc1c3284923de14f817691cb16a42ec48d3871a0e4c9c848d183a248c21e8c3d10e0122862c9883e91130b4433191c288a316dc40e8776844f089c45084510892110c68b4227844e222422e84551a4122267df84631a29089e1138fc090eb43c47ca48618d7a1b141d042d385a608ba3e0c5dd0c3e157c3e0485f8db63c9a42ccf1b06b6384c34f94448f831f048214435872210d2404c6e302a11fc63e090e48fbf15d48e947d989d241ac2c181212639) (q (ReplayFast.packedGroup 6 0xd92105d30f041a275a0f5c2c503d62c7459d9337166a1f0473f8b2883d70b1410582cd16462c9c590861f0da600647098a8d061214b42ef8471108e2154420882f0cb64a34906825f13a208140d7401980362c8c2ef8471122a246448b86710d1215b444f84890802102c420882d1072483430a861703d611b427684f3163600642f987d501920be421884c1266205d44c7823307224c9c3848f7e88db17c477042cd89d211b45a68b490bbe0b3430d85210ce2181c70993cd1536276c18490b5251914862ef84711dc2227c2d9884111fa2a6c18486db108d0b362ef84e90812247c16688290da21b9c3938309153511b631b84e9081214842b6930b059a19c42af86e70dca11b4596452188122d142ee86d30f8240ac597830905722a5a105c68504161484296c4ed20662c6a290c3f5151a0c245938b210c3e177454f868510aa20bc906864b279a08344e8420b87ea1024274820b16922a6c2ee83090db62e0c815420b87ea1a1431b84e9081211b454a83090dae40ac2ed8667206611ac596820b0abe1fd495c906102ea1a547fc446d8812177436987c120560c248198a8e858b2ccc58f849b167e2cf423884e91686178436985210ce2384c2368a93061221544238727108620543fa865b2002143c130817302ea04844ea82c5132514862388ee10caa16cc42088fd108e0c24549449b8d0a050a1b2c36516760da638b8ad086cb09b45cf849b0a5a13a4204836915b62b5c56a88990c3e45841b2856c86d3148427484090c2211c42ef872f123e15b42d98829105e19c43859061107a1b44975865b06d22152308c717169915b623888ec8937126c296cb270e2e2b3224dcb9f08120624342849b15b62b543e09033159d148638b8b8289371c5c51b446d9686157c8198b2a84db062455e8ab715762b14204826d15822afc20487c10c3e2ae437282cc84db2adc342903315721f0455f418984da1b7c4ec826d0dbe228c24d818904da11b429685df06ce2c9438c8acd164a11c45908521114a15b442088451636206427686d9252a17c642385b3061223f4546436788e2102427483670c3633f42ad87670ff61fd44219061113e4c1c2c0452d831209b436f8b4b0e322d7456b449b8c2209b2236cac1157a2adc55d8ac30c660d9e20484710e5e4c1c476426d9a82518c0c4842104d90b3623884090e5e4bcc476426d8c7a1914136898508120b3459c8b4b169e2d1c23887c111da2cc41b2c67120650b3669e8ad309d210242f882cd02e605d424d8682859b3a4c16681931c9509b65608abd15762b0c55f8471081219cc4764189944e28a41368365032614b4204818916722cd42f888310ffa14842ad850d1f5e13949138b2883130d941b384e90a5a10242368365180614b4204818906c914b6308836488db0d9430e8ab486cb3504a31826d0c8a18f40c98173084226142048e4b06ca102459c8b47059a42921b2c1930812392c569840902e617c469e82cd90621ff4414906109d246f43b385830a2611b429681cb24da4fa2136ca27145209b41b2861d09ca1844204866f168e0b342ad8a7f0a1919be20485210ab614343fd882f0be228c2332c0312549187655e866f156d0d966a0946304da18f432286c309ca108430e898508123a4c13186650cce2ce41b28b8f0e123ec2131c6bf26ee098c8ad461d84da18f4322861d09ca10844c284090d073a4c6218683169e2d1c1b286d30bba3ec481583af06122a62341cad31d2617c438a883116761ff40ba85131a8a266409081b08c3b108455e8ab715762b1455f84090f82351c55c8b8f26ee1a34819426d8c3a09b458b86490dea1c641af8aca84db28a430e8683081219bc1368b39168e13a45a0426d8c3a1a0c204826d166a17c441887fd0a42156c821856d165109b6341863304da1874341866f081210843248cfd1d26156c0ba87670ff620bc2f885ab132919be2048abb15862afc33785f08d07184430ecd4104da518c322863d0842249c2ac898508123a4c69f87e70c3a1a0a493c6450c7a10844c284091d26199459c87e7958605d42d589968ccb34f42048e93171e351c30ec17509371c542d5899884db09b433286cb0dbe4b8c24283f90d920c1c5138a2908d618745998b39166a4cdc2f888310fce126c0478aad13a602444c8871928462b4230ec46b09d218745178409124e300e5a38b41859a156c3b38a7f8ff620bc69a4927881213a4290855b25721d9c0ba87fb0fea20bc83085f10b021a5699c89948c3b13a455e8ac3157e102430e85dd0be240ac41886db0ffa29fc3b3855b124d19966a0826d0ab234fca3186650c8a18f421084e918062b0c5a78b4716821a5436985dd1d263d841b4902a9807191431e8421130a1024749868302ea300a569c71516911a0e2048ac5157e351c3e085f1157220c437293210aa11996331866528c6191431e842109d21a0c5a78b4716821a543e085dd0da6319c598902b060e468a341c6450c7a10844c2840918ce3a4c7e28fdd0d06395c7a48613157e05d46a287008d0710246338d0302ea31f4380426d84da1b7c34189d9962e1c645ae8aca8d072ab436f868311472ce438c889b96ba2b42341c611145213a42048683158627645a3889b059b2d1c2ee8cfd124e186c54c82cd06123b7a44dc55b11461d9a341c6df16ba06260c4871915aa) (ReplayFast.packedGroup 6 0x15c02d81b682ef14042d081770f9122d634486a082ef0ef448a86e70c3627541d788fd02ee22d454c8d7920f922d61ac8aac82ef233c30d817700be10543298359156d05de366861b0bfe2a4c2f281d702ed190632088b48a03168428087c98e2e19049ce45018c3618042f386c50dce0ebc1ac8a9488f305343e4414f8a02053a0bbc61b144e1a9c0bb8478877b0ef43458d62959f10642ff4acd8c361812562c2d124912b0e2d5904e8a07140c2ca4ac194860bac2388a66957f036c06482fe957b31742ec4abb8d9a178c7c24ab9a4d24d6c3344ab7952a321c1a24ab584564d6c9584aad8bce08ac0d1414f8dd2053a54cc5ff227a180254bd22305512a561a2822b26b60bc43514a938c0a17fc36286bd0bce0d349ad92650d452a469848600951f3afc20c8c950bfe179c0974a8b8bca2ef2541caff15da2bcc5808ae115f2139c53fc5e11dc1211e37383bf108d28b638b8ad4944f233c30d862b8c221a9a2e4c01f016106ce0d980b12845168631b86410c55166e27b85a10b92043c2cd4a03a2060d124edc0570359149e1de80e0876b0d141a483b522cd13ee1f492c6883716b427c84fb025e106c2934985854a261415449d99656157c58f49d78d4e03ec23d49d591fa134470949d38e2e262a4e8c30f277116f62de88fe939f194c364499786ae0d54541499387164f224c8c46b2311261602b821a9297461c1a642018d0a080418e493f8d0a373420549338c96176c9ee492784c243ca48bc4ed122d247636793d28c5718ac59e491988e213b40ba91930b0d10062e18400922f252c94649158c363712100c20104d900661018018922750d4386483d905220f498d4399958a2b6c1cc8a9a82ff05fc34a48bd917a23b6476849309223682476cf8d092e3692468cc8f0922125c64648bd9b4e3e7424a8f8e91470ac47884899875e525434148598b8a1a443884855a71641ec423c5c50e1d18ce83d94228b9b0ec432444e38ca60d22117c5c510720f6a00cc019045e138c1af913889c7006411783ad291a0e2462884e314b6173431944e3803208bc62883ad291a0e241ed88390b8a4aac271483985f220e218dc1870dce496447e831b0b8a063241cc5db0cde4cfa189ce6b031a0c4c73241878b7e061a117c22f145102ce07d80b28a4b0dc4136436786ce0baa00dc01b0a4920c600d8bfe8a07006c28147e7803624fa097c01b025d1d8600d87608fab006c468457f803615fa038c01b00e11ef600d93f08f33006c45e472f80362b72393c01b17091c7600d94688d7f006c8ed46b3803650ba138c01b04e11a5600d93c08d07006c968467380364efa337c01b23ad060600d81808cab006c9c443a980360ea2329c01b2525192600d8b768c67006c993461f80364cd2188c01b0621187600d92d88c2f006c9184611803643d22f9c01b2285176e00d90548a27006c81440e18036038201bc01b006d13ee00d84fa859b1a1413785f2845f092c11785c10c2d08be125857911ca092c2bc8cfd0c36176c3718611003228bc36f90510842185c2d985bf045e139c2748b28845f289c204822f0a261fec41782cc845f08bc4f68a31145a08948528ea71052065c97e46178af2175a308c24b268a259a303c21f106d17ce136870a8be30edc8b145db8312310a2cccd37239514b62df93fd24ba1662290c0b301f61a9221ac3af086913ce17c86a488db16fc47f43bb8d0a16fc46e865f21721afc37393db242a4ff21b5d1810b3100668e78018865b4acc1dd41eb8b7e4aaa00cc32d0ed60dac19686df0d9600640f585a90e022e8c1ca92ab0803006c42585c521ea1a9434287bd23ad0dae19680190b62419a196c32d14510d9632586a6865b0cb4516435b8b824aaa196ca37049600640f58a03065a28bc274896706b627b436b92ab0b6624cc2ee8a3086b7006c42588fd1c260d643cc432d803207ac125884b00360e442d887010d6a2e8c47f85c520aa402c38e43178c960c5a167c27f28660b3c38642c58b52445a125ca3704171c5c50941eb98a2062636f86490de5006651381eb03120b141b5820b163a2adc58f8b230bbe092c78d88fd1c26186c2d9867116423b84355801884972a3412584ed1cee2c6a125c47108022c82105c1eb03120b141b592e5084211b442c801b065a082c59b85df0dbe247420486cb15222cd41b28623044a429427284e710524fb459488351e86296c2f993150196194c61f8f14841710241b384f3152e3c6c1ad9071075e186c2ad824b041513ce2748365168911b65998abd167e13a4238846d0b662cf42f084011dc23854549446d91fa2cf454984018bc210021b5c6df0d961a146e6831d25220ecc23642c583d606241628b0f161a2c4427484f3162a177c3718acb156a2a2c589839906121b2c1b586db0802194c88f436b86121b6c359836b0f6e09845d389cf068205d44c644f392261b7c3658685063a4a440ec846d84da0804205c01b1746469a100c2cf0402098ca0b42c5858a28a2200c3090db6211c8b9884125f50b160f58189145e0b141968a2d08120d9c5a284e906ca1b8c54b43658bba0c2436d885b254240aa196cabb06ce2b02162c4090dbe1a146e2831d2522186c0ec826d059e0f0419682c514590cb620482cda14a28c2162c8310ffa1d9c2ad86f684db454c19693da83d7289c0c4826d03d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13b44d04607914a181c3c1499789d2139c4d2492992522a8c36c8aaa92531b6c36e8b78803724a400d45158e2e141428a880310ca1bb45428355132e2a1c29b45158fee204c28a858115d52a1e2178a86845b08b47fd81fd27b5216606d80dd076621620a4ccf90292308227ec4fd23452a4e3738a9295672acc38c8ac89a3b00840564a898d0a2a2418e466d8cda199c34792489a3724541f5913693c327845aa80911345345e6b48dd1002119ae35e93da8cd3008c010868f0d1a09dc242866c8bd319a433585e9090930f60c781d118792a268a4870a93171c544c591e30e2e1f3a4c5c7150e2e2a2454a8afb13160c2482f451b87de146a58fc485283a2c7a27fc5c10ade13fa598d3f3090a1c4406e894c964b2c942af8563166133962049466952b1c5454a458782ea161a100c68504021c2a0d3c1a700db37b422c806c86ff036c13c837e870b2d3458c84711675026e04d80e086ff0dfc0e8838488cf38ec2338fad08923eaa233c44308aa3ed21fdc6c707f509f62f4827d08cd2dbea4282a496bf33945af8b6e9a1b19b4168866696bf100c2038b5e99cb10142038b5499074d7c3334b1f8d1a1c42233c4810cd911860279018889f445422742418a82320c1208b1e847708ec43a445b8c9a455a141c2831905115e672845708ce116c2308d1699233434648844708b23ed2686cfad1a1a11347d54cf59ad6320c2238d69002233d40cc8dce9a0747e46c591e0829311642268f72827704ec0a48e0c99eb378c2238de499cb115c672845d08aa34c2672cd1d08c63f4a46ec45911b9117e019842688af339422f845708b234ca22fcd2d08be3fca658d3fb0d490a0e1418237163d324668784411a2130fe7fd93fb27bd2ff66818cdc8c1b32c45fe8c91196508ee3f8823b187e33dc67c844119e9182e2d390348c131824305860d1f35182679686091e7134667d08f91092e36a2684c0b90caa44da682cf4f1e8e11047ab4d039e5a113479847939a361e4c69242d185a209da67fc6690cd6023469b4ce59fae3f3c2328d1899c310841134c958bfa089a649ceef089a3bc2647c5fd191d31f6073908a850f3b646c882871e212d9e5b38b7b16e215745a647f18fe231f2647d32d084d32360308018990f0a4c978425384a609341208ed698fb31f467248e391c6372263ecce10882338a61fc2410fe31fc422c844d1e811fc63f88f4c984333d42208cf690f303b40f2406180c221e25fec459088e3932586cb0d184121d643a8bfd233e3412610cd091f4211347cc43fb8d8a0fea601d217249a4a4241ac8350fe92ffe2e7870097fb3d742208cfe97db39fc5bd4beb880e4c3487248dd888e3a5229ac4d5091914b631284d5080611a2246c403085e11a200dc535095a10642d68f59095e015c00d947b015a0334246904886d7211c373859f17a216fc46e836b0996121c296803303152f461db8bda923f20ac10f891f2602227a052c13301492bd636986d515e92ef624884971b712d965b280af27492b6656c871713d52b6656c82ea974f157c1964ba58b5249ea5d0c56314692bc60458bfc95b339fc5784553a3fe154a3e7caef15b22b943e78afa973f1b3473d4b9da28e1844a2680e095e31c5c5784b438d8250cc5a1870c97071bfc9e54b6996d2158c2b08a4696d328ac2af8a28964b2da42b08b2495af43048c782ac93b32b5c4ec4445888a1b2220dc4ad28f6106ca244af18dd64b9c32086d704064584376886b107628645c18a1293af20ac6ee450595e21412200c401255524a620c8d228a27275c28947df8ac24afa0dbc5e1143d02962d58393036e029476a87df0aea24a46494b91892e439a5c7cbaf0e012e16326860485570aac90882ac9707287c2f08225085e18625bbc225143d1d2e2f0874a96cb032c17b8ba105492d7610689b292a325443fd4a898e2e1c545444b4f81ea4b2a5a5c35928890616015818491330eb444c465f8cbe34e2200c5bf08012d262d08b82968f03dc5e8457f805a15fa2dcc4b70b7101260f88048966703d4599468181da1a02222c6c10889229e0e888a6968b0e2c69d45cb8dca172a5a1c37717212d0619b8b9c967f0deca27425984b219a21c0c4b307012cf615b8bec9483036c520459d85b616722bfc0210afd2ce60798bea80f7070403d40498042012259bce6128612cd61639428966712d4a004a4fa482293a138d2d504e12cbe38a934e965b1c5c50a4ae99f223e642208fa0888b1b1c22293fc8a0b14145744b2b875a244a594c5ab275e043ca114b2186125142182c29f06092a9e8b191d120652a5e36b86d3154d18761c78a97035d06161c58033003e09c430e8269030a038258fcd651abe35d472a4b1b86124a0a58bc6d7253108be384822e962b0f645d183b30c3d2c4e02d8036924f0c244934b118b5640f2569c59f15a52c3e38b8a1e95a71af456944458b7e2fe4387431383a60c4a030c061088a345422b8d20961b4d8468284531f292c0638b8a1c95ff15d44724af38d9a400a576c6cd15852b862cf90ee95bb1d9c5334ad78ac2158c5b24ad582c60f620bbc20302ed2b4e36185bf174a2372568c39320792ade36a86d314b12ac67b881b6955b1b54369871715e92a662e180e0952b1c5c5584a93877e436a4e9c71513a524569ef91370d1a12120bbc17725b91f2634a8c208a03) (ReplayFast.packedGroup 6 0xf140d786eb0dce41041fe85ab08da21549b387970aaa43bc4f79175156e4da418384e710b61c5c0db43c581b217d433480d908da16ac191864121de1754a2e85b3134221943fb881305d61c5c4e5939b0789272e38b85050a1a0f124d0caad0dd921ee0758c308cd337f406c83230d9a1bac403838d072617d44d086688f9f0d5c50a45cb86ae22ca06cc20301b1162e02a8cf889eb169c27a40d98646036459744798dce0e2c57540d986461f3c23c85cb01b206bc36686eb274e4d9c3cb936913de139c1de822b0b161c5c1b5887b0fea28a243dd0610f0728545e992eb1435172e19181af01b2172c3c18b2e8f9f0c8c953832308f2517419184790c821f3c36a84e70dda21943fb87171451162e373830b07160edc9608fbb23b2162c4a547cf8e2e28623c1c0b9077a0eec3c145cb866602e223cc1af0b9611e40d78a5b09fd172e0d78abb0172307c06c8baf15ae053443d40d993d20c8c0d78a3906d61bac38a89cb188603644e987170f9e2bbc5728afb0ff6100c048847123e111e655385c10b9611e251cc9e9035e1b9c191836b17464e1c27f843d0e2e0bac50b8965142628644d98a1f142a286c9cd842f012211c47de88971b6528a69cd850c83fb1af436286cd068a1e040a281fc84c7098c33349efa6ce157c9b449e9864627a436683951a4e19a24f4c1af076e37f40d786eb0c9a1a146b149b5885e26466088a8519a91e06361878092d3252495184d28fc71c5459245c9a716172431941b38b560e440d946b1a6b23062230c14d0d6215bc230816e86471f8c19181af06b20ebc3738e1312d20b2ca1a85e70d3e18024b4c3af0dce384c16594350d3e4d6c0d1860092cf058455846338b562ca43194915829a15bc54547e3969606ba3d4c35907b91ac62b7814d02d50c8e10183228d1f0d3c1ec4323835e0c8ca43865f875e275442387c8864706bc1918389075e2f6c334432386464fdc0d7432386b206be19181af1a6118661c98b9e835f06bc30c91e722fe329c56c4619835e4d349d381af0d9a4d2c588839115b237f405c85e319061f5c1dd913a8ac72b7452844eb8ab649ec5b4449f8e2a290a191c1af06462bb456c4323835e17d424f83230dd606bc82d85ab0d9a0d041b08c3f01720bf482092e9179233c40298161231a2ac468480cb071a09da24fc6eb06460d8405c81af093e45fc347449f8bc606bc34280b90cce0fac9c291f52486014c9d843258e2a2942191caed035f080c19189f1035e34c4192849f064606bc1a789ef12c213ac81689ae89d70bac048834f1cfe44e44f989e904c213ac3cf87f925ea27b2275cb79051d0c8e1aa81af840606bc4f8832309af080c2ad927316d10c8e26b8641040606bc54f86ed10d620ec52682eb044a17845e286190ce240cc523842f145106be19181af0ac627b20d7c32313de135c175891512c2127c32089f90da61bb4432821f0bc21b3427589af071e06bc693825f251627d2275c64113f21b4c37688650fee1f8c4f68403208a1d9c93589f3132227d226bc915064b080c9d3865f093d0c8e1018915274e127c19189690cbe25c436b864105d62b84376886510d61fdc41d8bc512ce19c42019045206625b2191c203122a4e9c24f865f0c82127c48a8ae10dae1bb443287f710d620ec43187a90fc60bac1928bc50ce247145e2867120660c8c4db89b525ea26ea192ca3f14624bd473f8a58864708942f08bc50c3219c4034903306460ff430186bd0e1a2e8c27988988647410c2868a39145622fc35884eb093a0c9419193f509ae07243ae8c7495c3156c2b1855f24e628aa32fc0b90bc61a1468d926f0cce0bd49c885a50cbe0eb458f49158e2a27f4101871514a21b5c10187150c82290c48a8a350dda100c43287f70ece4bd45338ae114b934c638a8d2d86aa27f268dc68527bd2cc61c7903c96174eec41c498b94aa05d44b649159742294228ad2ed24d5127e56c8dfd0dd602e448a849f0a29025e0758096893f178c326868523c2465424f903c84b30e2c137825891231bfc1564333912201641994915a39e145456c80b91a3609bc56c85150172346c48a8ad904be09ac4c587838d0a1e0c1f591e0922b2b6448a8dfd0dd626861dd864c922b2b6405c84170a2a178c85e8891122a09ac5eb87838d0a2cc48f0451595b2178c6968b0b0a2a1a1489a451595b202e45858d2d0d9a400c1ca85e30b52106437592e706c20ff432093db0d0a0dc41ba91e1206642e423584a125be17642d9855b0dda21943fb88130f06048437592df0a291e0e2a087830a1a16044d04ca78d1e02e2585cad9017234b4347c6850776329a334c0b90bc64ba48208b0b0d1e19a413b8d089a5b2b645ebc6eb17ad33e65b783a3019609fa4a5c94b1b95329e8f086a5255a35ea610c5630ecd2de6123828c8b2f167c2cb47d7a7221f5a288c1cb0a212c2e9ef91e104ee037c6bd4aeb876e329c95d4ac988064162543c7090ba907f60fe86bf01a208aa32cc2610cb1279e34f89e68aa7192c35145518aa61542542cc1119c608cc67b49e781fe19ba4cbc9e71616279c4cb483d907a3722335c5c30c210b36137866b0599273665e8060934b2b9c584847115f9267e347868d01c10c1602b83048cb305d432c42cfa1a60b3a303c4710c0d265e17289cc86df0dbc8de825f08d644da3c1c997133e)) (q (ReplayFast.packedGroup 6 0x40d435d86b7075113ce24f8aff09e5162e1c485a90e021ad435d83ad17ee1c343319023094e21c41ed44f389e6127c275c58b0b5213aa2c5c5ed0e2a48b4528886511f20062279c49f10960bac178d2ab0b521a1493793bb0b8613cc17880e08a4f1f0c87543a984de471c60992250751127e2f6849e8a43101c610449f8a422cb4290849f05fe1bac18b82168a431c5c2d08521212e148456c82ff0dd627ac38a8a230776085c7048361059a287c6ff8bd3032221f2290c52105fe1bac10b83171a61148617f82170c161c5426b8943137d135e375831686d722048d842ff8e2e0dac17f809b1439098e361826288131a1481942ab8b160aaa1b5c2ff08121f3c1b5440984061c5c1b582ff26ce39fc50f84090f822862230c8470dce267c3858d630b86149a1b5c36b05fe2cb2222c6e719090f663738847127d0dae101836b07b205dc17f8717142e17c450c8af5174d0dae38b846105d6177c1ec82ff1166259450086e706d6285c26b89b30e2a288c4238881088a2e8c3088a1914364a245f044d7940222042228a1914362f4c48b436b85d605dc942882920c20dac3c144618e2e1182222c6cf09ee2b4c22244618ca20f6417f84d70e2a243423044d785fe0f64373871512ca26cc511820d01220eec34282010a422ed2230ca230dce211c342840a87b30bfc84b871707b20bfc50a43d98e2e118436b863705fe2b6438a8a230d0a40cc1ec8a1288c30bfc4f543d98e2e286450f856110922f7217fc09b0dd6135c116834f08c20ebc47e8e130f520f6416586ff071e0bfc07e82030bb2193c00c842124320182230c4d701360ebc4238e130f5220e434f82f9005a0074015802f202e10946c78c8c84cf15bc230826689af08b426b8d308cb30d544fb44d789ae08b41a7809b0dd62164344865928fa216c17c85db113209449dd485b87ba49c4543485981361f2637581428f47157c52b45c98bda172238ec6230f4513e60ff8b42829f00cc0a7441389f2104a346c375167d1a0e06287c88c6303d463c438187ca0e0230ec2f50c3901ae318806a8b1f070c2c745578f9e2912191d47311ed0bb659a834c845b026c2d0822d086a026c2d0822d0d1a0c8c1e982ed0dd6191c62c8ac286471a3416986eb05da026c32385a1045a0c8c1c8893d0aae1a0c2e18b3724111a3619182ed0136168411686eb0d1a41744f18575078a006432784210e3a133c0d7468d81361684116832320ba26da1e2c5c511fd0c8e176809b0b4208b419183c501820b2c17f80fb0aa70e444f18ad5275d0f1638488fe86471bac04d85a1045a0bb42a98669075a52541d983910b5618cc5618f7113c623fc2e183c501f6079c8e4938b0c9e00c4a1c83228cd30e4438686b5100d154e04d85a108da08b2176c09b0b4208b437582ed20ba0e4411788fe85db417433483b311fe170c2a9422d85da35e411642ed85da216c471822d0136216433887151286290c4ba8a0f0d1a0bac2ef89bf110222bc52e8be114cd1a36375860b0d1a29448b18ba714b9216642d88e3045a40cc96f871514ba290c5d3860b14a10bb6471822d071e1bac04d83ad1d0224cc17688590c8e50d43488703099e47542eb8019084206ba42dc8e310b51a361d9838f0d1a220c32393fb0d061a5467d80f9055926de1c787110b86171434a83da926709bc5c68e2090b30eb4a4689930e2221642e1869491c708b426bc6eb01360c5a18dc6eb0c9508b611684d7075e2f6c471831b0dce30f4375809b0c8e26dc1068932936f39bc38a8a6712ea255e0ba8a0e91c7135c1d78bdb0572384c338822d0dd6026c1fa865905d6177c4ab820d107a238c1308a0508e2282a4abc9b712ae26ec4de8be11361135e26b822d04061c544a18a43137f29445d0832c92671c544e24919a2c6297226bcb1709ad19a638885c30b8a154e2ed855289af24cc1758669045a026c48c8ddd105e21ac26b86ec923326dc48c92731102156c19689b8923327044dd89cb123124ce375809b093524664d789b1138226ec4dc83090bba14c2334c6eb1d02026c32c8e0b0c8e1c544e289fd14ea1e5494e46598cd224ca116c09b10aa026c11689331232384c47e836b0ce216cc32c496f8bc21ae232cc9bf147a25bc1758a0d0cb229824e5c8810dd647542ba8019242e192c2b08fee9233026c1168933137e28f44b782eb13ee283413083091396220452b8919115e29824e5c09b045a24cc50689f706120bac53585e1152e292c2988e7f14ad14c62af84e70a6124ce1c483ad26923604a468e8105e20be477387111c420f64585869f259e175c0b28019249a01842d3857e845b08b442dc09b10ab1c54537422d8dd6026c3428521137e28f44b7809110aa1eec1fa89f70d0a08b45358553044a0f546c8485587ea1a1481992df0136295c51e8a4b0abe1bb443287f725ea28ba334cdcd075a42e42e185c51265182e367860a82ff09bc5a2948b1326132c0bf45d3947e102452645c9880a00622aac2b716e50f160d983a90b910c8e6198c41046e2ea20dbc2d707b506be030816515d104c62b785d281b320ac8f790a50bee08344ef409b813617d406c409b81360c8c597409b836e0f141a780d9064606bc366934b274e180c37383bd0b9608ac36289d115261afc236907b174604c404d81ac8a07195428141b7864619a436680d92696) (ReplayFast.packedGroup 6 0x10741a341e78bfe181435e821303cd0d1e01b814513a24dbc1a3441f8f26113422c8fc285fb179c108860284cf1b9c36685f9083d094e1a78253014f05b41a780a704ce0bf42b783570ec22e9404d42fd84ce029c37593690daa11b43e782fd0bea23fc9b389ef0a2e08242d9842f15910bf60b68267014e0d5c236809b237641f417e86cd0dd60d3c05a86e7108e0ef45d1820324b610fc3c281af072a473c81e8507170e07dc0b882150b9e017c28b870b13ce0182236c2fd02da099c053835708da17d447f91cf0dce211c1de8ba3023a0bbc070446d85fa05b413380a706ae1b341a786e715e60ef4101839517a207ec0d742fd814e2cbc133c34f04ce118417e834f014e1bac37384eb1c260ebc2e987a885fb0bf4230c84713aa176c5a542fd82da2154053c4610d9a17c417e85ab0dc643bc2fa8a5f14a6029c2ab851b11fe11b416285170b6629a43cb92f520c64a5228dc5f10dc629f417e85f514a6029c2d590ef14be1c642968b04814f17c417e85ab21de1b8c52f85f514a6211c23086cd258a473c08e851714d21e5c053855d0a360ef447f82ef02f21c9a28dc9c714fa193428d83fd0bfe18148dd86be8a371d9c3fd87191566210c1e38b04826716ac099841926e90bf673f86e70be21184366834f05fa480c1de89c712ee297c1018a53239e07ec0d7839515e6155c162851b0a2e145697a84030a29146e3cb855708e229a217ec5f108c21b8c1a7851b12ee271c2ab809114fa265c17e85170c9a13546cd8f83112e02d4566451b8dc61b9c579864d072a2a3c1db8bd1035e358c16a851a8be31b8c230834f0dce211c15c84eb1c260ebc3d488390ba70b2c101851b8d9a07ec32681a315220d12024d403009208aa230c16d0dc629c208ed1cf258a1b9c36684610bc609f405080a720ea194c28d86c9023a2fba296cadb15ce10bc29645bda42e10dc21d83f30b2916c626a84688a2f4e8c51b435786ae2872271c861129217fa23cc05102b6138a0fdc22b0cca07ea21ac415083a194a20fc41f0a2e105c4e743658caa12aa0b6c6e302da238442386e70dc605b41a783650b5643bc52f85b108f210d491745b18bda006431c89c70bea08345f58a5288f32e8c1de847908da19221b2c8470dce1b8c0b685ed0b7a16c45d1861106c916c60b686e3069e16c491745bd8bda006431c89c7041a080c5298beb1cfe297a2d8c5ed003218e44bb884704a64fdc1d7913909d6085c4e386ff0f522844534818f041a2c2c0ba864f1cdd168631e864f1dd9094e1c793f6849b08344e24247841a26f211ac23504a632ec6664235848e08d41268cda89e705d453444f18c4213c21d4c407075113c6273855d12450ea621786d9208641643fd85b310760ea438541af8dce06ba277c30b076e471a240c5ad094d0b163738c85040108665ac842f16c105b6162801d005a05b42f682190b96417442582fe858b12041a785ed02da0b1410b82ff04061bac70983af13aa211c3d485db0f320b2c32780fb01fa40742bf822b048513ae1d78bda890310d416242ef814211ea162c5ed02da0bbc2b78b7f042e0b12177c5ed04064d9c00c840705dd0ea633887be85df4da49b387c1041106ce86084ae82db35e42f6834f036615bc2e5816d13c60b1647282fe84130d5c50f41e793a200da0d9c1770dd64da41019367165e4e8c3ef83d90f2d05b60a6820f02da1cbc32988511d7106be1db8e1881b3022c5e140a58bda1bac0968ad909360b1413880d901560e4c0968ad90bda02940d940d991ca09c42f680190dd6193c31b856f035e0ff42ba92df0dda036443241b38b62408c2578481234106be1778437035d04b610483a9069e04b48168d30825b13ac1d4834f04e20e442d5905d24ee079c4f1856f12ce13c417c81b3243607440b3861f025a13ba278cd31075113be93b91390b7a4e2a275c20309e10ea6138891d075105fe0bf8c04875309c427585b109e202aca1188ff03a613bc23d83a90c6513c6138905d0bda13c466c88ff0b7e170c2e286330142226407080c1059619a2278d05d11fe170c2e284f1014241d49d7902309030174240842689e322644cf866889df16c405594230b26408a275c2710bea09c44f1855b045a13ac102922d10ca20ac2fb920d0ba5083e01a92008303083c0c044eb8dd617b418b8325842e08b2138c143212e0c9424f8143069e09c2192cd31028509c62d4884b25564eec2e185db10b619ca0a1c27102862cba138c14315b217b434287c8841f09d413841438286082631a85ed0031050e24f83250b5a1b3c81a8325093e401424f84f3064a22042f680190e2a13ac96f85ad0bbe123c0a188d7138a29748d888d5141e48b4613826106122194107820910ae087c27784f109da195c3ee91be82871bac2f688e50ab61bb4432891f0ce2050a275d2df135e27cc2b0860a864b127c19284eb045f0e241d692d520061ad4964822f0e1914c6338891e864b14c424f84f30bbe17c4200835b064a1b5c38a8a0f0b4229722f8c49f08021c544fe453189e6177c24f835b0be24b7c35d81eb0a6226e45038a4714920c240ba84ed0f0514c62ef8531061226c435b8a088a6314c450489bb14aa262c2748783a23a2c8235dd2df135e27c44f986b78abe182e37689d710c917c696f896312c225ac4b685a1861214c21d4c5a9111a))) (q (q (ReplayFast.packedGroup 6 0x72c41387510fd2209426d848f092e124c7958f2f0ab215ec2da8529236d00360068ea2866b445479c400d80fe3cc479a84b70896032c19a852911da1f0c03d80630002003466e80fd1e4210dc797849310f611d41408289050a194476c91c31e2123b62258f3101c61fa426d84930b7310dc79743359e6a070403f8f31096e112c0718335104e4c7c3f4857b09b6123c24985b8866b112c19a891a919737cc42cc7531e5d112e798844b1e66115479584491e5a2156066900e8b731564797444b88963cc40668855222a4934294853d10b247e479a80f911da364475188730e7620742dc48558896033479c88cb10a9238e0ce9085278d232e79884b901c6116466e80fd01f23c846c88ea30d32125c9a3887288973cc40718bfd1e5a03f407c8069096a11042258f211b223a8c7958f3700fe1e4439e85771e720adc471457781fa3c840348f31096a3a8c07c8d9100fe1e4439d8b391e5215dc46548e38e9206f446ec15b1c7115de07e8f2101f236440298f311d461e4439d878f11ba1d143f984b501c6070426f86930aed237679880cd091e124c79788c987d6300424384251e2219442fe92211db11e460298873091e124c79783eb0f22108c28e8df290e732940b08df28aef014c07c8d9100fe3a8c07e8f211e6212d403485771e5e0fac0b0815b1be638e408187910e7e1cec3ae8b39044623223c8c791018e17f476c45779e6212d403480f91b223cc42498ea301fa3c8407185771db2011407482890e821d14439877d0fe6407c17081e48aef17f43278577041e4ad246accb51e211d4e0ca81991ce6043c3a948cb8e123cd2464cf3511071c24794487da1fa3ca242dca6d19b91e462128791091e32946f9485999ba3cc45fe845910ab403c79548498dbe4a448a4870c90071fa43bb80ef03ca0ba46834659814e04b432c47878f0e38423a5c74b100641cc52f474b8fee14345b88aa10e962b1a23fc47f095507160df81c51cb120d606e85c3181920a65a28b8d22f91f7e07690868fbb17f4210445799c20062227c44f08ad0b5616a925a8f9f1cd453647c99f42491c7cf887b1b511f061aa8a5e8f7f164c9f947978336010c082808100d2130c15b874d0e921d7c39e817b012a15ec24784848f2739443788e4e8f07020c8a54761833236a2397c21718661c9e5c089c68ddf0e449d5433398a209661a7888483df178c9a6826f017209640f783328d770e2c3dd46b78716244c32bd34d1265192632193408ba350742e842938d3e0a4c9ef46378426084401b4635814e425a2dfc0a725cd0bb635e86c505da4ed21ccc3991a3618d485c926f052641f42df93f28c6b0e642f190b90992180c2df8d7a8c330a0c4bb43f7a21e1a921ccc63707d60fe41cc85bf26090e6630185ff0c92084431b83f700663edc388924b099650cc34f84890c320e6465e909d288203245db43998bfe190c8e692e706c22b6492591f90c6a21d41cc46358c0637fc8fc8693192218d45188657044a27b232bc0631e463cf479f8f1301060ac43188ea48c6f18dc2434649a0fa4e5431bd2f709961c4231ad1f91a1e01a401a85ff0c061a4c6898fb70e221a2c92588cb28661a7c66f8d11192233b467982b3010618c46624625821a0fbc3f3460b96ba287211ac23519e116f681c91b723710bf60968ad884672df41128aa482ff0e2c1d6817f126504be1c58a81071e0d849738bdf175e0e4c37f812f086e10f44a485bd0876129c06680dd154a008c54e818f02ea02bc4768e86825f2ebc5518aab153610bc316838f06c24b9c7cc860b0c9a192c54e8635025e3bbc3128237046634048c78f6a825f2ebc5518aab085e0e3c97383610c5a3e6431a88f105fa180c7c585e508062a840978b828c6b0a8c2fe8da31f16125c7ca460b95562a6c3168baf154610bc1c7836125ce3e64325864d0dfe182c14e8dff0bfa3dac79681b3047a3402305ca9b175e2a8c1c7836125ce1bfc555842f0c1610dc4a484a68c173bbc30586258a2e3cb2305c237046634047b5918f036514c62d486a70d4a186c2984239892e405411c43c1819603241e045f78966124443745cb8a96486a1bcc379245116c63ac87cb0a66130476e82228aaf010403b945f01da3aaa0fbc66503ed145e7058cb088bf007c22f437f86fe06348d9435788ae089c37783a0868f0b2483441fd80c601a4680416da42e493438540a7814e05b437185cb11c105b6053816d003a00b41a781fd115a480c10a884b04a7026c47041fd814e05b4a4380d301a21a44709416d814e05b446441e796b2157458c414f964e33d44d1414d8d7a1e02053c6e304a6029c0a6839302da2c440fe414d82da1b8c12981fd069e079c2b7814d122a13d40a78c1902d5079e37182530412145c31681e704a61b8c101860b041218d436c8517085e029c373884717460f6430887970d4a178420086710aae185441a92f483cf094c37182030c16082428b8635085e05b40fe80a7069e17dc326862503ce4eb41fe86e7068e16c42ab41fd86ae29c20f3d3ad03ce18142ff936f042607f231ad36914bd182e9b38a5283cf17fc2f281e68413082453b45f7a69e29f22f8cd171ad61104296cc730a5a398a2e9c8dd197d14b66398d6f1ba9146e9b7935b20d111b668b83ff088635aa155cc191b82178c155441f883e34ba1a3c415086a) (ReplayFast.packedGroup 6 0x38c06480f91b223a8c0518f2b092e042c0ca819d033237cc7398753074e3cbc2bd84b30a4e325a085c0f91b223cc40518f2b092e3a8c22580e31db61d043a2877d0fe6136c05f94048147028c79691190019028e07c8d9100fe3a8c07e8f2101323ccc0068f3101c6028c7958705091e124c79783eb283a1efc2bd8e73033206ec0f1827b02f637cc085869a83c712d4034876d0ebe1d943f9874d0eee2e4c17081e28e0b3cc425a8ea301f2364404c8f33001a112c59987ed0fd6427c3ed873d194a37cc29d8009086214bc34dc1531c7114ee07c8d911d4632946f980e3019202543828195033215ec074c3a71ce5028e75180f91b223cc424b8b330fda427c3e393e7233638e40a98df28133003404c8f2d014636443ee80e90a763caa2bbc7090c1114ee79884971d4603f4790844b0a763ce440f8b528a7701a479884b5092e220c75180fd1e4201fc59c873b10e503a63ee8ea301fa3c840518d9100fe3cc404c8f2d096a01a400680e3019a014c074848f09263cbc1f5941d0f7e108c2bd8e730a3a06ec6f9827b0f2e1d7c79c874d0a76228a074c7dd01fa3c840518d911e62026479684b50896038c4128ed901d21d143f98b5309ba3ce434d85771e6d20963ee80fd1e42112c79880190bfa3cdc34d86a71469207e3f5873d10e51f7600680991e5a028c75185a39b22337479884b50896038c19a877b0fda168c79584db1276123c24987cf9ce61d46a0f8f2e8e0b038c0648ca5012a29ec46545a3896a125c26d40a38132003422580e301f203ec66e8f2104aa3cac02c85a3046a01dc12b803d1e6e37cc28e87dd0146323a2d1cf3101323cb425a844b01c61cc439c87f30b461382348c5290a7e1a0471c45a3801a026475180fb1e423cc479684b500d2112c34c8f3911060f2e1cb83c916720f7448142559d4603ec79080f919ba3cc479684b500d2112c07180cd0196010403b87310e721cd43e187f304aa1a4c34c8f390e121a447948651037e2f9c53c8f110cc63cba12acf31096a112c07184e08473050479481f38e123ce2089c0fb20ed02f679784b309b5026690c800d9e6a003479680bd1b223a8c089807f00d23cc425b844b01c603340e080990c6201ec85087490fd20cd485384db19ba123c249849701fa3cbc7958f2100a61a6c4648f368133044c79884b7089608e466e80fd1e420ad41588f291e2209543f687eb213e1f6c39e80991e5e0f9c24993e5079611cc2998e730af638e41bd819281333cc407180cb0cc614ec0748ed903e6470c262828106f6209404c453b891e125c60083eb1e5509562258f3101c6136c27084930d2637bc797423983823cc425b844b01c6033419a87ed103e136c2478493092e3cbc79588551af5044e79884b70896038c79c81131e4203f466e82391e5e124c29d84da84733ce40898f2101fa3374751806908963cc412a823910d214ee19a87ec8473044c7908ea3038203f466e8f31096e112c07180cd0cf208e479583350fda207c26d85b7091e15ec6bd433588961f3a12accdd1d4601fc798844b00f61cc4536411380fe01a4798844b056e1a643188ea2817b003479680691e6a112c79880fb1e423a8c05e8f2f010a044c79c82b70d3218c2089cf2f07ce3a8c07d8f2101f233740348f311e6a112c338825502263caa12ac0410bee12443f687eb17f6095412487c70fb60ac4207883d14f1044e79780851d4603ec79080691e62112c06680cb02263c4415886310d261a4489b80188227016407d80f9046a0a6c65a85fd20ed02f675181c101f63c840348f31096e112c07180bd0e621ce439a87cb0fe62fa408984db168e3c441f0848f18023ce205ecea3038203ec79080691e6212dc22580e3017a13845a386931e7237bc7888be9066a427c08943359d4603e466e844b001251ba089c44b1e6203ec7908b471e7212dc07184db091e2aa427086931d46070407c8cdd019a032461d84310a5214cc71c8def1e222e2441085b70af64ddc24286c900661b9c0a840bd9d4603e466e8f310896038c2da80fb1e42033461d82b5056e0ac47948f391e22198c05e84870e0a330205ec0fb1e420ac478882b71e7203e4089400d9e6a003419a8f2f07e202f46c880f901f63c8415b82b11e723c4460081138146222411a40bd9e6a003419a8f2f1e6212dc22580bd0e7e1d1439a87f309fa3c8407e885a817b3cd400683351e5e0fc406280bd19ba03f47908ea3056e0ac479c8f111802198c247903901d232942d18ed91be6044c0f98b12817b0cd479780bd1e6212dc22580e30ea21cc439c881d0fe6136c247853a90ab15ec2db4825833239ca3a8c44b14d90cd679884b708960cd43f687eb0e6a1f1c3ed873d0ea23c8407d80fd10b636423a8cf31056a0adc1588f291e221d446c8882510aa3caa412cc971db615ec2be8195114e39ca3a8c0f919ba1d4412b8f368ea33ce42258f310c364454795804109220f9453c840f049220f219ac44b1e62038c26d84930922364479580fb1e420adc19a400d9e623cd425b844b001a364407c80fb19ba3c843a88b4709fa3ce479791150bee3caa3a8ccdd1d463cc422580e30b6913f62258f3101c6136c24784fc8b6b018c3f687e90e6a01ec001807689fb15642258f3118762d1c79c8aa909fa10da006cf311e6a12dc22580e3019a01fc0068e3900ca)) (q (ReplayFast.packedGroup 6 0x3c845a381e503c63ce2009c0011e56112c0038cdd0aae1cc43e180131d46003479880c9033201c47398f2f023606342bd8c96800f004c0008ea3001a032407c8d91000e06640ce8e731be6046c0c6804f026e05844aa401380023cac751844b1e62065400980fd01f23c846c884971db641d43a287f316a63ce43848f2907ba0f245654013832a0004795800d00063a8c06a844b01c633748518556800f0004795800d00063a8c06a844b1e62038c07e80f91e42364424b8edb0e821d143be87f316a63ce4384887c800300340018ea301aa112c79880e30026337407e80f900a63c846c8807f00023ccc8968f2d00d212d4003804502c237cc0d680430132024c39d83cb104e051c79440459d46004c66e805301f236440008f33000e44b407e8f21000600342258f3101c60324065804516822fe471c8e7321b21e4479b8577132901167908ea31e520f748744007832a06640ce8e731be6147481f40018026337407c8d9101fa3c8400680031d4603542258f3101c603240228195033201c47398f2f0132375c259887b06c60df400080070a463c42022c01319ba03e46c8800d00063a8c06a8f31280a1dfc3f980a3008a0fa41f58f2d1e5e124c59940a39e623a8c006800301aa50143bc873d0026337407c8d9101fa3c840719027012a028c24983eb1e5d03560df81bd1e522d0471c404581f2364400686c10d8e031461d804500863b646f981111465004e0398113002605ba038c19d0215004e75181131c7206f40398063001a3cc4071912d1e5a12d42d180fb00b23c84009873517d23c440ff80d5010a02047978e73023601c206ac0731d4644b479685a301f63c8403181131c7206f479884b500b2004c39a813f0471004e039800d046a004c0fa80d4827f01cc751912d1e5a168c07d8f211e6212d4031844b16721cc411a80130bfa0062089c07300c63a8c001800d08963cc407180c91682045c0a88f29061a044c6f98171007a44b403b8f2d0e6212d42d180fb00e23c8479780851671044e00680030192045c0a8830d16823ca4751844b1e62031402e81571972194c7998f2f010a12cc0898195183e105c00c4113837e3cc4a0284fd0ef63c8419a80fb1b21028e00680cb018a0a0414482851db23c440fa805f062209da04cc00d0d8a1b0436380cb18760a04142809880070034798852900063cac0898cdd28be1cc439b87390f961d643be87f3121e3cb42a58e39014623ec7948e730392046c7518f7d0bee065474d8f2e8227000c795852908963cc407180fd01f2044c7908d911d463cb403f84970a7a152c7998e3900ca06f44718b3d1be63ce4027813f0e7e1d043ae880d0efa23ec2b2867d1ce614240ca903e827f00343608f3118763b6c8c1819503320a041428e731e221a3464e411380063cac07c8d91008e3cc424b8529121e1f343ed873d0a75000e7988003096a4464796409999563c42009ccdd089629b40898d90800714a47988003027e3ccc29e853f1c72004c66e80991d45004e796844b01c603f47908ea3037a004c0a3c2b703e504fe09f855b001a1b0436392611d4603e46c880fd1e42014c294800d0d821b1c2258f31018a30ec08b854b1e5a054c6f9819d00863c7c79783eb0caa28cc0ff859d054e278c4ad413f800614a4006844b1e62032466e8ea3027e38e419b81170a96401c796805d1c621df440785650a122f040dd8e731aee0de209fcf311d46038c0de80a30ec61d743f9877b220e341a051c529001a23ec7b38e7280073a8c79480a319ba03f41ee80a319ba03f479083c9056a06fc0018d91089601fc4808c7c814706fc0018d9100fe14a4006844b01c6018c01d93d728de1cc439b8759104e1df415d839b12763df409f8e73032a38e41be91968007112c79880e301f203ec66e8f211d460f240df80991e664f5c00184fc813314f43488f2c801b112c79880e3001a028c66e817b1b2203ec7908ea304aa3cac0a3834b04f60264a378f290e6e0f240df90d4869730ec25c84b509663ce47968f2f0a8a15242508bca813305ec6c880991e66028c66e8f3101f63c84006827b26861a640f9427b828e14a412a8f2b1d46028c66e800d1e62031461d803d007e37cc76c827b1e720d2c79686811c7215342a386248697095488a8f2a84f700140048003028e14a40bd8d911d463cc407d8f21001a112c15b8b470e5a1fb471c909f0a9610c4796414784aa3cac04c8f33014633740bd8d911d463cc407d8f2100c6003422580e30192031461d827b1e5a12d41a58f39056e1a645a3822926861fa471c8003007a00fc59c88271bee37cc76c8f290376043419f8e7307de1f9c2c8814686973cc413d8f2d096a05ec6c880991e66028c66e8ea301f63c84006844b069651bc001888309fb018c0df8b3910050d2e0bd8d911d4603ec790800d01c61cdc3be870906963ca213dc2551e5603348db4255814633740bd8d911d463cc407d8f21001a112c12a85570e6e1ce43be87f3168e17dc79c8f2f09fa02fc43c81e38792220a0bdcea30146337401d800d08963cc4a3787330e6e1ce439e877d0fe624ec739817b1e56078c24784930ea1078e2258f3101c60324652809509b637cc259885882f7028c66e803b089651bc39c87f30e661cf4798800d0192125c76d85f7194a232a085c7531be5028e006844b1e62) (q (ReplayFast.packedGroup 6 0x1146f9815b1d4638e465281bd027a1cea09fc3eb0a523cb40228df308922ff47998053124215ac2118d911d46056c2478ca51c721cfc3ae93c68227001c089813f0179044e0038f3502fa4634089417d87d610dc0be85590af616347988529008a37cc25b818b0a2238e20c5c0450a8605ec8f48053084505f621b8529000e123c2508d9102fa38e48c6817a82fb01146f981cb26fe1d6c39e8ca51d45044e66e84370a5201146f9803d1ce605f424784a11e6205ec6c880eb1c72066c089809482fb10dc8fe8558827f512c79984631e6104e624a8742821f0b2c16b8f211e52043607990fc8217299497f911a81d338e4072c103044502fe295853311ba3cca02ac94900a9028e2478493084601646c84099808a37cc0eb81d31c723a8c73981970cf901567988f2b00aa028c0dc8f2b1e6201146f984371e5e124475187431b220f14637405580aa3cac7988ea30132028e66e80710b71026621b88dd1e563cc479784910966021407a80451be6001c03281bd0e8636440438c6f032a19f484387790efe0abc3ed87f301c229e426f84cf0cea3ce2038d45f21ae17da02ac0451be63cac79880071e66015471c81031d46175c0de83cd033a065c6c88e7303a63b342ec405593c6175c7518f2b1e623ccc22a80451be6142c0b8898f03ae01146f98007033a065c6c88e73009a02bc76693e3094d0116022805501323cac0388e39021a3cc4051920f02a633740728bb11b2101c609c80bf00e2337205fc05502150106020946e8133015407480bf1e5a043c04c8f2f0b12175a087c0bf1e5a015479984491e6102fe07485a90a3e0fa49de4099808a001c0748c151b22167c02a8f3309760f9c04c8cdd02a638e42978ea3086206f407380bf0fa247cc0cc902f0efa39cc5dc8ceb074e0e6c0e88f28813312ec022800701d230546c88a6d0e721fcc79880f1013204fc26d40e580aa3ccc2318a6d0e721fcc39b877d01ca011426d84b709663cd47978e9b02fa39ca074c0550bb102f68c68cdc8133011479880070746015479980f108c6017202ac0e900aa0264795851d07d24ef42d4948881333cc4074816119ba02f425b84b31e6a512c79740559e62001c02283a30b5203a402a85690a3a1f4a02ac007008a0e8c2d480e902c2337402a8f2b094e02f425b944b1e69015600380450746123c02a80e907d2307c2138031020204340878e39013239ca074c007008a058466e8f2d1e622ff425a80f1017a3cac28e818b091e136c3f6873501d229b4a158d911db23f442d485fd0546448c325418b817a3cac0788045000e46d49de8d9107d629b4797873909263c7205ec0450146517c86b886e808b01146c881ab1876201a02ec48f094202f2022c195008a3cac02e8cdd1d463cc40c5803b81ca29b401d87371e6a1df4667418b8b56176447f912d17f905ee7988cdd08c62ff42a18f32817f06f433e852f027a1dda02ec04500ba3caa022c04501ce3a8a022c0451e6605840ca8cdd1d3a3cc2022c17b1c7202fc0228e7308ba29b439b877d02fb24ec75140bf82f638e40ca80bf1e5a110c0be804702de011205fcea302f638e40238195187602fc24780950e821df40ef81c1037e3cd4794854b099a172c5a0833f262102fe7518089008e0654003817d012a1cec3a087c30efa077c05f81c1037e3cd479484cd195a1f542f98f2f111e305a0bec4971e6105ee0ca817b0e823b6c798417b832a1df433e8ea282df29b4072915e828f1ddc16f81e482830abc070413f8926364209ec7cb0eb210c400b813c807703d401d8a6d0e661cdc39e877d012a48e449d848f0f9d04de0e080f50fda1fbc2da87350efa29b4a1588791b220b7c76c90a91e41044e8d488fa821701cc0b740f9800e050415a8f390be63ca2074cf37085a337484f873514da01dc6c8800920ee090c429860905960c8a051c007091e125c1d18d9080bb017400390168133070c1f491f9087610e495e91151a063cbc29480df09623cd447d857d0eb6424c3ed817d08ee0d8c13f888e80e3001c8a8404582a63372009c0eb19860252006c4970e51001e0038d9101f2337407d8f2100023cd47518f310896038c0098f11001a0a6c11a401380c6070425b808305622e24318877d05d20792006c0071b2203e466e806301f63c840008f351d46070479884b7001a1b1436086c701c6032c61d81ff04ee32ac1bb8e731e520204631400780023cd475181c11e6212dc22580e30026136c3f7877d03be01146f98ea3000e03240ca819901d1004e798849700263caa022cf3100023cd475184b70896038c021819d008a3cac00993290129004e0038f31019a123c2498d7b1e5d001e006857b000e00043638596800f004c0ca8f3100023cd425b800d0192046c5fc818b1e520df40e68f11000e364407c80fb19ba3c847518b8907921df443c4007801a004c0ca8bf91e52046c064818b06fa3c440008f35039a3cc425b80e3000e3c8407e8cdd00c60cd45f34007801a004c0ca8bf91e52000479a81cd01c63a8c00387468027004c7514045892e4ca476d401380023cd40e080e303be001e0008f3503823cc425b8450800720742db4001801a112c07180031d4603540008f2b000e33742ab87370efa077c0008f2b0896001c66e85570e721fcc39b877d001a000c75180d51e62038c0098d9101f6) (ReplayFast.packedGroup 6 0xec0098f2b0ef61cd4a2f8cdd213e3cd406bc0bf121d02ee65e83411ee102ae2479250809b14a40098f2b001e1f2c3ac890f1e5a14f40c58f34807710dc7964013808a37cc01d80131b2100ee02c8007094202bc93183eb22fe108a007c045027e364401d804d0156003c79584a101ad003e08780ab027e364401d804d001e39cc79980451be6001c05784a11cba3cc479584550a1602ec2b2852900a902ee0228df3020a202c3aa812b223502ae09f8d91007601340558f351e6601146f980071e5a14ac05d80af091e12847988f2b121e1f148cd40bb81563cd47998f2d0a5601146f9800f1ce6041409f8d91032a042c795817d1e62044c51540ab817604fc6c8811b015601146f98f3309423cac2858f3108aa39740078e73131e01146f9812b832e3a8a08dc0451be604fc6c880bb09423cac798800f1ce60414003811b021e02b208dc0451be63ccc0268cdd28be1ccc3aa812a817701146f980bb1e5613240078e73027e3644799811b004601342428cdd0af611745cb8ea2823702ec795813f1b22001c057810f832a3a8c0228df31e66003c739810503760f3479840bb827e36440038c3b24c6162480691b4812b04140cb87692219003e09f8d91011a001c0078f350992164c0e980e1012a065474d818f0062007c019811b015a22848e38269071617cc16488ef130902567988f33027e36440078f350992164c6c48f2b008a37cc285804b012a38e45a78ea2812b003c79a813f1b224f8c9b6813f1b22003c79a93e31d4606a42c98193022a13246c48f2b03a6001c04680e11e623ccc0268095091e02ec4508273030217cc67f40bb88aa01146f9850b00960f841f8840d1e5a1f1c3f68b32812b04fc6c8804d001e3cd42c98193022a13240e9808d000e3dc4244899f0b31003e798813f1b223ccc23580451be600ec0d58ea3038202ec07a81df0ef61dfc3ae87f327d238e40e78115001e3cac250811310d20254046800701c2043c243400f81ea07040ef877f0fe61dec3ab8777011a11ac0228df3000e115488d88690016003c04a814100f506ae09f8d911e6200ec0268f33096e02340228df3000e065465e848f09423cac025850b08aa06ac26d87ed213e1d743e3880d14ca4fa420684110ace3cb471c83e104e2131c8cb854f0ca60ed20d5cf3101ea3a8a087c651055e01347b88037050209ac0f48c091e2209948a2810e817701146f983e107d60fc47958f2d0a16110c29580ba82f7142c22183d682df41ec058899f239504fe0228df30027004c7514129808a37cc009c19d0025049e8608d90812b3cbc26586971e7100ee0228170802f169c2104013827e004c83b80131e4204fc66e801702de017c0228df3012a040c71c85fd024e2174140828511a9004e09f80451be602540818e39002e004c094828100762ff40bd83e925a610fa01dc13f007633720b7c13f002606ac094ccdd008a37cc04a81031c72005c42e812797fa05ec4a44095802e004c79880451be6010c04a8f33024e0fac089813f19ba05bc536885d091e1ccc3aa81290a1244f40d5c281011e001c11a91df050d04fe0dc801681af0fac06b8558822711240898f2c824f025400b80451be6010c7988f331e5e124c09381b919b9049e231816e812b005c79880eb008a37cc021809519ba049c7978493247205bc39f8bfd0eae1d7489681291e6a14240c58054824f025466e8017027e10dc5fe803b9d463cc401d8016812b005c79880eb008a37cc0298ea302b638e404a8f2f07d606f402187432596123c173409581d6010c24980950e7e1d5c09340179e6203ac7958e9d1db633743a0877d002e1154799815b1d4602f633e8e38802f3cc47958edb0e7e1d5c74e8cdd008a37cc021800d1e66049c0228df302062372006cedb0e7e1d5c075850b2236005c00640139e6203ac0228df3008606ac79980131e5611542858edb001a1cfc00b8220802706ac79986931e6201146f98043000e072479784930966004c23180bc839307241f481ab1e661a4c79880451be6010c08981e31e6a12dc0099343091e33742ac805301ad078e0e481ab008a383c0b541c983563ccc3498f31008a37cc0218f2d089212d400984931e5e0fac75184b5008a37cc02184490026124c797848f01d62e4c3f7877d03be24ec0e08e730f7e3cd20d5c6931e6203ac0228df3008606ac0e4852903e63cb40f18f2b027e3a8c0ad8f2f1c72124c9e391a90129078e25a81e283e703ac0228df3008614f42a18f351c72062c081875b0e7a1d5476d809502523cac247850900a644920e4c6931e6203ac0228df30086072479684371e5e124c2599347012907263498f31008a37cc02184b503923cac0f1c4970882004a0e4c1ab0373001c8c641ab8d263cc407580451be6010c66e8e9d1e5606ac536816f0e72124c3f98f2f027e10dc79684b509c106ae7988cdd1d3a3cac34980eb17fa044c1f48f2f13f648e42499346831701146f985290a8651e471c417d82fa001c022818a82fb15ac8fa413f87d614a40228df3027e044ca2585431e6a38e40e5937f0eb640bc39e873714da33740298ea30ad60f3c652413f9e6204fc66e856b02f904fe09f8ea3008a37cc0ce803a831712848da8ca323e905f68fa8d91027e0fac79684b50a5201146f980530846123c0be8f331d46329485b8b3282fb))))) (q (q (q (ReplayFast.packedGroup 6 0x1ea03bc2ff040a127c0538177245a2194415920d14e9015602a891d165d015603b8a6f04e2029c02a8a6709ea2974276894302ee29d42ee8a35236210bc376886510c6215c40086ad0b6623f49a7407782661064375845b00ed01ee14c8a0f08d6161a03bc077083215d44aa4077803610642d68575026a104c20d805d895e02b48ce848080ab1c5c511805514de13ac0a140558b5a1b3c38b8a23206a271427b8419289224ac0ea8d230ab6283c2cd82eb0c8248b4130846b10ca087c32d85e114e901364d3842f133101162388fe28083151ca06403d88c63ba201dc5a90b560bfa009c34f227216fa007cbf507560632005c8bd044a2a72003cea3008a37cc003800b03823cc409480f51b2200ec7958013091e46d40ca81df0ef61d7401e8f2d001e03a201ecf310252364401d8f2b000e004c24791b500b202c41c980031e5e0fa405184250b5e40f2009c1291b22004c031804c8027002c79880f500063cbc25e81c1010a004c03d90e70eee441a009c1291b2200ec795800b1e6203d40018f2f097a070401e8e390082003c88a8f39056e0af47908f1100ba21c4349819509be4cac0ef400f9e623cb40098bfd0892003a009c0031e5e0f9c39a909f1e6203d40228df319ce004c7368cdc808304a46c8803b1e560164043800b1e6203d40e085b300063cbc0228df3000e1dec3f681df03ca407c0ca819705c202b460a8e731e420a5c14f8115230e140c6ef8594807b002c79880f5038200f479080550d26017479c80410eba1dec8834041808a37cc081803b1e560104005405d855e04a46c8803b1e5601640038c3b05860af47948f1124a20a5c25283d1060101560228df3020600ec795800b1e6203d40018f2f097a137c3f6875d278e088c29489491e5900f60228df3020600ec795800b1e6203d40018f2f097a070404285551e7200f426f87ed0eba01069e382230a5213ec796403d808a37cc081803b1e56002c79880f503820b840f291150ef63cb43ae8222807704a46c88f3100063cbc038804c802702fc005400f82b63cca005c0031e5e002c2598f308017003c79a803b00163ce403b8f29037e3cd40018f2f010a01146f9800700aa337401e80ed28de004c39b82bb0efa0264418401380c60102005c0131b2201146f9819d01ce002c79580771e520b0c0df800f1e6a000c797808502d646147968069210d004e0078f35002600ee01d8f30808341fca37401380163cac03b8f290586003c79a804500263cb40348f31037e000c7978085000e03d4a1b90870fe6065402e91b4801701dc79482c3037e003c79980031e5e02140228df30a16010466e80ab0016049c24a8c888157000c7978085001e3ccc03b8f29037e0b0c0208cdd008a37cc8608d9101ce1254a3287488083018c22e80ed20fe010203bc00f1e663cd40018f2f008a37cc0038f31025203d46c880870be63ce402a8cdd007a01c4231946f26863cac39887390d3201643c787f31e4201740589251060a0a047888ed903da303a02ac129024d00ee799804508aa11247958f2d002746140b5400f9e6a003c0098129024e2ff2009c0451be63cd402a8cdd007a03b403b87390fe61cc43b287590e6a00ec0018f2f001e3cb425d8069010a3cc40948d9100b2004c71c8103037a426441380ab03a607647398f29073a4432009cf35007604a46c88059010e3cc40098a2b001e3cb40018f2f09760f9c0228df300aa337401e80ed00ee1cc43e584330db21ce43f9873500d2156c04280071876075c05581bb01aa06fc7398f29022a486c2f9833f1e720fbc307803703d21c6c083810921ba14e2055c08700063cbc25d83e70f9610cc0348085000e209c15780f901c23c842688f390f0619e478880ab09b901560dc803a809b430466e403b9e56000c797800f1e5a12ec0228df31e6203d4248807109b633743f587ef0e7a1df46528d9118de06540ad80bc8027003c79680031e5e01146f985290a7e4f940878e38801f011429e912d099a10fc1f98c3500a9000e001813f1b21000e00184a318762e3c01d8ea31e6201146f980af1ce602040dd819701ae004c026800f011a001c15780e103b23ca416182bb056a3ce47908663052e347413c4013808a37cc75180af1ce6065c0dd8081009a003c0018f310946004c0468007196e06c41c680d7055e03840ec8f2905860aec79c86632011035e25a806901ea421a057c003094630ec9ae800f000e023402681d301c2164c74d8bcf003e02b41dc8184809b000c79880131e56110425a8ea301ea123c79a804d0382077c26d81950fda04dc84f80d719b9003e0018f3100263cac22084b51d4603d424780451be6132423e8f35009a07040ef84db032a065c3f48e730b62461c71c40039d46004c79580451be6001c79880f5001e037425884c91e6a01340e081df032a065c65e80af1ce6337400f945f031a1cc42bd8002801f3cc475180131e56003c0228df3020a042c294853d0a7e3cb471c84b508824504087d031278d042e01d8105001e30ec0858cdd197a3dc41c98bfe82173cc40098f2b28be1cdc3be84b500d2041475180f5011a01146f9800701320384157810b1ce6164c3df84890066008c1fc816e821702040dd81970fbd04167518f3101ea004c7958f35038201340ef81e5032a32f466e8459026e2f52026c777009a) (ReplayFast.packedGroup 6 0x2694089934b272e4d8c7ad4113810a03d40598da309262d8c496899d0cf6076c873410fa42e29dc02085ab0b4e173c0598109000e184c7ca8f931b463e5c249810b83ce2d52080c5c1020e19c494480f924f20d8418a80410d9a485c08581d905920cbc19885c308160edc5f990c7146e170c07080e30406043c0ca89e302c606b483d81012082069c30681bd213242ec33e410f84060e5438085cf02d22eb4113410b8ce2041c93c8d6306c104261638048820f03a49444105a21e325207cc0f90b8a19aa07cc0410136443c18280ad0d9a03a456c86e70d4217f48dd907d257a40cc3868911271603e42e7903d072a06b43f385190a0d03e6113820a81d3170c2e285da808302b442592ab0802473c23d80e908c20ef437390c725120102074c5a921de03a432180ad255610048e7810522ee17f423d90c10b861b3438085bd2776212c28b80f90ce21a942ed85bf06c22b640038a770c2639a207cc0e90a2e02b49558401239e190c08291770bfa11ec86085a92776212c02087070e061a9441c85bf06c203e40034041a55602b48e7847b0b524eec2e1840110960104352870d0bb603ec8b74041815a4aac20091cf01d2190c0829177083a11ec86088e50b521b3438090ef2776212c34f866f0d161c240508040820b169441f40418c36156c2d986cd07fa106420a85f900820c1c21a8311072a0f741a781050d5e1aac5b686ed10ca21ac3fb883b020e0424523876714a9042682191271499041e515904309da2c72082c10525be1bb443288630fee215c40081070a1a1aa4526842f0bc22c8a020c1fb0ab616cc364937309ca3ffc8128665008235f41c38167069e041496f86ed10ca21ac43187f71076200408385370a1a29342178b23178a2a32083c50d148d041653b89290e9628da074d1cf0b524eec955884b015a144a06bc06721cd035614e914e817f4e1c269896910c2180a058c0ad0ce219bc425809b14ee254c497894112de24da056d26f0bc602c49cf86cd0b521c0405f82a1064603ec0bc8603083a02b205fc0b10bc64e7c2d4948708fe02fc9dd80e0817f02c42d484ab09064aac472901d225a106493785e3231e4e7c3668701290e194434980c901c60bdc17c84091a361a146e2926924f217f42df80d72696234c08e8b07006248d41b0815103fa001c6038e69017e0b0406a40bf817e3e2206bc5bf24d21a143288693072a11141ba837106c2001c06b8e6901d203e677b82371a1503a63098a770e2e262206bc1fd0a82367c0ab81c5057e02fc73480d5949e130c30988ea817f0afc7d18e431f363a2c25a831f0b1d02c6058926e817b349425e8d1e81634f3c05882f5017a1a7c05f93df00424e441d68398817f4f3c17a85a50bc61b3405f92430b4e0f441cc40b1a79e178c05880bd017e180c1f58203084502fe34f93df0526432205ed3cf0bc617fc10188f4816302f49e783bb01620b3495640bd803e00849e785e327261b3405e87bd0c021a7c3eb93df052a349c41a80b0817b178c30185ff05261f5a058c5e3090a35ec2d291990526180a057d2ef070d02ae3938ef4814709e4967908e80f7029c4ff4077844a27f2001c003165d015640a87b106dd000e03b8003014602ac2f1805514a201ec53384e901324b745eb80af0cda27f423588fd075e16cc2c0881510ce48b42af8918815f0c5405580a300ee29d496e8c3f044a2f5c5768003141e01ec533897502ea026403b80a30bc60154528866d23761e142358191237a371c73c88150bfa219c73a850b245902ae03b8003141e01ec53386cd11b22b0c32f897513fa05d404c80af072e02aa057c003141e0c241b687b10f56217c53a40ab80ee0e3c81e803b0132081446c865f13fa0154528916307b629d496e8a5d05b608942af825b0f1648b2051c09905d6000c507807b14ce01dc02a8a51165e02ac4fe80a312ea05d405787b1102a2c8497589c514860e3c57940af8c8201545288867174248b2055cb2f0c82000c507805514a201ec53384e900ee23f415c85b314ba157c91688651026160c2c0817515821bbc4ba4003815e01dc05582eb03de026410885e303f20e2c37584ef14ea2ae44fe822500060d841d68656815f01dc366934b0dd602bc1a780a722720d4a057cb2f00aa2944057855f26922972057c641165e02ac175807700f6015491688650fee158c1fe80b9040a1e744ba89c50d9a0e248018a4306860b6c71e40ab965e1944320807b00ee1b341c4900315820e2402a8a5100f6299c2749349075a4b5c52e88150abe219c347922c80f72cbc0c380770b3e2cbc59889c500f60bac0f5809b141e4e3413080a312ea283c597859f00f60bac0f5864100ee026c1028a430d9a015452889c5016a02441478d990f3e17ec4a184eb0b8e27f452e8a750612139c6f040a380ee1b345618b2e80f701dc366859f00f640d49a7407b965e01dc0f5809b0d9a349c03d829908d627142cf85e3148601545288ac312ea171c52e8515146901ee0c38b2e80ef29bc03b807b14ba0154528855f014621943fb90e51469028e36a862f0dd901ee5378b2f057204b202ac36b00aa22bc53340778dd6029c096835280ab2cbc02a85f505fe25d44408a5d09da169c367807714de01ec40a886725b648b404cc0a71a5901ee521857b00f60bac560900125ae255a03dc7011256)) (q (ReplayFast.packedGroup 6 0x34546928cc90d2633dc0798d210d4a124416a84df19c61fa403382b30029012600091d4806f14cc471401f935a26a4238899c801f0124007857500821af42ff92e9010e007c02685790dce0d8200fc00f0dce02b402485750082003c35e86010bfe021c211803715b20fa42bc800b0b7e2c3451b400f808201242ba800f0bfe021c974804d003d00de816907c803f0124007801f006e01042ba83ed0af21b34364832706c100de000870e803f0004387800f0bfe010402485750c020fb42b780412082002c36680451b82059c5a086c8801f01242ba80410bce003c9db801f0b562b4410a401f8bce2ad4024800f0016007c01b918702ce0134362857900020d849b981d11f76063a026c57500824edc73886a6803f01242ba8041001e4edc2f38163003e01240b1815700821b343628575001e45d42b78861015a01343c08ad8809b01242bc8a370016018201bc0490aea010400786cd0d8a45d42b78861015a0ca42f385e507da15e4005800100b221fc01b8bd915b229dc51b89cd19ea053c4d689a9133a013423884031f79016636293b70bce17941f68059006e376445688fd0369016608f815d003f40b410a400f811202b400580490af21b142f3801f001e1814109805b156a015c022805900021c3c2f38ab5009215bc43080ad00820ca400586a707a601840b38c250482029c45e898c8113002c0248579001e15bc4308061049501668c3819102ce0dfc1b9838926e1011600088fe801f000447f80490af2010402f809b00b217942ba93bd003e179c362800b015a01144e180a30112003c0c84045809215e4020805f013629dc02c85e50aea4ef42b78861015a0ca42f3800b015e059c8c38ab505060112057c04100be026c02c85e5009215d49de801f0ade0fb42bc800b000202b4366815d0baa1a9c1b08b3514ee218419482ed008a0a0c0e89442808b26b44d4899d13320134316804481132ad430c4087a71e1802024c0010bad002e00080410d9a002c02486010c0a1b1435e805323aa45d2024c00b221e1a9a009ce890ec23aea005c001008202b432190c1002617f484e83f7221e01bc06285d50bae4dac73f86ff02ca056c92683df0b7e002c373834907f611e2005cad9001629da009c6430082026c86080010baa080c2eb88ff0dfe05840b28013231a463c82080c907be510c2df854112ed004e00085d50dfe175c0b2815b0082190c04d8a77015a4e1c86086cd0c06238436186bd029a4fb40058b150b7d002e00580068003171405780b1010e17040248013008202b436685c306821844352868b0cde1c0c38486830002022437f85d904060e2c90b93050b661b340fd937309f20c3c067809b054e29dc5b68cbd017626d452f40cf8bfa0fec31b40898d9a02b402080130b82021c05880af0d4a000438487030d160d0490b80490b661c043dd85cf03f6022406880cf01a60d34501814501fe027435f86c909ca035417580f906d229fc51640f98e2e2b2a06ac0bb14ed034e36284f9061e0caca208c19197a05a2068c30b1295033e06782cf0551033e3668cbd013a089c2fe917525d22d9205dcb4d163229fc59d40898b9e1b341a08041015a06bc0d18a21068a306427c817101765102000c5bf0e1216cc56c836127f629dc00080890466033c38087bb0b9e2db40d28b6714fe042a067ca77044a04ba057c087009202ba058c0870092190c057c5c30b8a18aa043c649010e29dc2e08013008202b42d980af16b22dd45bd8a7f04062db2057c0410b66004c0438a77015e178452286b914d102be05682ea81132c2457e8af712de2b9a043c049011202bc0748086815f02b456c80af0082026c04485ab016a170402486cd0b8617141de86e701c246ec83e8c5d146603fc4f380f8815f02242e786a10d4e02bc8a780fd089e082a057c049011703a43534089815a022456c80410136012436685c50e020ef437385d92386496c045870901f21a92045d07d2376093c9549373072a1b1c32987e713b50226020809b009202b4366892b271a170c2e280e9158602d404486a501fe1764384816507b90226337889901c2384c16c40878dfe402c1ed40498b8203140458089008202b4043804920ba18747098d8128f90126024801d005a01040579399042a0402057c049010e02bc087893c815f010408986cd01a60d04017843f003a022c0208104810f033c024802d018a00ac00e8041015a16cc36680b10e1208548848341015e021c14e87bb055621fa043c087011651042ec40af819e0124016801d0b66031405882150e1247342df88cf008202b42ad88e11342219440981068093031400e80410d9a190c67e86f50b9e15cc38092790d4e4edc1ea80d4802719c493c804901a200b4115867101160224056811b015e524c1d6836115b223c40098007044a253a08dc049251219c408d94092731046e02480d30b824a240178671087e007404580410d9a22b41a08113020b1c045b785cf0d422384082890482270a74129410f871e238438b88b2820f0bac45c88c1252a2312080c0d1005a08ac01780d3087e031400e90170136253c49b89b5124901262e081010ce24a2407c810724f21a8453b8041015a4c1490b85c30b8a18442df810f0bb2044c30980072806145c16382670091044e2df867114ee010405686cd0d263e5475b8f931846) (q (ReplayFast.packedGroup 6 0x46f410188ba8237080c8e7810d0236230a086c10d1161046e46f85790102021408d90cd0b09046e46f86e31176206c3db91cf11be1b2c04188a91ffa22ac1c59003116e1c6446b811b059a0d9a08dc8d70002231a089d1cf25c9043e000871911ad04363b588de8217085c6f8410989e62842083c24d13c9041622483fe82034c8c82140ff886e12a207ccf071e02110478640f580ce504a03bc07714e903ce6fc8dfb08aa37d2078c2ad00a2251a077cfe71fea184c7ab40dd8aba4a1a06bc16b02e2486c86083fe81ab1c54043405d8406017200dc41b0266006a02ed45d00ba156c4ec82fd01a70d641d782510bb1017600087e2803716b4209801b083204d44aa805c81a319bc070870d05921a92067c2cb068d03163789272817f02fc2599112817f3b2425d8ed0817b1a7c83482c9109102ee4be897912f612344bf40b794ee029c09682088163029c4f940af8c460b8c1068786815b15741d440a9837e0432051ca951565026e32c8634811312b45474087800629f203ac313179d01b61c98b9c80c73114030c0010031016e6498cd280b3186c45a8a26809b39aca3b40498e2a000a022c71723f5010600c8645161900966688a7c803f123c17f4015a1ca46945ee400f8e3a482c852400b81222912000d1cf015a0bac012801f0002002c3698b1711fa2c3a005c0ad0002003c00f804d008a0104024861b0e2e002c05388fd0dda21944098a151436285c5e992ea801702b4000800f003e013400a842d00822b64957947d00b20ecc00584d30ce5002e056801f15b20004007805907660134a3e8041013637fc38b80450bfa005430d800b0d2619c434f86890cde279c2eb84d90c3e038c05a834f05021bb473f815d10d620ec034842d00b6069c0a4841f0fe2183426081c1056614cc45f872480b727b45e28a3080b31c4434f84d907b501367dd8ad91d020eb434f8710803f005400786430082007c58c8e7f0431007e007864314ee0054056801f085e2fb4007864314ee178400a801f085e01240128a6914a6297c23884e9080640cc286867112a100960008c36803f003c3218a36802b00040078015004a175c47f80410092007c8fc8643015a15bc21d843d129200d4019802301ba02fc7389483031a16fc5df804d117a15044c38717133901360078015000200942eb856f087602b400f8041087a02fc01a80231ce2037c32183610e2620d2012c6a5003f000462f924c802b000402080ad002a12c42448ff11a5612cc7f44015801e190c0268a770092002c0008041015a005434f805b0bae007c0428385004a0524030841f04761fc402c815d02c608f41598225196602a4650406185aa4e9c9ad40258bfa4ba49ad8990803f002c00780150d3e0104056936b00023de468f8ec71fc20164030823d1e950056024800f0002010405686930baa1a940848015003e018c01280b700b23f847f492a3292e3f0a031cf4d1e9603c4a4b92a31e81009603180250bfa4a8c11b8f02804b00947648ec101e2525a031c2c1198e3f946439386804b03b40318025292e3f7c9c3848b0912321c182803301ba36d45f29443210e066474a40259f7a4e1c2458489190e0c1401980dd1b5a2f94a21908703323a3200fc015008201243528109001600040568693199234946948d1f1a42338c02c9387254603d403382c1190e0c1468a8c8b17ca2e4200ac04100921a94084800111fe002c3498085002a33246928d291a42338c02c80f500ce0b0487384930922322c68a80fb236900560568041001e190c026838500921a94084800b0002005420f8f510bfa08dc7844015801e010402486a5021202b4321804d070a009400f80010bae15bc47f800b00b20052012c06d1d5217f41cf401f9eaa3fb411b84591e1617f47e340158c860e1403a801f0d4a042430d801505820b0c15e87f11e763c5c2fe85f9208221c44538c19050500560318811010a1a4c00a874f0e9a1ddc3f48823104221e42db83c30afa009433f847116aa137c234870b0e22174c7b286e7242901869348f6317121df443c824907923c0c4288fb280b7016c66480f319ed016e07780ed1d5d016636681c1038e07340e58e5f1d7a38b408a938b2696461a026c059009a003c020809b0bfa0004349808700b61a9416a80611ee608f47a0406194e634ac0309497199501867a580711e99016e02c804d001e010404d85fd015a1a7c643926500b6331c7a58f4d00e23d0202dc693001e010404d85fd009a016434f80ad190e0c145f180610002021c0e0805a810f3f0c7f080711fd101860368ec71d823ab476783811d91016e0008059001e1a7c02d804d0082026c1828be3015a321c61580630bfa1a4c41387e900c201b42708ec880c3013403180590082026c18280ad190e30ac000800f0d3e016c5f188270eee1c5c43c405b984634ac7f44059801e010404d8001015a4dac24584890d3e00d401180df01ba39c4925894d073101360078041013617f40058001015a33246928d15038201349b5848b0912348434f8c87060a499401a802301be03346948cef1916338c73882fb057a011c24b80670502326a026c00b1992000469281c1001e010404d85fd1a2a02b43498d1f017a0214026869f190e0c149328d211a5233bc64588d119c603ac15e80d6809b000400580bd1a3e003c020809b0bfa) (ReplayFast.packedGroup 6 0xc59c404f80061c7a023c0030e9900f600188268027016c325400f801e004c1a88355144a15e4009835106aa3c645124013a39e004c02386348027029c1a7888513fd003e8e780131e1e39fc0408047007a0d5403c8a530aba003c0308977014e0d3c06b8121009e41aa03cc013241d018600989e2809f1fd43d68083075a0e5c50881092815011e0098f0f008e39fc04040478026175c02380010666004c1a7804f0a52029c4f18f0f001e02144c180d70242080c55080dd0fea200427685b320e629da027cf0f014e000419985610aba483c550404780263c3c02340138af2004c04d80010109004e2b780810aea00f4009834f14a6013c02dc0010c99013e30d864f14e240b43938bea807b029c4f68355146d004e1a780130136013c816928f146e1c9c53886390aea15bc01e8a52809f004c1a786f50666026c0438a710aea15bc5298a5f00d602da023c09b00f500f65f58080802715bc009403980020352009c013014e0b4c0414013a51e004c01c80a713f100e61aa8a7680274a3c0408001066610bc00984e30f49004e00080870e2a01ea007c013001e0d543b58a688027029c4fa400f814e27d41a88a1a800f17b40078217048e00e416d876b001e001c00988c514c6286c310920d10661e3495690891fee27d405383bd17e60d743918c0300b500e63b5800f000e17b45318621143626f401e89f5014e085c123832110660b8c3c68eed0072097201ec00f048e003c4de876b1436001c5318621241a20cc3c68f74807300f464c400f802610040278039001e0314370400f8026013c01c80590dbe2e8c2f686cb001e15e48ec838b0b4e2bc460184570c22011a02cc6df0b8a175c37886f2801f013c009800700b215e43718cfd017a1a9433889f514c628ec202800e809f004c1af902c808f43040784039a036004c36f80070bda00e402380db063a0b341df8a8880731bd4009804f1b9a0b3493780bd0c22029c52d92e3111600e2027d01b000e17b4023c07f25ca222c2b88039800e17b42108c0310ea430445e8b5716a2399c5ad40378e32299a00fc42f044a0ba479240138bda0622003c00700c228d2006c717143500261d6807d1051001e69e87190dbe226a002d0c11b52001c06480cd01c603f47d08f6f001a01e401b8153003e000c75d8e41037a01946d48005032a004c1d391f90af63e7c259849300121de43f5874919d60b8480f40098fb61cf42398009175500160de90270cfa0014023877b1f221d7443b91b6806f001c03c800d1d7603f407190c11b52381c01b8c5b1d421d043be80390cfa390201ccda91c0e3a843a0877d1f42056c7d2940503823e9c8c28e0f1f2211543e4400d9f32001c7d084b51d7603f47b780e3218201e40068fa5089200e40a98e410a5e08a40de813d028d00e675d8f6f1b52381c01b8c5b1d421d043a2877d0fe607841748b92801b000c00380791f4212d40348ebb01fa3dbc07190c11b52056c0b08e411c0e06f40068fa7006e026475083c90e763e1c4138709056e3ea201bcf6f1b52007e14082891126432477a400d837a00da003c003218236a480b909d231a013c77a8f911c0e00347d380071f321304056873f0ef6007c7d2815b1c822fc475d8c5b020614cc07380c71d4207743d38f6f05020f0c15782fa803f0f8c0bd4007801a3e9c80b804f0072463484e90c1000e02c47c88e071f4a142c6d48ebb18b607043a190270272123c00f82811f3e156437c8d2313c1001e0068fa7202e013c703918d1f22008c01090c11b52316c2b7843f086e001c7cf8fa1193e3a22058d017004602c421c400da02e013c011800d1f3244ac2a58c80801b430480b804f001a316c70340b1a02e013c86081ad032a405c8c680212182001c7cc800d801a3e82056d09f0eba29947d2815b01ca3902006c003231a3e441f18069202e013c703909d1dea00e48608da9092e3b6c220873f001a1f1c7d2840f02b617bc10381030e41001e00184b101be3e446d484c7099e13347cf8fa91f4e3e8468c83e501d63b6c39d87b90f8611d43288d7104fe0dec1b18f87039a0e9407a83151ff6001a04cd0c102c236a492380c31c0d020e12c8083069e16fc93b91cf22c644e412880810baa29a427685b31422029c4ff897702121b745d98319222e2012041c083010b1c5404c4083869e09642df80a7291e0f741288b0a80ff0d3c80d86df111615c403f40818f8202c203fc07f06a2286450e8a1f015a285a03fc5bf0dbe029c4f989f713e202b44fc407d875a0e440bf826f1c42264c04f838303a6267a01dca4512ee02444e3400380fe1c5c08d88c700fe00ec3208003021a0baa01dc8b1021e01fc08e811b118d000e03e811b00fe22c4040812d11d21b5c08f820500061904376855b0076017203ec11b00fe22c4040812d023e0814087807d05e208b2040c10f239e22c404080850106049c4618e1311fa0fd433885b305d64cbc98d4127821e046c8e788b10102021404189391c2623f41fa86710b66251446685e1265e1972087c10f11ad046e087811a823f01fc1aa88e8800722c4087811b0006219410f807f118e4704175811d87ea04b2001c00300fd046e00088d6807700ec93d410f8e2a01fa086cdc90856470203fc10d0236225403f820d021e231a03fc2e300fe020c145879b20c2020404291cf1186)))) (q (q (ReplayFast.packedGroup 6 0x62016c76b005a29a2014c2030071004603d801080430064014803f00421b3436586a500920174a3a863d18ce115463b4049807e0084352801900521b3436594750c7a31ac2248c7680531b3436580290092526431e8c7a809300fc01086a48053526401f80210d4600a436686cb02ca315c31e85bf18b100fe01480210dfa012401f90c105590126a368028807f00a401f81650092514c617403f807e016a02ec0290d9a1b3ca2c405b80b61b34365864f0d96016c366863d18b1016e37d805d00b6313c90c85d480b700840148019188e314c07b86930df61b343678069096a1104626842100a6109c24785d518160fac26f84ab0fd224d402d8c4a80bb314c62a806300ba313a031d115189a115400c405d98a6112400c405580722d7a01fc0210dfa0f7c02e4029804200a4a4c86a6805300a436686cb007e015436686cb04ae08f4031403f80421b3401486cb187200fc3278c4880ab2e5401f805480c7193c62040498d9a1b2c36780488053008436686fd0d961b3c323863d24d200a461982a5009100a601086cd0dfa07c401440558c9e2ea201fc021048a08fc5cc4029930a085a010c07d004200a4a3886cd0d9649343258c6b17524304887806c804300a400c94710d9a1b2c3258b49175231fc07e918f202e319c0108023110e10ec6208c6b0c26110c53b8c7b0136059462c4029a8e200fc21b86fb005201fc4b9402980aa5264a38803f086e018c36686cb0d9e1084035863d00522772035cc7118ee01c46334055a93251c401f84370d9a1b2c367848f08420154014863d1a85015636786cb0032526403986cd091e108410b8055011e2e2c393809b05fe01ac37d86fd2676468201fc06300321b3436586cf010a31a46308465084231ac247864f0d2600a434f821718da30a402a84b9007e025a042c0190d9a1b2c367844d08a631dc3278029042e0124616407f98ca129a02ad499003201fc63b8bc7218247945d48c6500a901fe00c86cd0d9619043938bb5185a430499e4063a9320a0403e86cf0072018a03ec6cd0d962d22036c0190df61b343678c7717521104633842108be15fc029836480d7316462984651735018e36686cb0e5d017636585be80ab1164633404980721c9a00cc0490ed6006400085ea8093018c51b4039805a2cbc01c91cf005a0004035807d10d6210c03687170092212ca49890d11e6242c44e8907251a2422024c02d002a00e4035807d10ca01b438b8a1710da1ff4431906110d6210c1de884702ee2e8c00085ab239e1bac5bf88ff01c2017428285b30a1a143c0248055024201fc042858302e606b407d86a50ce22a0c9598aaf13924a5c5714085805a2b7a03fc183071a1f6457c406d877a211c00a8ba3000216ac1c9806d06822bc401480e10a02027c19e406b8dd602b40554055888a49bc16280fb0dfa2c0a024d1cf015a0bba01cc02d254e1c5c0248039000201f443287f7239e00b450e8a1b0a42006201cc07f04e200b45804025844a25c200ac039005a00540008b2e802b00e40168b0f00720154016802501521b94368801916d22c04596801526d20cb202ac629003100e601280a90dbe291402a86df14ee1b9452f803914e1015601286df148a1b9452f8a77015200040438a370c7614d201cc015146d009601280a90dbe1b9c35e86b5111a400c01c8a7700aa29c4035868527b60bc43528295138e289404285bf015d01ae36f8a7700aa29c43728a5f010e01ac51b4055a39e1b7c53486e514be1b9c4ff8001245e2bb42c589771422042418480550ff228dc82283fd08b500e636f803901622194016802501521b9c37286df0da22cbc34286a10c3602dc05287a30dd902de01685be816300b435a8025200602a48e786e70dbe1af43d7881301622cbc34293db0cce11ac05b85bf014902de12f8a1d13ee29847fe916d141a16cc1b890b881631b7c01c40ad8d0a004c35040258dbe1b9437380a9015600940558a7714be29c417584f1146d02ae0168ad8804b009436f8001010d009636f80250156271c19d947e81570bac36f91cf14ee1b9c4ff8a690c0e2912012d1cf0dbe1b945b68a7700021b9c36886c113fe29a401282eb0bc202ac52284710ede249c0b98a111cfa51fa055c5e1239e2bcc38c8a250dde0e244bb810916362842054c6df014f294c01692a68143085c05540998dca17042a89162811b430488794408117193456740418b4e15d42e89204805b01fc0168391239e417402083c511fe170c34a8e810b9a0f6a020c02d20ba473c04d8325011601041d883ad0c6623fc0508a98808300b404d832501160104334408b8b5641741d980c116162afa020c3910082417447f85c30e1203840508552805b00b40244041859606da016c4d701360124016822f064900b6024802d063606d4045809b25560c92016c3af06360104016801d011a087417f884d0131010637382b902da211c70988fd02ee029c18d80190dd62d2c074879901fa0c9402091e507aa400a04cd27d0f51021611289fe81072ddc4f54081837e0ad405480478efa011a03fc001009101f6024807d02ee029c03f89a100bb0004375849b00b901fe3748049174613fa03ec07d02ee029c4a186ed0ab6034a03ec177014e0fd415c805d156e1bb203dc6cd0d6101e617986950b8a1aca001c0030aa90186001908680b7) (ReplayFast.packedGroup 6 0x4004237807503420bac12f82d1024a048c4cf828d03d2038c16e804e80eb46f423584e900024004175913700be01bc31e86db19c901c638791d5002900fe000804480670004043807b013e01c40258009008600d40ba803f0b4e029c00a807505d6017c31380530cbe01040048043002a0e3c03c83db072e502c3d887ab006501d6000808708e24bac40b8843114a017a038c001010e007403d401988820062031c4470031018622c801880b715ec28340558af60642003c5bb000d00de2cf8006803715d400d4033801e217a012c00f04b9002635d80150002021c004838b239e01d40528b2b00f500260298001010e002403d401380260222000d1cf004a00cc000847b2555000600080030032018402a82db006601bc1758037007a177c047805d06710156001802506b6013401280330006000403782eb0bbe14c435288370ce2017c36c8615085e0062012c003004a012a01bc003004a10040254033800602b2012d1cf0006123c1018015174600cc342802504c60c742f48071075a018a019c203002a000c000806f239e001c1758471006e016c019870b0b66160440a882d00322f7402f40338006473c00382eb08e200040378671113e00cc02f40378006000402a806e806721044168076804b123c01280330d7a00548ca87ba804b1a14204848f239e00040428025002a00dc386807f04da0ee41bb8275046201f402f85bf042e01741b08cae804b1a1424791cf0f76009401b870d0a4a01fa012c48f239e1a1413180248067473c16683d915122e8c019405585d600642f691cf20662204003867100be18841ad80550ada012a03dc719009101de5ee801880e3000418b402980524d8a037c02914e1019e01480a0807700a401d400b8052002a030c0292535017e0148a7680bb00a4393405b80522db202cc02916d5014e01488e080a300a446d404d8052297a025c029148901260148a24808700a45084041805227fa01ec029138d00d60148976806709ac34385e8805f18fc00c402b88060062013c55d003100960208ce880470eb4a45401f871201a200ec5a9007d005e00782b70582096a001c579004a00cc01a8049005e1bdc011809920363c3c00e80591012473c9a2818d19fa186c001820311ca307c44b8027231e052c00c8017000200ac4b68081007a25644af801f12b900f64ba82e5253e25c2015c52d020a35aa012c049003a406c939934500b2080c472842300a6016a00ec0250bae007401e40258dbe009473f816c804b012c012804300a1009647285d90dfe16ac2d385d70b8201348e780250056170c0018f712036016436f80d102be03f402e86a50e1201c2021c0031e1e010c305805f0e321e5202fc719020d010e02680310002146c00c80430dc63c3c041871900ed0096018800319fa186c02f89310002146c012801880bf012c028c051003101762368018809b17642d385d70b82239480d8059288616ac0018f71009600640af846d009a24c4028c0f900a23bfc2218f0480a3112422a8efc809b33f400c804b0c36000430185e70a36009602186e3004a0202025ccfd00061b7c8dd907d042e17f402485d7007a170455e805c8007000c2bc80498bae00762e08c028007000c00e857919fa00f402f85fd041e23942ec85a7085100f61138018800700742bc901b19fa186c7878281239e1b7c037805111ca17642eb80590b56169c2e08cbd012e086c00085fb0bfa05b400c910f213a023403d86e302b2032c071803d06c61adc602804d0e12044c2f880490086019c0258003089211547608e451d1a36b486c8ea08007308c0308fcb1b5e3ddc7488e491fb2124c0e1800280c311045de8db71d961e4c0de87428097010c030804b01de3e0460e89aa80c3019c7478fd51f923b0c72381c3058212fc030404b8886012c2858e95012a3b22021c0931a0900f607180cb19fa186c787905710920f0426285f108ce301c0218049010200f4049c0931e8a110c7a64093889211547a0403d80ce0afc01e831f1ab211546ad408192f2260426a80ba809303cc09d8979044a266a021cd0500ce0afc024803d1bd6380470f80431c3901266ce8dbb1b0a36e4021c4b3010100f60218093204e1cec05f803c803b15e4024801d01fa03242eb89e30b82300c02dc0190bb2169c472822720822eb44048168803b012406786df0af23c3c80d8cfd060601640008ba3018a10043088bcd02da006400e9017044d0126024889120cd01262bc901b20ce1bfc15280d900b2012405485c30bad01262bc901b20ce01642d485a70dfe0a942d58cbd239e1b7c065809d0bae170402d809b20d202ac8c388090062045c08c8d7d0cc20122055d0670b5216ac2d38cbd0af2027402d81688137026c0b4405b8bae170480d8cbd0dbe2ec4088805a8137175c2e0901b0dbe2d0402dc01900b6026a054c0e10c2e4c62052c38b1481005e47280170bb1027e8e7800680430084961404d8042013204dc02106ad025e01081f6810b0084162407f8042080203ec021074101d6010880680e700845614071804201d2036c021068101ae0108ca880d3008480140638042505a02ec021170d016e010917480930084364403f804240d201bc6850e1500b6010934a801b135400c4007800e00dc016400780022984006800714d100b60168a1a801b00b40064039880e)) (q (ReplayFast.packedGroup 5 0x42004c009009e00040514017a692003a009c045000e0122005c087001616cc00980150e1e0e5c01b807300f5004e00b801a8017017c01e809f010e004c005801905d60f1c38c884500922064377858302ea00d200cc09f014e002c00a836304fa178c00c846b1a1a01ac018835b00b5006604f85810e32205402487f906b6001402680270a1d005e2f1808a801f00fc024400b9cfe0162003c007003a18f4323800700ba085c01e8087001e0b9403385a107aa01a2003c04f0c7a191c02f8005000e002c037805f0c7a017490680871056213c01e80410d39002e02e821707863a7c037805d241a20cc3c68217001e005c033808702aa19dc71a815f00ca06f466b887901da011a003c6470c7a0174085400580e61dac0198001040601cc3b58087007a0b940058007000a15bc2ad802f014e012c02684e70042023c0cd8019013e0054011876707fa4072011c7fb0fea1cac830869d25e6160a00cc04d09ce16a400c85d5208616cc3fa90610b06027a010c2030ed6029c002856f009a139c005804b0b5200040398087007a0b94003855b004217542d9801920861fec3fa87a120c2027c146858304be05cc0ba8023008500662d483fd0072018400c806f15e62e1480e91b9036642a421b8cf6804300142b7876b009a002c0258203014e00040398087007a0b94003855b005e048404f801500520ff401c806f15e62e141c48205237641f4148805500b61e7c010878900ae009407f80631ad500a600a803d05ca410c3fd882f0f421cac473828d0d3a01bc12f867127be385c014400b800e00142b7855b0002080c3b58087001a002c01e8091014e0134015810080171dac027400780e61dac01a400580e61dac01a800f024200140b581712182150408a81cf28861762002c76b00021934039876b00660d64002800700e6080c3b58001010e00bc01e907d11ca002c05a913d1b6236f428580a6800b080c3b58005000208146fe82eb009e00f405388e500960104015849d0fc2027c83084e925d611c496b81750085013e0398032800b01cc3b58001010e00bc00781210c9e00141ac804f00660172002c00502e1013e00080730ed6193c0038033042d001e039876b0002021c01781211d3e065c0ce8e6f1b1a43040b481cf022a486ca219419000e04c2020c087001a012a01bc04100664aac8ea803b009600f401a80a70056175c2ea855b006e1d9c3fd87ff0fca1dd4935819f0afa361c44b8ec4808300cc01f804911fa01040008087013e00f401a805300a2475403880a7002a0eb41d984e90e16010c0ba83091776502c0e087b30f6a1e843b98819237a12f4955804b0076) (q (ReplayFast.packedGroup 2 0x21c002800780da00ca002c07b0002001c002809f009600f4004836315da00d401d817503421dc43f2800d093a12641fe85c908d611c403782eb226e02e456291e080130024021804b0002021c00b80010e32012402683891d020eb4002809f09da01c42d9805f000e306c175802d0bc602cc01d87bb002a) (ReplayFast.packedGroup 1 0x180010d26001c007800500160024021400b8016004a000c001010d002600f80058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33404 : (runProg 6 (evenMask 217) (s33404,get4 s33404 0) p33404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h26 h64 h76 h80 h84 h90 h100 h104 h112 h115 h118 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u48 := (R u112 Z2454 112)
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
  have good : Claims4 f s33404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z856 65),(R (R Z5327 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1718,(R Z6274 u104 104),Z1718,Z1718⟩,⟨(R Z2608 u118 118),Z7124,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4064,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,Z5429,Z1076,Z1076⟩,⟨Z1903,Z6713,Z1903,Z1903⟩,⟨(R Z2850 u63 63),Z7354,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z387,(R Z4421 u100 100),Z387,Z387⟩,⟨Z1232,Z5639,Z1232,Z1232⟩,⟨(R u121 Z2125 121),Z6841,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7542,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z631,Z4963,Z631,Z631⟩,⟨(R Z1496 u125 125),(R Z5854 u115 115),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6940 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3501,(R Z7723 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3754,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z919 20),(R (R Z5348 u26 26) u90 90),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1759 u100 100),Z6354,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2669,(R Z7165 u104 104),Z2669,Z2669⟩⟩,⟨⟨Z288,Z4224,Z288,Z288⟩,⟨Z1116,Z5471,Z1116,Z1116⟩,⟨Z1957,Z6741,Z1957,Z1957⟩,⟨(R (R (R Z2925 u104 104) u118 118) u128 128),(R Z7411 u80 80),(R (R (R Z2925 u104 104) u118 118) u128 128),(R (R (R Z2925 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z440,(R Z4500 u100 100),Z440,Z440⟩,⟨Z1359,(R (R Z5667 u100 100) u115 115),Z1359,Z1359⟩,⟨Z2183,(R Z6864 u104 104),Z2183,Z2183⟩,⟨Z3321,Z7578,Z3321,Z3321⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5013,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1577 u63 63),Z6002,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2380 126),Z6993,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3531,(R Z7761 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3805,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z978 20),(R (R Z5369 u26 26) u90 90),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1819,Z6442,Z1819,Z1819⟩,⟨(R u20 Z2686 20),Z7255,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4280 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R Z5528 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1995 7),(R Z6781 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),(R Z7461 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z519,Z4644,Z519,Z519⟩,⟨Z1387,(R Z5695 u100 100),Z1387,Z1387⟩,⟨Z2223,Z6890,Z2223,Z2223⟩,⟨Z3376,Z7605,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5203 u26 26) u90 90) u115 115),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1600,Z6078,Z1600,Z1600⟩,⟨(R u127 (R u112 Z2433 112) 127),Z7046,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,⟨Z3613,Z7799,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨Z1032,(R (R Z5391 u26 26) u90 90),Z1032,Z1032⟩,⟨Z1835,Z6602,Z1835,Z1835⟩,⟨Z2758,(R Z7301 u80 80),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4308 u26 26) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1191,Z5602,Z1191,Z1191⟩,⟨(R Z2055 u48 48),Z6810,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z3047 121),Z7502,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4937 u26 26) u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5745 u115 115),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2250,Z6920,Z2250,Z2250⟩,⟨Z3428,Z7665,Z3428,Z3428⟩⟩,⟨⟨(R (R Z781 u12 12) u48 48),Z5275,(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨Z1659,Z6166,Z1659,Z1659⟩,⟨(R u57 Z2518 57),(R Z7073 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3671,Z7820,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3725,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z871,(R (R Z5331 u26 26) u90 90),Z871,Z871⟩,⟨Z1729,(R Z6302 u80 80),Z1729,Z1729⟩,⟨Z2619,Z7138,Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4086,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,Z5440,Z1088,Z1088⟩,⟨Z1921,Z6721,Z1921,Z1921⟩,⟨(R u127 Z2859 127),Z7360,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u1 Z396 1),Z4440,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1248 57),Z5648,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,Z6846,Z2136,Z2136⟩,⟨(R u127 Z3257 127),Z7549,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z644,(R Z4986 u115 115),Z644,Z644⟩,⟨(R u126 Z1530 126),Z5954,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2323,Z6947,Z2323,Z2323⟩,⟨Z3510,Z7740,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3775,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5353 u26 26) u90 90) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1763,Z6374,Z1763,Z1763⟩,⟨Z2674,Z7179,Z2674,Z2674⟩⟩,⟨⟨Z292,(R (R Z4255 u26 26) u90 90),Z292,Z292⟩,⟨(R Z1126 u118 118),(R Z5500 u115 115),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6746,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u57 Z2939 57),(R Z7416 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4540,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1369,(R Z5672 u100 100),Z1369,Z1369⟩,⟨Z2189,Z6868,Z2189,Z2189⟩,⟨Z3328,Z7588,Z3328,Z3328⟩⟩,⟨⟨Z686,Z5034,Z686,Z686⟩,⟨Z1581,Z6022,Z1581,Z1581⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6999,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3572,Z7768,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z982 20),(R (R Z5374 u26 26) u90 90),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1823,Z6526,Z1823,Z1823⟩,⟨(R (R (R Z2715 u84 84) u100 100) u115 115),Z7268,(R (R (R Z2715 u84 84) u100 100) u115 115),(R (R (R Z2715 u84 84) u100 100) u115 115)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4292 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),Z5584,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),(R Z6786 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7469 u80 80) u104 104),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4696 u115 115),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1391,(R (R Z5700 u100 100) u115 115),Z1391,Z1391⟩,⟨Z2232,Z6894,Z2232,Z2232⟩,⟨Z3384,Z7610,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),Z5236,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,Z6098,Z1614,Z1614⟩,⟨Z2440,Z7056,Z2440,Z2440⟩,⟨Z3641,(R Z7803 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1051,(R (R Z5395 u26 26) u90 90),Z1051,Z1051⟩,⟨Z1839,(R Z6634 u104 104),Z1839,Z1839⟩,⟨(R (R Z2767 u118 118) u125 125),Z7308,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z4347,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u20 Z1200 20),Z5608,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u57 Z2089 57),Z6818,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3060 121),(R Z7517 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z4941 u26 26) u90 90),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1464,Z5758,Z1464,Z1464⟩,⟨(R u112 Z2269 112),Z6924,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3445,Z7672,Z3445,Z3445⟩⟩,⟨⟨Z811,(R (R Z5313 u26 26) u90 90),Z811,Z811⟩,⟨(R u65 Z1689 65),Z6194,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2550 121),(R (R Z7077 u80 80) u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3689,(R Z7824 u104 104),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3733,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,(R (R Z5338 u26 26) u90 90),Z897,Z897⟩,⟨Z1738,(R Z6322 u80 80),Z1738,Z1738⟩,⟨Z2630,Z7152,Z2630,Z2630⟩⟩,⟨⟨Z267,Z4114,Z267,Z267⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5446 u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1925,Z6731,Z1925,Z1925⟩,⟨(R Z2874 u115 115),Z7373,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4469 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R Z5657 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2160 u58 58),(R Z6851 u104 104),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7568,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z650,(R Z4994 u100 100),Z650,Z650⟩,⟨(R u126 Z1542 126),(R Z5970 u80 80),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2334,Z6961,Z2334,Z2334⟩,⟨Z3519,Z7746,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3782,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z969 u115 115),(R (R (R (R Z5358 u26 26) u90 90) u100 100) u115 115),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1787,Z6390,Z1787,Z1787⟩,⟨Z2678,Z7203,Z2678,Z2678⟩⟩,⟨⟨Z296,(R (R Z4263 u26 26) u90 90),Z296,Z296⟩,⟨(R u7 Z1132 7),Z5518,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1977,Z6756,Z1977,Z1977⟩,⟨(R u57 Z2947 57),(R (R Z7439 u80 80) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4570 u115 115),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1374,(R Z5677 u100 100),Z1374,Z1374⟩,⟨Z2204,(R Z6876 u104 104),Z2204,Z2204⟩,⟨Z3351,(R Z7592 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z5194 u26 26) u90 90),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u127 Z1588 127),Z6038,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 Z2394 126),Z7014,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3593,Z7774,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z986 20),(R (R Z5379 u26 26) u90 90),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1827,Z6546,Z1827,Z1827⟩,⟨Z2719,Z7276,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4298 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R Z5590 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),Z6795,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,(R (R Z7474 u80 80) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z545,Z4712,Z545,Z545⟩,⟨(R u20 Z1399 20),Z5709,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2236,Z6898,Z2236,Z2236⟩,⟨Z3390,Z7615,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z745 71),(R Z5248 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1634,Z6118,Z1634,Z1634⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),Z7061,(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,⟨Z3647,(R Z7809 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1060,(R (R Z5406 u26 26) u90 90),Z1060,Z1060⟩,⟨Z1879,Z6666,Z1879,Z1879⟩,⟨Z2825,Z7320,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z341 7),Z4364,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1217,Z5617,Z1217,Z1217⟩,⟨(R u57 Z2099 57),Z6829,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3117,(R Z7526 u104 104),Z3117,Z3117⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R (R Z4947 u26 26) u90 90) u115 115),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1475,Z5784,Z1475,Z1475⟩,⟨(R u76 Z2278 76),Z6928,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3455,Z7701,Z3455,Z3455⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5317 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),(R Z6214 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7093,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3694,(R Z7834 u104 104),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R (R Z5343 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1755,(R Z6338 u80 80),Z1755,Z1755⟩,⟨Z2637,Z7157,Z2637,Z2637⟩⟩,⟨⟨Z271,Z4196,Z271,Z271⟩,⟨Z1107,(R Z5451 u100 100),Z1107,Z1107⟩,⟨(R (R Z1948 u46 46) u54 54),Z6737,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2888,(R Z7390 u104 104),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z428 65),(R Z4476 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1347,(R Z5661 u100 100),Z1347,Z1347⟩,⟨Z2166,Z6859,Z2166,Z2166⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7572,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z654,(R Z5000 u100 100),Z654,Z654⟩,⟨Z1554,Z5986,Z1554,Z1554⟩,⟨(R Z2345 u125 125),Z6980,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3525,Z7752,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z35,Z3787,Z35,Z35⟩,⟨(R u20 Z974 20),(R (R Z5364 u26 26) u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z1814 u100 100) u115 115),Z6406,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u20 Z2682 20),Z7217,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4272 u26 26) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),(R Z5523 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1987 7),Z6767,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),(R Z7449 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z493,Z4627,Z493,Z493⟩,⟨Z1381,(R Z5684 u100 100),Z1381,Z1381⟩,⟨Z2212,(R Z6886 u80 80),Z2212,Z2212⟩,⟨Z3359,Z7596,Z3359,Z3359⟩⟩,⟨⟨Z705,(R (R Z5198 u26 26) u90 90),Z705,Z705⟩,⟨(R u127 Z1594 127),Z6054,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2426 u48 48) u63 63),Z7023,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3606,Z7780,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3837,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z990 20),(R (R (R Z5385 u26 26) u90 90) u115 115),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1831,Z6562,Z1831,Z1831⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7297 u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4304 u26 26) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1177,(R Z5595 u100 100),Z1177,Z1177⟩,⟨Z2049,Z6806,Z2049,Z2049⟩,⟨(R u57 Z3032 57),Z7491,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z580 76),Z4924,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u76 Z1426 76),Z5723,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2240,Z6909,Z2240,Z2240⟩,⟨Z3422,Z7633,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z751 71),(R Z5255 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6138,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R Z7068 u80 80),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128)⟩,⟨Z3661,Z7814,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3931,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1072,(R (R Z5412 u26 26) u90 90),Z1072,Z1072⟩,⟨Z1897,(R Z6686 u104 104),Z1897,Z1897⟩,⟨Z2832,Z7330,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z361 71),(R Z4404 u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1228,Z5626,Z1228,Z1228⟩,⟨(R u121 Z2117 121),(R Z6834 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3123 u128 128),Z7532,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z620,Z4955,Z620,Z620⟩,⟨Z1485,(R Z5809 u115 115),Z1485,Z1485⟩,⟨(R u112 (R u76 Z2287 76) 112),(R Z6936 u80 80),(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨Z3470,Z7712,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5322 u26 26) u90 90) u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),Z6238,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2589,(R Z7102 u104 104),Z2589,Z2589⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3718,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,(R (R (R Z5328 u26 26) u90 90) u100 100),Z859,Z859⟩,⟨Z1723,Z6286,Z1723,Z1723⟩,⟨(R Z2611 u118 118),Z7130,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4068,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R Z5431 u100 100),Z1077,Z1077⟩,⟨Z1905,Z6715,Z1905,Z1905⟩,⟨(R Z2851 u63 63),Z7355,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4423 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1233 u84 84),(R Z5644 u115 115),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 Z2126 121),Z6842,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 Z3254 127),Z7546,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z635,Z4964,Z635,Z635⟩,⟨(R Z1497 u125 125),(R Z5855 u115 115),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6941 u80 80) u104 104),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3503,(R Z7725 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z922 20),(R (R Z5349 u26 26) u90 90),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1760 u100 100),Z6362,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u20 Z2670 20),(R Z7166 u104 104),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z289,(R Z4236 u115 115),Z289,Z289⟩,⟨Z1119,Z5479,Z1119,Z1119⟩,⟨Z1959,Z6742,Z1959,Z1959⟩,⟨(R (R Z2926 u118 118) u128 128),(R Z7413 u80 80),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨Z447,(R Z4504 u100 100),Z447,Z447⟩,⟨Z1363,(R Z5668 u100 100),Z1363,Z1363⟩,⟨Z2185,Z6865,Z2185,Z2185⟩,⟨Z3324,Z7579,Z3324,Z3324⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5019,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1578 u63 63),Z6006,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2382 126),Z6994,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3534,(R Z7762 u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3806,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z979 20),(R (R Z5370 u26 26) u90 90),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1820,Z6446,Z1820,Z1820⟩,⟨Z2703,Z7256,Z2703,Z2703⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4283 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R Z5529 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1996 7),(R Z6783 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),(R (R Z7463 u80 80) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4676 u115 115),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1388,(R Z5696 u100 100),Z1388,Z1388⟩,⟨Z2224,Z6891,Z2224,Z2224⟩,⟨Z3378,Z7606,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5204 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,(R Z6082 u104 104),Z1606,Z1606⟩,⟨(R u127 (R u112 Z2435 112) 127),(R Z7048 u104 104),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3620,Z7800,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3858,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,(R (R (R Z5392 u26 26) u90 90) u115 115),Z1044,Z1044⟩,⟨Z1836,(R Z6610 u104 104),Z1836,Z1836⟩,⟨Z2761,(R (R Z7302 u80 80) u104 104),Z2761,Z2761⟩⟩,⟨⟨Z334,Z4316,Z334,Z334⟩,⟨(R u20 Z1193 20),Z5604,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2056 u48 48),Z6811,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z3048 121),Z7503,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4938 u26 26) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1447,Z5748,Z1447,Z1447⟩,⟨Z2256,Z6921,Z2256,Z2256⟩,⟨Z3430,Z7667,Z3430,Z3430⟩⟩,⟨⟨(R Z782 u48 48),Z5290,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u1 Z1663 1),(R Z6174 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2538 121),(R Z7074 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3672,Z7821,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3726,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z876 20),(R (R Z5332 u26 26) u90 90),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1731,(R Z6310 u80 80),Z1731,Z1731⟩,⟨Z2620,Z7145,Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4092,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1097 u30 30),(R Z5443 u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1922,Z6724,Z1922,Z1922⟩,⟨(R u127 Z2860 127),Z7361,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4448,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),Z5650,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2151,Z6847,Z2151,Z2151⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7551,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z646,Z4988,Z646,Z646⟩,⟨(R u126 Z1535 126),Z5958,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2325,Z6948,Z2325,Z2325⟩,⟨Z3512,Z7741,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3776,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z966 u84 84) u115 115),(R (R (R Z5354 u26 26) u90 90) u100 100),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R Z1764 u100 100),Z6378,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u20 Z2675 20),(R Z7193 u80 80),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z293,(R (R Z4259 u26 26) u90 90),Z293,Z293⟩,⟨(R Z1127 u118 118),(R Z5501 u115 115),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6747,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u57 Z2940 57),(R (R Z7418 u80 80) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4544,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1370,(R Z5674 u100 100),Z1370,Z1370⟩,⟨Z2194,(R Z6869 u104 104),Z2194,Z2194⟩,⟨Z3335,Z7589,Z3335,Z3335⟩⟩,⟨⟨Z695,(R Z5048 u115 115),Z695,Z695⟩,⟨Z1582,Z6026,Z1582,Z1582⟩,⟨(R u126 (R u112 Z2390 112) 126),Z7007,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3575,Z7769,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z983 20),(R (R Z5376 u26 26) u90 90),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1824,Z6534,Z1824,Z1824⟩,⟨(R (R (R Z2716 u84 84) u100 100) u115 115),Z7270,(R (R (R Z2716 u84 84) u100 100) u115 115),(R (R (R Z2716 u84 84) u100 100) u115 115)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4294 u26 26) u90 90) u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R Z5587 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),(R (R Z6788 u80 80) u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7470 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4700 u115 115),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1392,(R Z5702 u100 100),Z1392,Z1392⟩,⟨Z2233,Z6895,Z2233,Z2233⟩,⟨Z3385,Z7612,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),Z5244,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u64 Z1616 64),Z6106,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u127 Z2444 127),Z7058,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3642,Z7804,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3862,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1053,(R (R (R Z5403 u26 26) u90 90) u115 115),Z1053,Z1053⟩,⟨Z1871,Z6646,Z1871,Z1871⟩,⟨(R (R Z2769 u118 118) u125 125),Z7309,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z4348,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1206,Z5609,Z1206,Z1206⟩,⟨(R u57 Z2093 57),Z6819,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3071,Z7518,Z3071,Z3071⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z4942 u26 26) u90 90),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5759,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u76 Z2272 76),Z6925,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3446,Z7690,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5314 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z6198,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2551 121),(R Z7078 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3690,(R Z7825 u104 104),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3735,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z909,(R (R (R Z5340 u26 26) u90 90) u100 100),Z909,Z909⟩,⟨Z1743,(R Z6326 u80 80),Z1743,Z1743⟩,⟨Z2632,(R Z7153 u104 104),Z2632,Z2632⟩⟩,⟨⟨Z268,Z4116,Z268,Z268⟩,⟨Z1103,(R Z5448 u100 100),Z1103,Z1103⟩,⟨Z1928,Z6732,Z1928,Z1928⟩,⟨Z2878,Z7375,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z422 65),(R Z4472 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R (R Z5658 u100 100) u115 115),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6853,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7569,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z651,(R Z4996 u100 100),Z651,Z651⟩,⟨(R u126 Z1546 126),Z5974,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2336,Z6972,Z2336,Z2336⟩,⟨Z3521,Z7748,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3783,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z971 20),(R (R (R Z5359 u26 26) u90 90) u100 100),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1788,Z6394,Z1788,Z1788⟩,⟨(R u20 Z2679 20),Z7205,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨Z297,(R (R Z4264 u26 26) u90 90),Z297,Z297⟩,⟨(R u7 Z1135 7),Z5519,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1981 7),Z6757,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7440 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z479 76),Z4580,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1375,(R Z5681 u100 100),Z1375,Z1375⟩,⟨Z2207,Z6879,Z2207,Z2207⟩,⟨Z3352,Z7593,Z3352,Z3352⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z5195 u26 26) u90 90),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u127 Z1589 127),(R Z6042 u80 80),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2401,Z7016,Z2401,Z2401⟩,⟨Z3594,Z7776,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z987 20),(R (R Z5380 u26 26) u90 90),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1828,(R Z6550 u104 104),Z1828,Z1828⟩,⟨Z2735,(R Z7293 u80 80),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4300 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R Z5592 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2024 u104 104),Z6796,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3020 57),(R (R Z7479 u80 80) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z574 76),Z4716,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1401,Z5714,Z1401,Z1401⟩,⟨Z2237,Z6899,Z2237,Z2237⟩,⟨Z3412,Z7616,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z746 71),(R Z5250 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1637,Z6122,Z1637,Z1637⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z7062,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3649,(R Z7810 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,⟨Z1064,(R (R (R Z5408 u26 26) u90 90) u115 115),Z1064,Z1064⟩,⟨Z1893,(R Z6674 u104 104),Z1893,Z1893⟩,⟨Z2826,Z7322,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z342 7),Z4372,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1222,Z5619,Z1222,Z1222⟩,⟨(R u57 Z2102 57),Z6830,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3118 u128 128),Z7527,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z599,(R (R Z4948 u26 26) u90 90),Z599,Z599⟩,⟨Z1476,Z5793,Z1476,Z1476⟩,⟨(R u112 Z2280 112),(R Z6932 u80 80),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3456,Z7705,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5318 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),Z6226,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7097,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3696,(R Z7844 u104 104),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3741,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5344 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1756,(R Z6342 u80 80),Z1756,Z1756⟩,⟨Z2666,(R Z7158 u104 104),Z2666,Z2666⟩⟩,⟨⟨Z284,Z4200,Z284,Z284⟩,⟨Z1108,(R Z5452 u100 100),Z1108,Z1108⟩,⟨(R (R Z1949 u46 46) u54 54),Z6738,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2897,(R Z7399 u80 80),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z430 65),(R Z4477 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1349,(R Z5663 u100 100),Z1349,Z1349⟩,⟨Z2173,Z6860,Z2173,Z2173⟩,⟨Z3317,(R Z7573 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z657,(R Z5007 u115 115),Z657,Z657⟩,⟨Z1558,Z5990,Z1558,Z1558⟩,⟨(R Z2346 u125 125),(R Z6987 u104 104),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3527,Z7753,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3789,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z975 20),(R (R Z5365 u26 26) u90 90),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R (R Z1815 u100 100) u115 115),Z6410,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨Z2683,Z7220,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4275 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R Z5524 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),Z6769,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),(R Z7451 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4628,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1384,(R Z5685 u100 100),Z1384,Z1384⟩,⟨Z2217,Z6887,Z2217,Z2217⟩,⟨Z3372,Z7598,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5199 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1595 127),Z6062,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u112 Z2428 112),(R Z7027 u104 104),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3609,(R Z7787 u104 104),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3839,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z992 20),(R (R Z5386 u26 26) u90 90),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1832,Z6566,Z1832,Z1832⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7298 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4305 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,(R Z5596 u100 100),Z1182,Z1182⟩,⟨(R Z2052 u48 48),Z6807,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3033 57),Z7494,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4925 u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1427,(R Z5727 u115 115),Z1427,Z1427⟩,⟨Z2242,(R Z6912 u104 104),Z2242,Z2242⟩,⟨Z3424,Z7645,Z3424,Z3424⟩⟩,⟨⟨Z761,(R Z5256 u100 100),Z761,Z761⟩,⟨(R (R Z1656 u80 80) u128 128),Z6146,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2507,(R Z7069 u80 80),Z2507,Z2507⟩,⟨Z3663,Z7815,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3939,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1073,(R (R Z5413 u26 26) u90 90),Z1073,Z1073⟩,⟨Z1898,Z6694,Z1898,Z1898⟩,⟨Z2838,Z7333,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z363 71),Z4408,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1229 u84 84),Z5629,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2119 121),Z6837,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3205 126),Z7537,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z621,Z4956,Z621,Z621⟩,⟨Z1487,Z5812,Z1487,Z1487⟩,⟨Z2295,(R Z6937 u80 80),Z2295,Z2295⟩,⟨Z3471,(R Z7713 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5323 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,Z6242,Z1706,Z1706⟩,⟨Z2590,Z7103,Z2590,Z2590⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R (R Z5329 u26 26) u90 90),Z864,Z864⟩,⟨Z1724,(R Z6294 u80 80),Z1724,Z1724⟩,⟨(R Z2612 u118 118),(R Z7132 u104 104),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4080,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,Z5434,Z1079,Z1079⟩,⟨Z1919,(R Z6716 u80 80),Z1919,Z1919⟩,⟨(R u127 Z2853 127),Z7356,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4424 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1234 u84 84),(R Z5645 u115 115),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u121 Z2128 121),(R Z6843 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 Z3255 127),(R Z7547 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z637,(R Z4979 u100 100),Z637,Z637⟩,⟨(R Z1498 u125 125),Z5860,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6942 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3505,Z7737,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3757,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z926 20),(R (R Z5350 u26 26) u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1761 u100 100),Z6366,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2672,(R Z7173 u80 80),Z2672,Z2672⟩⟩,⟨⟨Z290,Z4248,Z290,Z290⟩,⟨(R Z1124 u118 118),Z5486,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1968,(R Z6743 u104 104),Z1968,Z1968⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z7414 u80 80),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z458,(R Z4508 u100 100),Z458,Z458⟩,⟨Z1365,(R Z5669 u100 100),Z1365,Z1365⟩,⟨Z2187,Z6866,Z2187,Z2187⟩,⟨Z3326,Z7581,Z3326,Z3326⟩⟩,⟨⟨Z683,Z5021,Z683,Z683⟩,⟨(R Z1579 u63 63),(R Z6010 u104 104),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2384 126),Z6995,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3545,Z7764,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3808,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z980 20),(R (R Z5371 u26 26) u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1821,Z6454,Z1821,Z1821⟩,⟨(R (R Z2713 u100 100) u115 115),Z7265,(R (R Z2713 u100 100) u115 115),(R (R Z2713 u100 100) u115 115)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4284 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R Z5530 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1997 7),(R Z6784 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),(R Z7465 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4679,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1389,(R (R Z5698 u100 100) u115 115),Z1389,Z1389⟩,⟨Z2226,Z6892,Z2226,Z2226⟩,⟨Z3380,(R Z7607 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5205 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1611,Z6090,Z1611,Z1611⟩,⟨(R u127 (R u112 Z2437 112) 127),Z7054,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,⟨Z3632,Z7801,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3859,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,(R (R Z5393 u26 26) u90 90),Z1046,Z1046⟩,⟨Z1837,Z6614,Z1837,Z1837⟩,⟨Z2764,(R Z7303 u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z335 7),Z4328,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u20 Z1195 20),Z5605,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2083,(R Z6813 u104 104),Z2083,Z2083⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7512,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4939 u26 26) u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1459,Z5755,Z1459,Z1459⟩,⟨(R (R Z2264 u12 12) u48 48),Z6922,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3441,(R Z7668 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z5300,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u1 Z1666 1),Z6182,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),(R Z7075 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3675,Z7822,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3727,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z877 20),(R (R Z5334 u26 26) u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1734,(R Z6314 u80 80),Z1734,Z1734⟩,⟨Z2623,Z7146,Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4108,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5444 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1923,Z6725,Z1923,Z1923⟩,⟨(R u127 Z2865 127),Z7370,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4456,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R Z5653 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6848,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7557 u104 104),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z647,(R Z4991 u100 100),Z647,Z647⟩,⟨(R u126 Z1536 126),Z5962,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2330,Z6957,Z2330,Z2330⟩,⟨Z3515,Z7742,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3778,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z967 u84 84) u115 115),(R (R (R Z5355 u26 26) u90 90) u100 100),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z1765,(R Z6382 u104 104),Z1765,Z1765⟩,⟨(R u20 Z2676 20),(R Z7195 u80 80),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z294,(R (R Z4260 u26 26) u90 90),Z294,Z294⟩,⟨(R Z1128 u118 118),(R Z5509 u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1975 u118 118),Z6752,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2941 57),(R Z7427 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z467 76),Z4545,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1372,(R (R Z5675 u100 100) u115 115),Z1372,Z1372⟩,⟨Z2196,(R Z6874 u104 104),Z2196,Z2196⟩,⟨Z3337,Z7590,Z3337,Z3337⟩⟩,⟨⟨(R Z699 u80 80),Z5052,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u127 Z1583 127),Z6030,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u126 Z2391 126),Z7009,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3589,(R Z7771 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z984 20),(R (R (R Z5377 u26 26) u90 90) u115 115),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1825,Z6538,Z1825,Z1825⟩,⟨(R (R (R Z2717 u84 84) u100 100) u115 115),(R Z7273 u104 104),(R (R (R Z2717 u84 84) u100 100) u115 115),(R (R (R Z2717 u84 84) u100 100) u115 115)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4295 u26 26) u90 90) u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R Z5588 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),Z6793,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7472 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4702 u115 115),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1393,(R Z5703 u100 100),Z1393,Z1393⟩,⟨Z2234,(R Z6896 u104 104),Z2234,Z2234⟩,⟨Z3386,(R Z7613 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z725 7),Z5245,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1623,(R Z6110 u80 80),Z1623,Z1623⟩,⟨(R u127 Z2446 127),Z7059,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3644,Z7806,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3863,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1056,(R (R Z5404 u26 26) u90 90),Z1056,Z1056⟩,⟨Z1873,Z6650,Z1873,Z1873⟩,⟨(R (R Z2770 u118 118) u125 125),Z7311,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z4356,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1210,Z5611,Z1210,Z1210⟩,⟨(R u57 Z2095 57),Z6820,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3095 u58 58),Z7520,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4943 u26 26) u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5766,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u112 Z2274 112),Z6926,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3449,Z7693,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5315 u26 26) u90 90) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),Z6202,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z7088,Z2560,Z2560⟩,⟨Z3691,(R Z7826 u104 104),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3737,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5341 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1744,(R (R Z6330 u80 80) u104 104),Z1744,Z1744⟩,⟨Z2634,Z7154,Z2634,Z2634⟩⟩,⟨⟨Z269,(R (R Z4191 u26 26) u90 90),Z269,Z269⟩,⟨Z1104,(R (R Z5449 u100 100) u115 115),Z1104,Z1104⟩,⟨Z1931,(R Z6733 u80 80),Z1931,Z1931⟩,⟨Z2884,(R Z7378 u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z424 65),(R Z4473 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,(R Z5659 u100 100),Z1341,Z1341⟩,⟨(R (R Z2162 u46 46) u58 58),Z6856,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7570,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z652,(R (R Z4997 u100 100) u115 115),Z652,Z652⟩,⟨(R Z1547 u90 90),Z5978,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2342 u125 125),Z6975,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3522,(R Z7749 u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3784,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z972 20),(R (R (R Z5360 u26 26) u90 90) u100 100),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1790,Z6398,Z1790,Z1790⟩,⟨Z2680,Z7213,Z2680,Z2680⟩⟩,⟨⟨Z298,(R (R (R Z4266 u26 26) u90 90) u100 100),Z298,Z298⟩,⟨(R u7 Z1137 7),(R Z5521 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1984 7),(R Z6759 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2949 121),(R Z7444 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4602 u115 115),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1376,(R (R Z5682 u100 100) u115 115),Z1376,Z1376⟩,⟨Z2209,Z6884,Z2209,Z2209⟩,⟨Z3353,Z7594,Z3353,Z3353⟩⟩,⟨⟨Z703,(R (R (R Z5196 u26 26) u90 90) u100 100),Z703,Z703⟩,⟨Z1590,Z6046,Z1590,Z1590⟩,⟨(R Z2423 u48 48),(R Z7017 u104 104),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3595,(R Z7777 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z988 20),(R (R Z5382 u26 26) u90 90),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1829,Z6554,Z1829,Z1829⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7294 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4301 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),(R (R Z5593 u100 100) u115 115),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2042,Z6799,Z2042,Z2042⟩,⟨(R u57 Z3021 57),Z7489,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z575 76),Z4724,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u20 Z1403 20),Z5715,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2238,Z6900,Z2238,Z2238⟩,⟨Z3413,Z7617,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z748 71),(R Z5252 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1643,Z6130,Z1643,Z1643⟩,⟨(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R Z7063 u104 104),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128)⟩,⟨Z3651,(R Z7811 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3881,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1067,(R (R (R Z5409 u26 26) u90 90) u115 115),Z1067,Z1067⟩,⟨Z1894,(R Z6678 u104 104),Z1894,Z1894⟩,⟨Z2829,Z7324,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z343 7),(R Z4376 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1223,(R Z5620 u115 115),Z1223,Z1223⟩,⟨(R u121 Z2112 121),Z6831,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3119 u128 128),Z7529,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z609,(R (R Z4949 u26 26) u90 90),Z609,Z609⟩,⟨Z1481,Z5794,Z1481,Z1481⟩,⟨(R u112 (R u76 Z2281 76) 112),(R Z6933 u80 80),(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,⟨Z3458,(R Z7707 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5319 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),Z6230,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7099,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3707,(R Z7845 u104 104),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3750,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z915 u90 90),(R (R Z5346 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1757,(R Z6346 u80 80),Z1757,Z1757⟩,⟨Z2667,Z7159,Z2667,Z2667⟩⟩,⟨⟨Z285,Z4204,Z285,Z285⟩,⟨Z1113,Z5462,Z1113,Z1113⟩,⟨(R (R Z1950 u46 46) u54 54),Z6739,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2901 u54 54),(R Z7404 u80 80),(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4484 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1352,(R Z5664 u100 100),Z1352,Z1352⟩,⟨Z2177,Z6861,Z2177,Z2177⟩,⟨Z3318,Z7576,Z3318,Z3318⟩⟩,⟨⟨Z663,Z5010,Z663,Z663⟩,⟨Z1564,Z5994,Z1564,Z1564⟩,⟨(R Z2347 u125 125),Z6988,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3528,(R Z7754 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3801,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z976 20),(R (R Z5367 u26 26) u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z1816 u100 100) u115 115),Z6422,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u20 Z2684 20),Z7241,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4278 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R Z5526 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1992 7),Z6772,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),(R Z7454 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4636,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1385,(R (R Z5693 u100 100) u115 115),Z1385,Z1385⟩,⟨Z2220,Z6888,Z2220,Z2220⟩,⟨Z3373,(R Z7600 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5200 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1597 127),Z6070,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u112 Z2429 112),Z7032,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3610,Z7797,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3840,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z996 20),(R (R Z5387 u26 26) u90 90),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1833,Z6574,Z1833,Z1833⟩,⟨(R Z2745 u61 61),(R Z7299 u80 80),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4306 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1186,Z5598,Z1186,Z1186⟩,⟨Z2053,Z6808,Z2053,Z2053⟩,⟨(R u57 Z3034 57),Z7499,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4932 u115 115),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u76 Z1430 76),Z5730,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2244,Z6918,Z2244,Z2244⟩,⟨Z3425,Z7646,Z3425,Z3425⟩⟩,⟨⟨(R Z779 u12 12),(R Z5263 u115 115),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6150 u104 104),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u57 Z2509 57),(R Z7070 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3665,Z7817,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z194,Z4056,Z194,Z194⟩,⟨Z1074,(R (R Z5415 u26 26) u90 90),Z1074,Z1074⟩,⟨Z1899,Z6702,Z1899,Z1899⟩,⟨Z2848,Z7346,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z366 71),Z4412,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1230 u84 84),Z5630,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 Z2121 121),Z6839,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3206 126),Z7539,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z625,Z4957,Z625,Z625⟩,⟨Z1490,(R Z5830 u115 115),Z1490,Z1490⟩,⟨Z2310,(R Z6938 u80 80),Z2310,Z2310⟩,⟨Z3472,Z7716,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5324 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1712,Z6254,Z1712,Z1712⟩,⟨Z2602,Z7121,Z2602,Z2602⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3722,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z868 20),(R (R Z5330 u26 26) u90 90),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1726,(R Z6298 u80 80),Z1726,Z1726⟩,⟨Z2618,Z7135,Z2618,Z2618⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4082,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R Z5438 u115 115),Z1082,Z1082⟩,⟨Z1920,Z6719,Z1920,Z1920⟩,⟨Z2855,(R Z7357 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z395 1),Z4428,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1235,Z5647,Z1235,Z1235⟩,⟨Z2131,Z6845,Z2131,Z2131⟩,⟨(R u127 Z3256 127),Z7548,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z641,Z4980,Z641,Z641⟩,⟨(R Z1499 u125 125),(R Z5866 u115 115),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6943 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3509,Z7739,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,(R (R (R Z5352 u26 26) u90 90) u100 100),Z943,Z943⟩,⟨(R Z1762 u100 100),Z6370,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u20 Z2673 20),Z7174,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z291,(R (R Z4254 u26 26) u90 90),Z291,Z291⟩,⟨(R Z1125 u118 118),(R Z5494 u115 115),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6745,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R (R (R Z2930 u104 104) u118 118) u128 128),(R Z7415 u80 80),(R (R (R Z2930 u104 104) u118 118) u128 128),(R (R (R Z2930 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4524,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1368,(R Z5670 u100 100),Z1368,Z1368⟩,⟨Z2188,Z6867,Z2188,Z2188⟩,⟨Z3327,Z7586,Z3327,Z3327⟩⟩,⟨⟨Z684,Z5027,Z684,Z684⟩,⟨Z1580,Z6018,Z1580,Z1580⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z6996 u104 104),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3550,Z7766,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3818,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z981 20),(R (R Z5373 u26 26) u90 90),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1822,Z6494,Z1822,Z1822⟩,⟨(R (R Z2714 u84 84) u115 115),(R Z7267 u104 104),(R (R Z2714 u84 84) u115 115),(R (R Z2714 u84 84) u115 115)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4291 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),Z5549,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),(R Z6785 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),(R Z7468 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z523 76),Z4684,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1390,(R (R Z5699 u100 100) u115 115),Z1390,Z1390⟩,⟨Z2228,Z6893,Z2228,Z2228⟩,⟨Z3382,Z7608,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5206 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1612,Z6094,Z1612,Z1612⟩,⟨(R u127 Z2439 127),Z7055,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3635,Z7802,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3860,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R (R Z5394 u26 26) u90 90),Z1049,Z1049⟩,⟨Z1838,Z6622,Z1838,Z1838⟩,⟨(R (R Z2766 u118 118) u125 125),Z7307,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4340,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1197,Z5606,Z1197,Z1197⟩,⟨(R u57 Z2086 57),Z6816,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7515,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R (R Z4940 u26 26) u90 90) u100 100),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1461,Z5757,Z1461,Z1461⟩,⟨(R (R Z2268 u12 12) u48 48),Z6923,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨Z3443,Z7671,Z3443,Z3443⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),Z5310,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R u1 Z1672 1),Z6186,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),(R Z7076 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3677,(R Z7823 u104 104),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z883,(R (R Z5337 u26 26) u90 90),Z883,Z883⟩,⟨Z1735,(R Z6318 u80 80),Z1735,Z1735⟩,⟨Z2625,(R Z7147 u104 104),Z2625,Z2625⟩⟩,⟨⟨Z247,Z4112,Z247,Z247⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5445 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1924,(R Z6726 u104 104),Z1924,Z1924⟩,⟨(R u127 Z2866 127),(R Z7372 u104 104),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4460,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R Z5655 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6849,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7567,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z649,(R Z4992 u100 100),Z649,Z649⟩,⟨(R u126 Z1541 126),Z5966,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2332,Z6959,Z2332,Z2332⟩,⟨Z3517,(R Z7743 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3780,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z968 u84 84) u115 115),(R (R (R Z5357 u26 26) u90 90) u100 100),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨Z1773,Z6386,Z1773,Z1773⟩,⟨Z2677,(R Z7200 u80 80),Z2677,Z2677⟩⟩,⟨⟨Z295,(R (R Z4262 u26 26) u90 90),Z295,Z295⟩,⟨Z1129,Z5510,Z1129,Z1129⟩,⟨(R (R Z1976 u104 104) u118 118),Z6754,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u57 Z2945 57),(R Z7437 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4548,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1373,(R Z5676 u100 100),Z1373,Z1373⟩,⟨Z2198,(R Z6875 u104 104),Z2198,Z2198⟩,⟨Z3341,Z7591,Z3341,Z3341⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z5193 u26 26) u90 90),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u127 Z1586 127),Z6034,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u126 Z2393 126),Z7012,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3591,Z7772,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3827,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z985 20),(R (R Z5378 u26 26) u90 90),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1826,Z6542,Z1826,Z1826⟩,⟨(R (R Z2718 u84 84) u100 100),Z7274,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4296 u26 26) u90 90) u115 115),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),(R Z5589 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),Z6794,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7473 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z535,(R Z4704 u115 115),Z535,Z535⟩,⟨Z1394,(R Z5705 u100 100),Z1394,Z1394⟩,⟨Z2235,Z6897,Z2235,Z2235⟩,⟨Z3388,Z7614,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z742 71),(R Z5247 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1633,Z6114,Z1633,Z1633⟩,⟨(R u112 Z2481 112),Z7060,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3645,(R Z7808 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1058,(R (R Z5405 u26 26) u90 90),Z1058,Z1058⟩,⟨Z1876,(R Z6654 u104 104),Z1876,Z1876⟩,⟨(R Z2771 u125 125),Z7318,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z4360,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1212,Z5614,Z1212,Z1212⟩,⟨(R u57 Z2097 57),Z6822,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3106,Z7524,Z3106,Z3106⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z4946 u26 26) u90 90),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5777,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u112 (R u76 Z2275 76) 112),(R Z6927 u104 104),(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,⟨Z3454,Z7695,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5316 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),Z6206,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2576,(R Z7090 u104 104),Z2576,Z2576⟩,⟨Z3692,Z7828,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3738,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5342 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1746,(R Z6334 u80 80),Z1746,Z1746⟩,⟨Z2635,Z7156,Z2635,Z2635⟩⟩,⟨⟨Z270,(R (R Z4192 u26 26) u90 90),Z270,Z270⟩,⟨Z1105,(R Z5450 u100 100),Z1105,Z1105⟩,⟨Z1937,Z6735,Z1937,Z1937⟩,⟨(R u64 Z2886 64),Z7386,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4475 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1346,(R Z5660 u100 100),Z1346,Z1346⟩,⟨Z2164,(R Z6858 u104 104),Z2164,Z2164⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7571,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z653,(R Z4999 u100 100),Z653,Z653⟩,⟨Z1553,Z5982,Z1553,Z1553⟩,⟨(R Z2344 u125 125),Z6976,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3524,Z7750,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3786,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z973 20),(R (R (R Z5361 u26 26) u90 90) u100 100),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1813 u100 100),Z6402,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u20 Z2681 20),Z7215,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4271 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R Z5522 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1986 7),(R Z6764 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),(R Z7446 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z491 u90 90),Z4616,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1379,(R Z5683 u100 100),Z1379,Z1379⟩,⟨Z2210,Z6885,Z2210,Z2210⟩,⟨Z3355,Z7595,Z3355,Z3355⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z5197 u26 26) u90 90),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u127 Z1592 127),Z6050,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2425 u48 48) u63 63),Z7018,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3596,Z7778,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z989 20),(R (R Z5384 u26 26) u90 90),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1830,Z6558,Z1830,Z1830⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7295 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4303 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),(R Z5594 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2043,Z6804,Z2043,Z2043⟩,⟨(R u57 Z3022 57),Z7490,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4921 u26 26) u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u20 Z1412 20),Z5717,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2239,Z6901,Z2239,Z2239⟩,⟨Z3415,(R Z7623 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z749 71),(R Z5254 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1654 u128 128),Z6134,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),Z7064,(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128)⟩,⟨Z3653,Z7813,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3899,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1070,(R (R (R Z5410 u26 26) u90 90) u115 115),Z1070,Z1070⟩,⟨Z1895,(R Z6682 u104 104),Z1895,Z1895⟩,⟨Z2831,Z7325,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z344 7),Z4380,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1224,Z5623,Z1224,Z1224⟩,⟨(R u121 Z2115 121),Z6832,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3120 u128 128),Z7530,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z615,(R (R Z4950 u26 26) u90 90),Z615,Z615⟩,⟨Z1484,(R Z5808 u115 115),Z1484,Z1484⟩,⟨(R u76 Z2284 76),(R Z6934 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3469,Z7708,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5321 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),(R Z6234 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7100,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3753,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5347 u26 26) u90 90) u115 115),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1758,Z6350,Z1758,Z1758⟩,⟨Z2668,(R Z7163 u104 104),Z2668,Z2668⟩⟩,⟨⟨Z287,Z4212,Z287,Z287⟩,⟨Z1114,(R Z5468 u115 115),Z1114,Z1114⟩,⟨Z1955,Z6740,Z1955,Z1955⟩,⟨Z2911,(R Z7409 u80 80),Z2911,Z2911⟩⟩,⟨⟨Z436,(R (R Z4496 u100 100) u115 115),Z436,Z436⟩,⟨Z1358,(R Z5666 u100 100),Z1358,Z1358⟩,⟨Z2180,Z6863,Z2180,Z2180⟩,⟨Z3319,Z7577,Z3319,Z3319⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5012,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1574,Z5998,Z1574,Z1574⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6992,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3530,Z7757,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3803,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z977 20),(R (R (R Z5368 u26 26) u90 90) u115 115),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1817 u115 115),(R Z6430 u104 104),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u20 Z2685 20),Z7249,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4279 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R (R Z5527 u100 100) u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1993 7),(R Z6774 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),(R Z7457 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4640,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1386,(R Z5694 u100 100),Z1386,Z1386⟩,⟨Z2222,Z6889,Z2222,Z2222⟩,⟨Z3375,Z7602,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5202 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1598 127),Z6074,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z7037,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3611,(R Z7798 u104 104),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3841,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,(R (R Z5388 u26 26) u90 90),Z1023,Z1023⟩,⟨Z1834,(R Z6582 u104 104),Z1834,Z1834⟩,⟨Z2757,(R Z7300 u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4307 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u20 Z1187 20),Z5600,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2054 u48 48),Z6809,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7501,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u76 Z586 76),Z4934,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u76 Z1439 76),Z5741,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2245,Z6919,Z2245,Z2245⟩,⟨Z3427,Z7650,Z3427,Z3427⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z5272 u115 115),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6162,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u57 Z2512 57),(R Z7072 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3670,(R Z7818 u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4060 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1075,(R Z5419 u100 100),Z1075,Z1075⟩,⟨Z1900,Z6710,Z1900,Z1900⟩,⟨(R Z2849 u63 63),Z7353,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4416,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1231 u84 84),(R Z5638 u115 115),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2123 121),Z6840,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3209 126),(R Z7541 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z628,(R Z4961 u115 115),Z628,Z628⟩,⟨(R Z1495 u125 125),Z5833,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2313,(R Z6939 u80 80),Z2313,Z2313⟩,⟨Z3475,Z7720,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5325 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1713,Z6266,Z1713,Z1713⟩,⟨(R Z2607 u118 118),(R Z7123 u104 104),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3715⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33404 ok33404)
