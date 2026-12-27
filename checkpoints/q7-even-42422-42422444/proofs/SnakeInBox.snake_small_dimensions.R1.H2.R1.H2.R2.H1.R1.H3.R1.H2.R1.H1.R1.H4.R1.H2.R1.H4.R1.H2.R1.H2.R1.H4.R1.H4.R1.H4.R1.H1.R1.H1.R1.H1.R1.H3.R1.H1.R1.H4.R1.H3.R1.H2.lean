import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s15201 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 972874285662797872) (lf 57349) (lf 57349)) (lf 1466531) (lf 57731273252903) (lf 1138800)) (node (node (lf 1302673) (lf 7969930269934786052116) (lf 1302673) (lf 1302673)) (lf 13356277955) (lf 135255098540210) (lf 10469310492)) (node (lf 85232590831888008332066826) (lf 14966972615) (lf 3326241) (lf 12214632502)) (node (lf 8338730055520019054755) (lf 15101272277) (lf 3441009) (lf 9372063002007264231514))) (node (node (node (lf 7158066364012550996100) (lf 936856483760046148) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12886417590) (lf 62129454243941) (lf 9060614216)) (node (node (lf 5436219409) (lf 1044936279357980704) (lf 5436219409) (lf 5436219409)) (lf 56630151028807) (lf 1693419988264484952) (lf 1008892085954936860)) (node (lf 87971467575436) (lf 6107586579) (lf 3227975) (lf 15033172040)) (node (lf 26940786663461) (lf 122060489179290) (lf 3219847) (lf 891794099207192596))) (node (node (node (lf 7231862348606289805445) (lf 1044949471886901328) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 173727132516380) (lf 61030076801099) (lf 327704)) (node (node (lf 12013707411) (lf 882806693175001126) (lf 12013707411) (lf 12013707411)) (lf 12101532535098593321028) (lf 140204243271870) (lf 12214255660)) (node (lf 14966579355) (lf 118761551708308) (lf 3490133) (lf 136354072559706)) (node (lf 11068262641749675245580) (lf 14967070879) (lf 119855827861528) (lf 101165405634586))) (node (node (node (lf 1155211) (lf 1044936278015803404) (lf 1155211) (lf 1155211)) (lf 9371810785588483047582) (lf 62129856716849) (lf 15435874328)) (node (node (lf 954848892909928580) (lf 1044949475108126800) (lf 954848892909928580) (lf 954848892909928580)) (lf 14027366541) (lf 3244303) (lf 116553870278700)) (node (lf 123705863938193) (lf 999917878626533526) (lf 3514795) (lf 17046683754)) (node (lf 16040583343) (lf 123709958062240) (lf 1138732) (lf 936838891574001700)))) (node (node (node (node (lf 1106053) (lf 108864000294982) (lf 1106053) (lf 1106053)) (lf 34638307581975) (lf 128108608643239) (lf 100064618414134)) (node (node (lf 1302663) (lf 1044936278686892054) (lf 1302663) (lf 1302663)) (lf 13624729795) (lf 8523800631) (lf 10469572636)) (node (lf 14698143899) (lf 53331750412361) (lf 3309863) (lf 139650191573046)) (node (lf 10773096719422698307588) (lf 136354476007636) (lf 3359091) (lf 891789701160681484))) (node (node (node (lf 4630618117) (lf 1071964472581406788) (lf 4630618117) (lf 4630618117)) (lf 16644571321) (lf 62129454227497) (lf 1117009264881107028)) (node (node (lf 10805715081) (lf 7010555471708161441828) (lf 10805715081) (lf 10805715081)) (lf 15503777987) (lf 136904835801273) (lf 589864)) (node (lf 2214846487) (lf 14295916691) (lf 3490121) (lf 16643981384)) (node (lf 1333122667527872548) (lf 69825498701915) (lf 3408255) (lf 1044916486538067988))) (node (node (node (lf 581639) (lf 1071975467697684568) (lf 581639) (lf 581639)) (lf 11732417495893667069982) (lf 1630363545428901930) (lf 4832198680)) (node (node (lf 14161207443) (lf 972878685722574886) (lf 14161207443) (lf 14161207443)) (lf 12175256455500754599946) (lf 3227907) (lf 14630469676)) (node (lf 1318945) (lf 14967054547) (lf 3391835) (lf 15033303136)) (node (lf 7449485359) (lf 1843297) (lf 9060614168) (lf 738678308946083872))) (node (node (node (lf 80999653353768227677749252) (lf 7674566191972782178324) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 1441187619047604256) (lf 1657386792661942320) (lf 17046683672)) (node (lf 84022336846697872777953286) (lf 5436465227) (lf 3195157) (lf 139646433034284)) (node (lf 1008894837821505680) (lf 1777753) (lf 3457381) (lf 9150566945342316298294)) (node (lf 62126769446959) (lf 1859683) (lf 12885426187) (lf 101166210940966)))) (node (node (node (node (lf 1597573) (lf 122058139828318) (lf 1597573) (lf 1597573)) (lf 105015642841239) (lf 135805324288167) (lf 100064618741814)) (node (node (lf 1695903) (lf 6125057710773940551712) (lf 1695903) (lf 1695903)) (lf 1613893) (lf 16712130743) (lf 10469802012)) (node (lf 18143888236557) (lf 12396716465226540187664) (lf 3522861) (lf 123158187999296)) (node (lf 11074289796) (lf 1558297154224275530) (lf 3375481) (lf 675621317093015572))) (node (node (node (lf 9463472261) (lf 999907978054975558) (lf 9463472261) (lf 9463472261)) (lf 12013887643) (lf 66528037642313) (lf 1117015861950873696)) (node (node (lf 14027071633) (lf 972878685588357156) (lf 14027071633) (lf 14027071633)) (lf 48933166964805) (lf 2089087) (lf 819240)) (node (lf 4228112411) (lf 1744981) (lf 3178833) (lf 14227947604)) (node (lf 95668988559498) (lf 15101321435) (lf 9059893259) (lf 747680010642702358))) (node (node (node (lf 1630343) (lf 7969714092754625363980) (lf 1630343) (lf 1630343)) (lf 17114341567) (lf 69826572574827) (lf 139646432804888)) (node (node (lf 10182728842672787832836) (lf 8560226090190170095654) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 981897982089117834) (lf 3350935) (lf 917548)) (node (lf 53330676293661) (lf 16577716441) (lf 3162463) (lf 917604)) (node (lf 7449468967) (lf 1585320401457315872) (lf 327687) (lf 891800696276959264))) (node (node (node (lf 10537279629) (lf 7969732111551181389844) (lf 10537279629) (lf 10537279629)) (lf 106115624272032) (lf 811091) (lf 123151745351704)) (node (lf 819742003734659206) (lf 5302214727) (lf 3227927) (lf 1144034160575987756)) (node (lf 2617548835) (lf 66526426865737) (lf 3391851) (lf 1008922871206674504)) (node (lf 11879694480) (lf 15504007363) (lf 15033491552) (lf 972868788104658982)))) (node (node (node (node (lf 1204363) (lf 936853185225162814) (lf 1204363) (lf 1204363)) (lf 9076626847213796245654) (lf 135805726941383) (lf 123151745351687)) (node (node (lf 3288473613) (lf 828753601639006240) (lf 3288473613) (lf 3288473613)) (lf 11953868501719538221060) (lf 2023655) (lf 139648446742556)) (node (lf 88521223397517) (lf 123159329751184) (lf 3522881) (lf 136352327729216)) (node (lf 56628540153895) (lf 122610245066907) (lf 3473785) (lf 792714907404861460))) (node (node (node (lf 10000375941) (lf 972888579313958986) (lf 10000375941) (lf 10000375941)) (lf 11946770586) (lf 16644907238) (lf 136348502524016)) (node (node (lf 1812111379) (lf 828755801064947750) (lf 1812111379) (lf 1812111379)) (lf 57730333745223) (lf 1720444884026638398) (lf 17046683688)) (node (lf 10805829783) (lf 1531270608053633044) (lf 3342673) (lf 123159932829786)) (node (lf 3020251173) (lf 140202833862863) (lf 1105944) (lf 891795198718820374))) (node (node (node (lf 106507) (lf 7453232280287582666764) (lf 106507) (lf 106507)) (lf 12819292335) (lf 140203773452463) (lf 14227767320)) (node (node (lf 85771907383428) (lf 7969876242132420296752) (lf 85771907383428) (lf 85771907383428)) (lf 1663173) (lf 3244301) (lf 105557948629036)) (node (lf 87046201075363972919820304) (lf 14967005335) (lf 3375457) (lf 136354877866086)) (node (lf 16040468655) (lf 123710025179297) (lf 116557292929064) (lf 765702105733611556))) (node (node (node (lf 647199) (lf 7969741118750436147220) (lf 647199) (lf 647199)) (lf 5033730115) (lf 2023603) (lf 123152013983768)) (node (lf 48930482233365) (lf 14027448523) (lf 3277083) (lf 12214403126)) (node (lf 11476967587) (lf 53332287234073) (lf 3539307) (lf 136347495776328)) (node (lf 3691405347) (lf 1603338648727339044) (lf 868363) (lf 972870987127914538))))) (node (node (node (node (node (lf 548869) (lf 1044931879700856880) (lf 548869) (lf 548869)) (lf 1466515) (lf 61029808136231) (lf 16644104312)) (node (node (lf 1433745) (lf 6493992586751244533782) (lf 1433745) (lf 1433745)) (lf 13624713411) (lf 8523817079) (lf 85768618180636)) (node (lf 10671595675) (lf 16040714439) (lf 3195173) (lf 12214681654)) (node (lf 55528088969251) (lf 16711885013) (lf 3457393) (lf 1144037459110953056))) (node (node (node (lf 1089541) (lf 972885280779075652) (lf 1089541) (lf 1089541)) (lf 136352328261814) (lf 66527500755045) (lf 139647037456456)) (node (node (lf 9731940489) (lf 6494001601647080685604) (lf 9731940489) (lf 9731940489)) (lf 12027628456416746422278) (lf 206716307161192) (lf 360488)) (node (lf 86321998758028) (lf 1745107) (lf 3260743) (lf 819272)) (node (lf 57727112241189) (lf 120410617757850) (lf 3416479) (lf 936830095480979476))) (node (node (node (lf 1105927) (lf 1071971069651173456) (lf 1105927) (lf 1105927)) (lf 1564735) (lf 58830516477995) (lf 360472)) (node (node (lf 14161191059) (lf 891813892429758502) (lf 14161191059) (lf 14161191059)) (lf 1663051) (lf 140204243140798) (lf 12885426220)) (node (lf 12819095703) (lf 972894631594852500) (lf 3539285) (lf 139652607492186)) (node (lf 3288719403) (lf 140202699612367) (lf 123154362794008) (lf 882790198487318554))) (node (node (node (lf 1269899) (lf 7969876222341210996748) (lf 1269899) (lf 1269899)) (lf 1581121) (lf 62129454063665) (lf 868376)) (node (node (lf 116558702747780) (lf 1044953873154637912) (lf 116558702747780) (lf 116558702747780)) (lf 1712269) (lf 3260687) (lf 119852807815212)) (node (lf 123708011454621) (lf 1108007568621060246) (lf 3375461) (lf 16643981424)) (node (lf 1450033) (lf 123709957996704) (lf 9328951340) (lf 972867688593031204)))) (node (node (node (node (lf 1138821) (lf 111063023550538) (lf 1138821) (lf 1138821)) (lf 65424633159703) (lf 135805726957799) (lf 954863185621057590)) (node (node (lf 1433735) (lf 7969714100451206758426) (lf 1433735) (lf 1433735)) (lf 14161600707) (lf 17114800375) (lf 116558702215196)) (node (lf 8043492070650799079562) (lf 62127843434569) (lf 3522857) (lf 12885491776)) (node (lf 11074289796) (lf 1794139) (lf 3391859) (lf 936825697434468364))) (node (node (node (lf 2483200005) (lf 909835985507401798) (lf 2483200005) (lf 2483200005)) (lf 12819259563) (lf 66527500738633) (lf 123154362826848)) (node (node (lf 11879456905) (lf 7674638258362913259556) (lf 11879456905) (lf 11879456905)) (lf 15503843527) (lf 136905708339416) (lf 14227767336)) (node (lf 4228128799) (lf 1794259) (lf 3162443) (lf 17046683720)) (node (lf 1400875) (lf 53332690034719) (lf 3441023) (lf 1071938084302340116))) (node (node (node (lf 1122439) (lf 1044957168468295774) (lf 1122439) (lf 1122439)) (lf 12953575607) (lf 1630361895557480490) (lf 116553870049304)) (node (node (lf 14161240211) (lf 999900283486847014) (lf 14161240211) (lf 14161240211)) (lf 12175328513094792527882) (lf 3260675) (lf 15033172012)) (node (lf 53328528793625) (lf 14564352199) (lf 3440987) (lf 136354475212896)) (node (lf 3154468903) (lf 53332689952801) (lf 136348502523928) (lf 747685508200841248))) (node (node (node (lf 9887580933094851559428) (lf 7969714097152671875092) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 106115691389105) (lf 1657386792259289136) (lf 105559827677208)) (node (lf 10256524826167014998022) (lf 5436465223) (lf 3277077) (lf 116555749425196)) (node (lf 1008911880453079196) (lf 53332287332425) (lf 3506533) (lf 1144014369366818870)) (node (lf 62125695672361) (lf 7181475939) (lf 1105992) (lf 882796795557085222)))) (node (node (node (node (lf 1204359) (lf 127555697967208) (lf 1204359) (lf 1204359)) (lf 100617327796375) (lf 128108608413863) (lf 105562176553024)) (node (node (lf 7600842271574581133446) (lf 6493992592248802672672) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 55531042021443) (lf 17114783975) (lf 10469851164)) (node (lf 15944730714125) (lf 12396716473473078771728) (lf 3309885) (lf 12885721152)) (node (lf 11074289796) (lf 1558297154224275482) (lf 3408249) (lf 720657313366802452))) (node (node (node (lf 10000343173) (lf 1044943974328762438) (lf 10000343173) (lf 10000343173)) (lf 12752142506) (lf 66528037642281) (lf 1144037459715145824)) (node (node (lf 14027202705) (lf 1044936279626416164) (lf 14027202705) (lf 14027202705)) (lf 57729259987013) (lf 1720444884563640414) (lf 868392)) (node (lf 4228112407) (lf 48933972254741) (lf 3211601) (lf 14227996756)) (node (lf 26941055131685) (lf 140202833862875) (lf 100064618266635) (lf 792716006916489238))) (node (node (node (lf 79174032212100) (lf 6493992581253686394892) (lf 79174032212100) (lf 79174032212100)) (lf 140200686117047) (lf 69826572574799) (lf 12214255640)) (node (node (lf 83418980732527781374738436) (lf 7969786166841337839658) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 14027415749) (lf 3482023) (lf 16643981356)) (node (lf 53328528744465) (lf 14967054487) (lf 3244383) (lf 16643981412)) (node (lf 7449600047) (lf 1585320401457250336) (lf 1105960) (lf 936836692550746144))) (node (node (node (lf 10537246853) (lf 828753600833699860) (lf 10537246853) (lf 10537246853)) (lf 106115624206496) (lf 1666396739890462770) (lf 6711476248)) (node (lf 18143619768341) (lf 6375989323) (lf 3277079) (lf 1144037459110920236)) (node (lf 2885984291) (lf 48933972287513) (lf 3441003) (lf 119854284357704)) (node (lf 105564995960976) (lf 15504007331) (lf 819211) (lf 1044926382142717990)))) (node (node (node (node (lf 1335435) (lf 972881982244192318) (lf 1335435) (lf 1335435)) (lf 9076653869361651826838) (lf 135805189808295) (lf 123154362794056)) (node (node (lf 5435957261) (lf 8560036935707285307424) (lf 5435957261) (lf 5435957261)) (lf 14295802051) (lf 16577781943) (lf 864776897073512476)) (node (lf 86322065875085) (lf 1728595) (lf 3547567) (lf 139650862661696)) (node (lf 88858040197222780681601030) (lf 122610245001371) (lf 3506553) (lf 101165002981396))) (node (node (node (lf 11074183301) (lf 1044946173352017994) (lf 11074183301) (lf 11074183301)) (lf 532525) (lf 1908966) (lf 10469212184)) (node (node (lf 1812127763) (lf 828759099599880230) (lf 1812127763) (lf 1812127763)) (lf 48933703852101) (lf 140204310257855) (lf 105559827677224)) (node (lf 12819112095) (lf 1531272257522401300) (lf 3375445) (lf 14630551642)) (node (lf 24741897609229) (lf 140202833862815) (lf 1138712) (lf 936831194992607254))) (node (node (node (lf 221195) (lf 7969759128750899150860) (lf 221195) (lf 221195)) (lf 17114325175) (lf 139654017433774) (lf 14630469656)) (node (node (lf 954848892909928580) (lf 8560226095687728234544) (lf 954848892909928580) (lf 954848892909928580)) (lf 13624713357) (lf 3260685) (lf 954868679756480556)) (node (lf 123705863954589) (lf 14161600663) (lf 3408225) (lf 139653412798566)) (node (lf 11745452199) (lf 123710025113761) (lf 9060515880) (lf 101166076723236))) (node (node (node (lf 81605370723245044590002182) (lf 7969786154746709934100) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 5033746499) (lf 1859795) (lf 123152819290136)) (node (lf 1261056276323049492) (lf 14027448519) (lf 3178785) (lf 116560447045686)) (node (lf 11476983971) (lf 66526963769369) (lf 3285391) (lf 136347495825480)) (node (lf 3691405331) (lf 1603336999258325028) (lf 1138794) (lf 882802293115224112))))) (node (node (node (node (node (lf 548883) (lf 104465953783870) (lf 548883) (lf 548883)) (lf 1499191) (lf 131407277777123) (lf 16644137080)) (node (node (lf 1695889) (lf 828753600967917590) (lf 1695889) (lf 1695889)) (lf 14161584323) (lf 8121147495) (lf 10469343260)) (node (lf 10537361555) (lf 16040845519) (lf 3211559) (lf 12214730806)) (node (lf 55528357437477) (lf 16711950553) (lf 3482023) (lf 101164466110476))) (node (node (node (lf 1409392645) (lf 999906878543347780) (lf 1409392645) (lf 1409392645)) (lf 16644513974) (lf 66528037642341) (lf 1008922873824018516)) (node (node (lf 10805715085) (lf 828753601907441700) (lf 10805715085) (lf 10805715085)) (lf 12027736546106405347334) (lf 206716307161176) (lf 12214255656)) (node (lf 87971467526284) (lf 14698586323) (lf 3342663) (lf 868424)) (node (lf 57727649128487) (lf 1826911) (lf 3359103) (lf 972858892500008980))) (node (node (node (lf 188423) (lf 999917873659625560) (lf 188423) (lf 188423)) (lf 69823350956087) (lf 1630363545429098570) (lf 100059182366744)) (node (node (lf 10403111059) (lf 909828290939273254) (lf 10403111059) (lf 10403111059)) (lf 58829979639883) (lf 1148553160883421374) (lf 589868)) (node (lf 14966579351) (lf 117112082825364) (lf 3227993) (lf 15033204832)) (node (lf 3288719399) (lf 17114587343) (lf 9060515864) (lf 891797397742075930))) (node (node (node (lf 1400971) (lf 8560226075896518934540) (lf 1400971) (lf 1400971)) (lf 4362592305) (lf 1657386792662138960) (lf 917528)) (node (node (lf 30238247673875) (lf 7969930296323065118788) (lf 30238247673875) (lf 30238247673875)) (lf 1613965) (lf 3293455) (lf 7114129452)) (node (lf 123708011454609) (lf 1108004269683425430) (lf 3391845) (lf 17046683760)) (node (lf 35737416622125) (lf 1013431976446263456) (lf 12214919222) (lf 1044925282631090212)))) (node (node (node (node (lf 1204357) (lf 114361558433872) (lf 1204357) (lf 1204357)) (lf 105015777091751) (lf 131407277777095) (lf 1008906381149601846)) (node (node (lf 1695879) (lf 6493992588950267789338) (lf 1695879) (lf 1695879)) (lf 15235342531) (lf 16712130791) (lf 119857237147676)) (node (lf 1286173) (lf 62128917192777) (lf 3260715) (lf 116561118134336)) (node (lf 1351842) (lf 52232909905995) (lf 3424627) (lf 972854494453497868))) (node (node (node (lf 4630683653) (lf 936857583271673926) (lf 4630683653) (lf 4630683653)) (lf 12819259547) (lf 66527500738601) (lf 1035951068658057312)) (node (node (lf 14026940553) (lf 7969786163542802956324) (lf 14026940553) (lf 14026940553)) (lf 1035941177349128326) (lf 136905708339384) (lf 14630469672)) (node (lf 6375612447) (lf 1728707) (lf 3195211) (lf 123159530176596)) (node (lf 10994466657705893576714) (lf 12913153249393756454942) (lf 3473791) (lf 720658412878430230))) (node (node (node (lf 1237127) (lf 7969660049559096819724) (lf 1237127) (lf 1237127)) (lf 12953575599) (lf 1957999) (lf 7113900056)) (node (node (lf 1220629) (lf 1044936279760633894) (lf 1220629) (lf 1220629)) (lf 14698537163) (lf 3293443) (lf 819244)) (node (lf 35736342732825) (lf 14564352151) (lf 3473755) (lf 139653010145376)) (node (lf 4228243499) (lf 53332287299617) (lf 10470088732) (lf 101165808287776))) (node (node (node (lf 9887652990688889487364) (lf 7231862348601457147924) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 106115691389089) (lf 974947) (lf 105560632983576)) (node (lf 10256632915856606773254) (lf 6376005711) (lf 3162391) (lf 1144030862041055276)) (node (lf 1008911880453079184) (lf 66526963769429) (lf 3539301) (lf 1008911876358930496)) (node (lf 62126769446953) (lf 6778806339) (lf 1138760) (lf 891803994811842598)))) (node (node (node (node (lf 1335431) (lf 130854232850542) (lf 1335431) (lf 1335431)) (lf 7010591510958326464662) (lf 131407143526599) (lf 105562445217856)) (node (node (lf 1187857) (lf 8560027928508030550048) (lf 1187857) (lf 1187857)) (lf 55531042054213) (lf 2089207) (lf 10469900316)) (node (lf 18143888187405) (lf 15101206735) (lf 3277119) (lf 12885770304)) (node (lf 1351812) (lf 1558297154224209946) (lf 3424633) (lf 738671711876317204))) (node (node (node (lf 11074084997) (lf 1071965572093034566) (lf 11074084997) (lf 11074084997)) (lf 12752142490) (lf 62129453998121) (lf 126452897726564)) (node (node (lf 1204243) (lf 7969876235535350530084) (lf 1204243) (lf 1204243)) (lf 48933703852103) (lf 1720444884563640382) (lf 917544)) (node (lf 6375596055) (lf 1531272257522516036) (lf 3244369) (lf 136353669906516)) (node (lf 3288703019) (lf 15101321423) (lf 9060286475) (lf 101165137199126))) (node (node (node (lf 9195012228) (lf 7969732107153134878732) (lf 9195012228) (lf 9195012228)) (lf 140200686117039) (lf 69826438324271) (lf 12885426200)) (node (node (lf 117108525670547) (lf 972878685991010346) (lf 117108525670547) (lf 117108525670547)) (lf 1712331) (lf 3178765) (lf 17046683692)) (node (lf 53330676293657) (lf 14564253847) (lf 3318163) (lf 17046683748)) (node (lf 11879702699) (lf 1585320401054597152) (lf 327691) (lf 972865489569775648))) (node (node (node (lf 702640716170477700) (lf 7231871355800711905300) (lf 702640716170477700) (lf 702640716170477700)) (lf 106115221553312) (lf 2023651) (lf 7114129432)) (node (lf 48929945346069) (lf 6375989319) (lf 3326231) (lf 7517061164)) (node (lf 3422904355) (lf 66526426865689) (lf 3457387) (lf 1117012562409111624)) (node (lf 12886352016) (lf 126459072495778) (lf 868359) (lf 101166479376426)))) (node (node (node (node (lf 1335443) (lf 891820487486259268) (lf 1335443) (lf 1335443)) (lf 9076653868811560468630) (lf 9076870067985174806694) (lf 9060515912)) (node (node (lf 3288604689) (lf 8560081971703559094304) (lf 3288604689) (lf 3288604689)) (lf 14295801989) (lf 2023607) (lf 864776897878818844)) (node (lf 88521223348365) (lf 6107603027) (lf 3342661) (lf 14227767368)) (node (lf 88859811084653856798556166) (lf 122060489244874) (lf 3539321) (lf 855765302188163092))) (node (node (node (lf 13221666949) (lf 972891877848842320) (lf 13221666949) (lf 13221666949)) (lf 532509) (lf 16644907238) (lf 85768618082328)) (node (node (lf 10134659219) (lf 7674638259462424887334) (lf 10134659219) (lf 10134659219)) (lf 57729796874309) (lf 140203773386943) (lf 119852807815208)) (node (lf 14966595743) (lf 119311307415701) (lf 3391829) (lf 14630600794)) (node (lf 3288703013) (lf 14967070927) (lf 9060286488) (lf 972859992011636758))) (node (node (node (lf 352267) (lf 7969786150348663422988) (lf 352267) (lf 352267)) (lf 17114325167) (lf 1144045712428351662) (lf 15033171992)) (node (node (lf 116558702747794) (lf 1044942878038360132) (lf 116558702747794) (lf 116558702747794)) (lf 1663117) (lf 3326221) (lf 981890277923356716)) (node (lf 123708011454623) (lf 14966907031) (lf 3440993) (lf 917610)) (node (lf 12819226795) (lf 123709622460577) (lf 360455) (lf 882795696045457444))) (node (node (node (lf 1187979) (lf 936849887495585812) (lf 1187979) (lf 1187979)) (lf 5570617411) (lf 1859763) (lf 139646433263640)) (node (lf 1269787) (lf 16040730831) (lf 3244321) (lf 119858981978166)) (node (lf 12013887651) (lf 66526426767385) (lf 3375473) (lf 1144050653250650184)) (node (lf 1499315) (lf 1603338648727093284) (lf 1106032) (lf 891809492369981488))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107764488667204) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 30239992635415) (lf 128108608643271) (lf 17046757502)) (node (node (lf 1302667) (lf 936849887629803542) (lf 1302667) (lf 1302667)) (lf 15235326147) (lf 8121147447) (lf 105563585773596)) (node (lf 14698127515) (lf 1712209) (lf 3227943) (lf 136351656640566)) (node (lf 55528088969221) (lf 136904298930389) (lf 3506545) (lf 882782501905924108))) (node (node (node (lf 2483134469) (lf 1044942874817134660) (lf 2483134469) (lf 2483134469)) (lf 136352328261814) (lf 62129454227529) (lf 1035944471588290644)) (node (node (lf 11879456909) (lf 7969759141945038684196) (lf 11879456909) (lf 11879456909)) (lf 12027736546106338197510) (lf 206716307046488) (lf 12885426216)) (node (lf 2214846491) (lf 14295916739) (lf 3457353) (lf 917576)) (node (lf 57727649128485) (lf 53332690034767) (lf 3383707) (lf 999880490264281108))) (node (node (node (lf 319495) (lf 1044953869933412440) (lf 319495) (lf 319495)) (lf 69823216672815) (lf 1630363545429098538) (lf 105557411594264)) (node (node (lf 12013723795) (lf 936849888703545382) (lf 12013723795) (lf 12013723795)) (lf 58829979607107) (lf 3195139) (lf 14227767340)) (node (lf 14966841503) (lf 118761551593620) (lf 3359067) (lf 15033253984)) (node (lf 4228259887) (lf 9371954918371161129118) (lf 126452897726488) (lf 1044919785072951322))) (node (node (node (lf 1663115) (lf 7969687075554907602964) (lf 1663115) (lf 1663115)) (lf 35738356162593) (lf 1657386792662138928) (lf 16643981336)) (node (lf 30238650343447) (lf 114362766885004) (lf 3326223) (lf 136347495497772)) (node (lf 864779649745649808) (lf 1108007568620961942) (lf 3424613) (lf 139654620758136)) (node (lf 62125695688745) (lf 123709555343520) (lf 12885426183) (lf 765703205245239334)))) (node (node (node (node (lf 1335429) (lf 118759604944984) (lf 1335429) (lf 1335429)) (lf 105015777091735) (lf 135805324288199) (lf 100064618643510)) (node (node (lf 1433759) (lf 828753601236353050) (lf 1433759) (lf 1433759)) (lf 15235375299) (lf 2040055) (lf 123155772080156)) (node (lf 18143888236565) (lf 12396644407632502259728) (lf 3309867) (lf 119859653066816)) (node (lf 11074289796) (lf 52232909840411) (lf 3252619) (lf 1044912088491556876))) (node (node (node (lf 4630814725) (lf 972886380290703430) (lf 4630814725) (lf 4630814725)) (lf 12819194011) (lf 57731139051561) (lf 123154362925152)) (node (node (lf 11879587985) (lf 8781442902787499622436) (lf 11879587985) (lf 11879587985)) (lf 44535120453701) (lf 136905708208312) (lf 15033172008)) (node (lf 2080595991) (lf 1728659) (lf 3342667) (lf 14227898452)) (node (lf 11745452195) (lf 12913288357932668928030) (lf 3506559) (lf 738672811387944982))) (node (node (node (lf 1368199) (lf 7969687071156861091852) (lf 1368199) (lf 1368199)) (lf 12953575583) (lf 62129856929895) (lf 7516553240)) (node (node (lf 46731190542357) (lf 1071957877524906022) (lf 46731190542357) (lf 46731190542357)) (lf 14698504387) (lf 3318163) (lf 868396)) (node (lf 53328528777241) (lf 14967054535) (lf 3490139) (lf 868452)) (node (lf 4228243495) (lf 1585320401457315920) (lf 9060057128) (lf 882793497022201888))) (node (node (node (lf 9887652997286160605194) (lf 7674584206371291693076) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 106115288670369) (lf 974931) (lf 116553870278680)) (node (lf 12282159251) (lf 7449747535) (lf 3211543) (lf 119854284357676)) (node (lf 1008911880453062800) (lf 53332287332377) (lf 3359083) (lf 1008911877164236864)) (node (lf 12886352046) (lf 6778806307) (lf 14228185172) (lf 936839991085629478)))) (node (node (node (node (lf 1597575) (lf 891817188951375934) (lf 1597575) (lf 1597575)) (lf 9076653869361651925158) (lf 127008828350631) (lf 116557292929096)) (node (node (lf 2214731789) (lf 6494001599448057430048) (lf 2214731789) (lf 2214731789)) (lf 55531042021381) (lf 17114783927) (lf 136349911810076)) (node (lf 88521223397525) (lf 15101206673) (lf 3350935) (lf 12885819456)) (node (lf 30239321546787) (lf 1558295504352788506) (lf 3449251) (lf 747678911131074580))) (node (node (node (lf 13221568645) (lf 936859782294929482) (lf 13221568645) (lf 13221568645)) (lf 12752076954) (lf 66527500509225) (lf 1117019160485757030)) (node (node (lf 1543675923) (lf 8560226089090658467876) (lf 1543675923) (lf 1543675923)) (lf 57729796874311) (lf 1720444884563509310) (lf 16643981352)) (node (lf 6375858207) (lf 1531272257522515988) (lf 3260753) (lf 139652204838996)) (node (lf 26941055131661) (lf 17114603743) (lf 123154362793995) (lf 882787999464062998))) (node (node (node (lf 9664798854) (lf 828753600296828940) (lf 9664798854) (lf 9664798854)) (lf 140200686117023) (lf 140203773452495) (lf 589848)) (node (node (lf 117108525670533) (lf 1044936280431722544) (lf 117108525670533) (lf 117108525670533)) (lf 14027415693) (lf 3195149) (lf 954863182198259756)) (node (lf 87046200935750735069642768) (lf 14967005383) (lf 3342687) (lf 15435956326)) (node (lf 12819243183) (lf 123710025179345) (lf 9060286504) (lf 1044923083607834656))) (node (node (node (lf 647185) (lf 7674593213570546450452) (lf 647185) (lf 647185)) (lf 4765294659) (lf 2023635) (lf 1008922871206674456)) (node (lf 48930482233367) (lf 7449731143) (lf 3522841) (lf 105565330604086)) (node (lf 11208532131) (lf 66526963769417) (lf 3506539) (lf 1144034160575987784)) (node (lf 1466419) (lf 1603338648727339076) (lf 1106026) (lf 891806193835098154)))) (node (node (node (node (lf 1597587) (lf 909834885995774020) (lf 1597587) (lf 1597587)) (lf 136902151184567) (lf 1908841) (lf 126452897726536)) (node (node (lf 5436088337) (lf 936849888300892192) (lf 5436088337) (lf 5436088337)) (lf 116561454579844) (lf 2039929) (lf 1008892085149630492)) (node (lf 87971467575444) (lf 6107586627) (lf 3211591) (lf 14630469704)) (node (lf 819750800901554310) (lf 122060489244826) (lf 3187075) (lf 882786899952435220))) (node (node (node (lf 13221798021) (lf 999913475613114448) (lf 13221798021) (lf 13221798021)) (lf 368669) (lf 2031849) (lf 85769423388696)) (node (node (lf 10403094675) (lf 855785095410728998) (lf 10403094675) (lf 10403094675)) (lf 57730333810761) (lf 140204243271902) (lf 136347495497768)) (node (lf 10671579287) (lf 118761551708356) (lf 3424597) (lf 14630649946)) (node (lf 26941055082509) (lf 17114587355) (lf 116557292929048) (lf 1044917586049695766))) (node (node (node (lf 614411) (lf 972878683977744396) (lf 614411) (lf 614411)) (lf 17114325151) (lf 1144045712428351662) (lf 819224)) (node (node (lf 116558232961156) (lf 1044943977549987910) (lf 116558232961156) (lf 116558232961156)) (lf 1712325) (lf 3162383) (lf 105560632983596)) (node (lf 106113677893777) (lf 1108007568621060294) (lf 3490145) (lf 16643981418)) (node (lf 16040452267) (lf 123709958062288) (lf 360459) (lf 891802895300214820))) (node (node (node (lf 1187975) (lf 1044936278552674324) (lf 1187975) (lf 1187975)) (lf 6644359235) (lf 1728691) (lf 136347495776280)) (node (lf 10404098780955983101962) (lf 13893198023) (lf 3277089) (lf 123157516910646)) (node (lf 15235113123) (lf 12691792317210304249880) (lf 3408241) (lf 1117012562409291866)) (node (lf 12282388627) (lf 1892455) (lf 917515) (lf 936845488643768368))))))
set_option maxRecDepth 524288 in
private def p15201 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xfe24d6c163024126ae03089a980c604824d3c405090126961db83e090a30ea41c9445f80ce018c22f44af891e12ba089c11310a105f60be817f0901268e240817f0471139602e81c309c9038e07182d0934304ec049499f83aa06c2107c20f0b21267618e8392933723b42514989809a26224ccc32b12b1265e1f583fa930326040498063047126364c68226932b119c4c9c4d30b31264629f8572931b123c09d898d02d9263e247898d870a262e11084ae931301441b049878076037a4c2c08302d9260e27c84db00d5260603281dd012501ee022807a92ff0fc424d848092d3021404184bd08b50bfe17f896892fb111c4bdc243035608ca4bcc54f0b5e15342aa8451088a07d623684b283df07d404181ee92ef092c4bac1fd046525ce4b984330d6e10a43a944338866109435849738ec625c635a842d0ea125be0a483d081c70cac1cf40dd81c6003406e496d88a212d24b5c1dd04c125a614482ac92cf15142b9496587520f42493c593124d258e29e856507ee11c419a434386460d0a4b0c32306811126228844892bf058c138495d8ab60f3a1cac3a90729256e2c984a492b3041c1cf495381ae0d124a4c16102b6024a4a3c595065124ce0bc81b09203017c02e844a91fb078c47cc14904e5167e2a585950949112e1f5844a872f0c741cb418b801a062a0ebc1d704d6167a1ccc3990195169e24a84c0827f04fc07840e9826608240744419813600a4036428d882a1064240428b851a0a2c24045a185f60ab20cdc5070335167e05981f28b2f0bb426f44fb892a0edc2614145828a03c2276c4ed09f5163e0a385508b1b0f34187458984ee0a8a2a8c1e10aa1161627880ea8af70f340ab451580060a8a286c4df128d0a1e298830e850b0a1c1428480843712541db84be823b00e408e8958842b085423c821a8493143428a8248832b01644a94047808e06522bac097126515be02888f88ad3073c4a44567883e23f22b0c03b120103fe02d80fe8337011c0cd406d80b201b2080c05b020101a602c80688597017c16542a380920a8a153c049054d0a9602482a4833b011c0ce40ed808a03b2075c04501d503a602280e88593017c164406b80b201aa037c05900dd157e2cb858c8a8b165c2b344c98b1e1322295c58f0a89137e2cf84de8a37167c29545198a361462288c51b0a21142e28d850a89ef146c27b45578ac2157a2a7c5610a9d15062b085408a53158429445558b0a15d2293c5850a4d14e62c2856888e7169c239451d8b4e15ba28bc5170aad144e28b85388a07145c28e42418aaa090227fc57b09fd131e2d084c6899b168428144738b1211ca120c5130481001e26680068997132c00344c98992001a263c4c7000d24ae247892a92270194489491180ca24420cfc04f033d06c603281b0855b014415640f1809a03c2065c0630195042e031810a827304e42b8c04d0ae12566052807580c201d24abc04d027203c24aac13d07b205a2297c3c708bf0cac1d143678a2e14ba029c1df08bd00c6018804b00a500d601a8366928b001c4a284d892a724c403649518156015e025805689d715ec275494f88c20c424a6c26f02d9252e28f852d8b4214b2497c06503aa024a03dc07b125e03aa168c06705a12526098805b0176082449b49478a620c42273c4e700f525162c784c88b470cf41c444df89be01ea0cac1950339162e2d1858b08e514562bd85148a1f155428745258a2e14924a1c26b03e524c6498807a92830c7419a41ad80ba06b249fc5390a2e1372268c4d10a7124f624184a28a93168c2a448d987a2236425245958b2e1652272c4e500f514f62d1853c8b4b058c139420f8b4e169425b4143809a050c107493b806a242249cc04b015a015a283c58f0a0d0156025803300a924de022807b125e03b226bc5a109ad24d647385629267049c088807b00d624c626f859f09a9134603d84d109cd1386270807a8a43163c29044e389c601ea278c58f09e124be278858f09c1138e27184f301d113b62cf84ec89f315ec27c44fb89f6055a2b8c0bd01e113a62d084e88a1316a4267c5a30ae1083e10780f0832b142403d84cf09c906360c6800f0329160e19e80de89a7134c2c1492d890612d4474c8e90941014e0518052921b0df432848eb890623aa218c377061a10c4486492b870612ba25bc483096d24a6248821f095d249e24184a4924b122425b49238a7a168c2ad4921863a0cda2c6c58d08e514fe2cb853e923f122c260491d8a76151e2d385469237058c1f34919846a08dc10081b0922f007400f83f4922b01c40b08120922705fc0ef81b082bf057c03881209223076c0d8490f896611942d285a70af9243625083cf11b316542cb855c90c7218c0df88d8921708d411c806502f207740d8490980960152483c0c101b1241603382ff05120b42481c0bd01b123f647e883d056e20ba47ec8fd10820ae4416490181b200740c848ff810a02440b448fd857e0ad441948fb80a2126415644f38af613ca47cc2ad081f101c20784808aa30c14049416f8b3e15420b5c16f010205aa47bc48b095d0d9e02580ab00a502be057826f03e50d861b3847706c123d617d88f380a20a0415648f1890e0dec25248ef89460fe4476c5930acb168c2b248eb894612d4474c59111cf169c2d240cb8196042a194c48709490c9e19383290041) (q (ReplayFast.packedGroup 6 0xd261a48439056e012c3d4802f0a0f12a421f434980a2012c3d08349005d10e6017804b13a20cf43cd427f8562201a017c005074a2622002c27f000a0144025802f0ace141c21c88328a0f014402585670a0e10e4423450780a2012c2b382b50872210221ec20f127910e621c89d6857301440258809101e0ad4406402f84fa09fc21e82df005d011e0e28171037e065403682a109b2141c0ce402f939e0f6c045807f00a201340258043002a011c41787bd0faa1f8c4118129005e0b54171883903e206c43c682f1100216dc04b85750329011e4e783db008e012c02887df009e1fb4045807f002a0b8c0f881b10f121ff42ba81a10b9d011e045807f009e013402582b105721fac3db87cf0fba209c0b8812905aa0b8c40f843b03e21e1c02f82f107fe1fec04b81a1008d16e624584aa8b6f013c02581c503861f9a2bac1b7037e1f6221cc61313ba10e221ec04b00a220c442282b1104a0ad416f883e86a3125c4ea427f800a09fc13e4349867a275a13fc38113ad09f62ba85f0840f12744e94005800a014402587a0800b012c00280e5070a1e9415881d10f3d001602587a70aea012c00282b10f3e07442e1837d0c6107464d989d0800b012c3d2834906a200144d983d70c4d0016025879b0c6227343d185b905d60adc0e88207000a0ffc21e40058b6e00143164207811201fc025809f01421e4c4a6879883a301340258791011201fc09981290f3a182c3c9400580961e6c103804f0f2e01343c8804303a200143d581f7134d081e025804f0f2e022c03f81cf038a1e744a18798800b138429082a7000a09fc13e8937041618d20e8c40303a2138429082a7000a09fc13e89370416081c31ac4a10c5711cc2c846278f4627440cc43e985220fa41fb862a8aeb012c1e485fd0aea27343d14575879217f4028804b0aea187e4e6882c8c2f185c31b461d8566208230dc5cb0c12129a30bc42b0c6911d623d847506c915d6046807f063215d22ecc323067d15d62fe80e5011a022c027804b0fde15d441e837706d6185c31486370bb2100c2d1c45d108515d602585fd01ca168c41082b3087e210202dc05b0ae9185e1bb836b0c52184e24c89de8c23022403f816c8c1f120c2594609885617122fec30d0bf9175e30485d68c1709b40b6460981ca10fa2ebc0e5061a18e415b82b5094e166c2ab82af0096211c2da88270b46175c3d445db84f60b222ecc49513bd175e2e480f307a116f62cd81490aae0f420c8c04b00b2017c3c282db101503963f08627032212a4072838300a2012c404804b002e0024157829f100d039604480e500fe05b431381910952012c30987cc8323039431387e103220e0c2de45b980a2012c2dc45bd811201fc0b680510096004c00480df0bd608542da80f30b731ea415b87a08b6b0144026804b0f7e0adc3dc421580a2012c3eb82b70fa106463f085c90b7903962dc8627009e01340c884a901ca092c10a42a58096201a0ccc05100961e84157879e832f012c4ec40e58c4e0e0c31381910952012c00b800913c20a7c072861b0c4a279431540e58c4e005c00487e1053e12a407285d7009617644f285da81cb06641ff80e50c120c3430840e5802e002414f8051009a012c02181970f6a201c40480e505d609dc15782a50b6a185c30e851f052e131a0ccc01700120a7c028804b0c16183c4f38199100e2024157861e93cf012c30489e5852a201a305c60b0bb1278631381910952013c02587e893a3005c004829e8ba7124410f84ac8323189c3f085eb13a2174c02689e100960adc3df82af104e013c3f98017001200540c8829f0fca0cf40d087a9100603cc13787d693c30144027804b001200543f688330ba6068c0c887de8c4f2784313808900fe012c25789e502da184c3ea49e58ba624a4027804b0fe201343de8009002a06443f181a1100209ac40d82090bc9278602586270fc20144247882f055e208c00b800913c117262e1830d0b91189e24786268c1f183c0cc863493c7068440049e193be0a7a3d9c7b301ea1e624eec48f13bd1f863f0848f13ba189e31389df80a2013419183648c4f189c2e185bf06d616f2313c62706e60dbc30d46278c4a0de430b460b8c4e066430549dd8fc2012c4e6883c93b327643cd804d0096276e07987b493b3012c3e649d78026002406f49d1891e12b2309c61b0b7a055430947e18ba6274425489cd001200540c887e083e7022c03f81f28b9b17342dc49d5809e013412d89d383fa08723f0c04b13a61f84027804b03461fba4e9c04b1081274602589cd1019273e0048015032125764dd895c939b023403f8318808f071402349cb83fa08d24e4c03712110c0e18182ac922305ec48849a5892e130247ac26d04650a3e196828f09010cd60b2831707c504e61db821b09f60e044d989a5066a0f7c09c821106460d7c19f88f5082a12024e3c5550a9917be32f8691019e1cba2e6c5cd019e17ba242c48509412716191849d0901270e24889c1887612aa4dfc29512f30fac1fb4471875225e4238846f088a14242594979875225e41c849bd890612824ddc36b084e0a544b1439187520e424dcc43b095916062a2858087fb06141fe49b7870a12ba19ac323076e12541b140198a820cd2005c0610032002c03189b581be048a4d6c06100c626b24d9c38112c126c60c289af87d6) (ReplayFast.packedGroup 6 0x13c02587ef0c2209b415388190a4604cc10484f301d901ee025884109a21f5a023c0430522000c1b4800501e6011c2e5861b0b32149c2e2842b0581011e02383c901c9011e00280f30396170a021c005008603cc2fe81910b85010e0218075056e000c015804b0a0e0b943c7404380ea000c002802b019a00944e889b30012005403d861104de17240c7850701360adc027804b00861fcc40180470fc901ee10a84a9087e0852023c171038a0684036804709b2039c0cd40778736042a02fc1ad0a1e1392028c05900be216200bc115021e213a001c005019a01ec028807500f60ac415a804b0006072c4104003800a01ec07a8075002e000a028c96101ca06641b583710c61005e028804d06c20f6c03b400381ea0ac405b804b05be1f3c09480eb09de13d427884d70a4a13f400b800280ef170c07283770b95000e026805106c20ac4066808d0116013c02583430fd616fc1b585c3076e000c2e3840308ba20a2001c04b07fe0a9c001827b02ce207c16b8786802f01340288361056202240258017001201dc15085c70c2612642df836506d6055c086810f07320a7c3e1407b800a02dc03a804b01d2034c3ea812900f60bac178883d01d620e427782d309ae208c016816705ae1e3203dc0e90096001406985b10faa013c3f8802b00fe082440d807b009620f42fe83e70b8501ee094804f00961fc405b81d71002071404e807a80ff16c4094804b016e022c03f8043023a138c04e81f110010476027804b0fe207140e78801103609ac0f940d3809601d408e883d055e034c411411d840e2732074c04b00ea0014044807f01e61f540698823055e20f4074820702d903a606689cd068e0472069c005019a25844e8402b800a012c01580d301d203d440740e9809a012c3da40d3809601343da80d300960014066802b032e01d415282af09a22032069c04f00961fa416f880d139e1f6c0b880d301d2072e0028191819a0742074c02b000a064405b80cd032e01d4044807f0096010c0b4810d05ca0b643c2880b013601ac13d894481a7012c0028025005a1e141728806805700140258009002a034c015818f0fb5034e025800504fe203403a82af100e03a427784e903962744025804d0f6a02dc066808900fe0cc4069810d136605a2074c1cb009601d413f880d055e201c15b82b906d2001402687b5016e013c3f4805101d2201413e881107b2175c0728631087a18cc25e84bb102a100c316841d08fa0fa410c85390c1a166410584a08397012c13f880d00ea0bac002804d0f6a02dc3e685b10252027c2fe8585009601343da8129009e1fa402184fd09c2055c0e781cb021e201431387f484ff012c02687b5009e1fa403a82e104fe201c4078277061613d419987cd025227341e483d70be22042199c075009609fc268880e861701d402582e104fe203c268804b000a01343da80b70f9a04a407542e1811a01fc18c800500960b843c28025009a1ed405b830b0f9a04a40b3858509b10c2e1ee8206861304a405b80ea84fb04d40754069837e01a2103c3db131104760b185cc80eb01440258005009a20243dc80b7023a1f44079812901d613c427e820700ea20b413e80970c1509f61e4804b00a201343dc812901e6055c08a860a80eb0f240258051009a1ee409480b701e603ac27884fd00fe002404f8157021a045403a8788840f012c028804d0f720014404811d0fa204a405b80f301d613c427e89cd105a027c2fe8157021a04543c4807f001201d20b3c115012e01aa08ec051009609f4417804d0f7202dc08e861f0c22012c028804d0f7209b440b8133009e1fb413787fd038a08240b380a1040e24dc2b480590f8a04643c4420786120c2c317411d80a2012c13e882f07ba01343dc811d016e059c0b1822882cf013c028804b0fda01343dc808900fe25540b38169106209bc13683dd026a1ff440b882d038a028410482ed126e081c2d9427d84fa0cc4028804b0666274440e427d8096014402687b901ea0da406689610b7d066631283770c510476254838713a200ba002c00504f902be1918344805f01440258013103a20b415e88328027160c41382af10810016009802f000a022c028804d0096010c00a85670b9e18dc0cc881d0fa21ee43d083dd026a20b408e82ed0f1200a404d80af0ffa07140ca81b703621fda0ccc04b03321f3c1ee8583070a10fc4134199809606641ee82b30a0e1f5a0ccc277055e0bd41e4808d0116012c02181990b6e1f4c09a811d0f1602bc3ff86390a4a145c15383af07fe100c25885a28c7301640e2809909cd18de2e78013005e01440258809100e1f3415783dd1019189e11787c08be3012c028880905ea023404585250a2e0a9c1d783ff080612c422e88148b9f159c00980050b9e0144025881d0c4e1e240148097025a05241d285f107c5189e0a483a50c3b0b8c1f1460b85c61e222f8c08b00fe01440258043002a0b540d8882b0fee0bcc0e58195036e07c43fe45cf805e0e0401780130096275c3cf82b30f520e1421f45b7809a012c3db82af0f75160e15b861c8333012c0cc87a28aeb013402587b70566141c3df4567802600bc028804f00961fb43f487eb0566141c3f9406d837e01b2268c3dd139910e62cc84a6869303ac1d6851709e9004e01780130012160c1a4804b05be1e8a189c4d10625))) (q (q (ReplayFast.packedGroup 6 0x109c36786c90d8a0c741ec86cc8cf310bc1ec4675861a2572316c2950c5919ce05481248cd726ec138457d8e161c5438787130e1a1c5c1b583c3852a109c18e801887430f0c16683a0872f15f40ee4339872e271c22242d186720b444bc462d8c5a267231cc41d0e1514a62008712858315ac29482c087b30dac1ec463388ca18cc1e74039823e048401c80de8c6f0dcc39043d38a9a1524269855b08d223f41e94633889a0e941ee46298c520f3a318c1eb08cd161622885848c5f151c1c9462d8a9614fc4a046298aae161a2e5c23912d608d22bec00f003a172a236c57f0afa133c47384b3097211b44be462788a21224259452784a2149a130c2611231189611d86f68c3f113425f44f9892a16c207fc0ff09f2132a30dc31d10a1185e1df89988c270db41b883750ce1184622888ea8b97037c2e545798d8e08ec3864087810e15e20c0c015030206bc04945d78bae170a306c0710125006e031801b03b9182e1bd83770cad18263b083a90e7917fe32e837d0e4117f611d86c08be708ec38545f188a2122448745eb8d4e08ec35145d7811606c22e7c6d10b9b08ec38b45cb814a08d409d811e8b9308cc13980a783aa029c0f84433886625c2172c9bd05c9171e11a823700ca16fa2e2c07d010e05b44d545c38b7e00842e0c10503b916fe10082030041149e11b823500ca11e429345b784a2063a052c11f024602940b645b5835608da293c251123208dc0ef84c0892f07f412d84970a4e0872169c1fd05a6096c24b85b38466244c24045b184a2130a2d1c2cf00411686228860e88fb0dec1bb867488df11bc1218447072606ac23e4585932a24f22c1c32307060cfa2bcc08f028e2462291c1ab0a4515d60fe825b0469159e0fe825b046515460108201009d0b5e19182d689cb120c243876a87330e6434942d787060b5a24dc4e50e310fce24d83f30901150e36a823f0d31149e488823283bb08e411a81dd0361144621583770a220fe2292c1fd1389148e121823680f701ec34b4517830a1ae2288c8ed0941143e0c286ae8a0f096411943958752152c2d5839504ff09fc25b44fd812606c4127823289ef266c4bc44f584761b1a22dc45b0d9d006600c897887b30a544df8019803215aa1c4c38907b1138e271871089e7162c4ad420f863a0fac241820f0752152c2a6854f0abe15542d781f7089625ec25b44ef8372112a274c18511dd139611d86d289c708ec36544d18e1e08ec36444bb8daa121611d871a88fb03f411b4471819e19a210bc1fd12ee092c248821f1222085a22ec23f0d210426084825f073e11dc261445b84761c5220ec23b0d89100611d86cc87d301c44da40fb8a8613dc07d43e3885626fa1eec48b097d0f66342823b0d0d0f5e25f844d08890e2611e8388873308fc367439184761b3a1c4c23f0d850d2612d849709850d1e3a7842d0d650c9e24a8480850705440a6867880cf019c193833f06820a0c06a8020866710942158726864b19a447887088383070434d430b86ee0dec3394305853a254a181c5730a8a25e2172c4850eb50b86186843508c90b4e12d82d285af123c1af42d3892e1312168c5410ad50b26241836d0b3e083a0e7c1cf0b550ae62188724856f02c418c42b3884a119a152c24b13950a864c88336851f0db4194428b851e0b4213fc24301fa08d213ec91d067109e60fb823484e315fc2324253861a119210ac2950e49083e18e8390841700841018209865e1202103c0a10a1907ce497827283af083c252404788a2109402341d188a224b20e7c5951279000e00185ea8397259c1fc41c1829e19aa0cdc713047a1a420ccc68b047a1c320cbc427137d06460aa863a831f089413840e1817e03820c5c9bd06521c220bbc36d06de199a009c09d0025012e030804a80db009c036416788a211c209fc09b00d5010e1748042827300940b34133892a04e2062c0c5027d04761c189dc822705041cc410f820e0e82076c1e304e503a60b183e280d3041c03440d382ee067a02ec5ff00ba177c0f585d480bb17e407485790a22177c2ea805900ba034a074c9010be5039e12989a481a707040c285f2816f00740c540af85161682046c26d131902261828147097a0f1a03dc23f0da5005e00b8113111501d62c084668097012c051855080d30c941cf404f89020a14026c3f30041011e24188e90965010e13c82c8805f1034181402b8152015a002c6810d0a0614348400380ea000c002804d00961ef415a82b10f760b7c3db4013822a01a2002c005000600ac03a82df0ae90016026800300961eec01585070b69000e0218003000a00ac03a804b008e03cc009804f005e0c1c1ee807a805f001403a802b0006010c017804680ff0234045845a805f03cc0178013087d01ee3e782b3087e01ea009c04b0952004c18384d100f60acc3e740478086000c0028047009f013c0728388809f033405740478006011c1c285ca808f010c304800306d2001405b8075019a26cc2df84a70b2614f402382af05d625041e4804b0b820ec441281350691011e00183690c12129c2cc85270582001406689b30b7e0a542e240438056010c28380028087010c001802b00ea0014027804b008e01ec4e8838300fe034c04487ca81a7013c02584d10fde0226200861680ff274405b80cd00960ffc16f82d90fa620dc178827b1366) (ReplayFast.packedGroup 6 0x189c284844680c7018c3a281b500c6076429380fd020e07a40fc82e103b107e624a85b1074a07e4243870083f30db4190873a83d3018c39741d980c61b34031823b0e2506d603180d1800e1d4a031c063036a034412885a70d961d1c09dc44d06b21d22068c06309c501c649f830e80c7185c08682c7036a018c038849506da1b24367831d01a21b042ba856701fa06ac1508593094e047e21286d081a30fac24383290b26162c0fb8235046603f40d582a080e3090c128825b06da1b2436785df0bba1b0c360831d07d6121c19485930b3616742b2853d0b16155c28c83e312820cdc0fc81fb05260a5c26484cb0a6a13ac068815504d20f441ea83ab074e028418881e909c1018e16381b50276018c11d811e80c704ec16381b50c2e12542d882e10b4e0e941e28527020603f4031836d072e0c744ce854b0a92165429f855b066e0f44066814904e604940ec8071094a024c24385e4872f113439e873f06b310940e5411f8c2e0db4387831d092a1c5408f85750ace03f40d582a10b26129c2128716823f1c5430b836d0e1e0c7424a86f7090e173c1f58425094203942c981b90b16047c150413b847606d412d82510dee121c38a813b030a1a9a0dac0070da606d419cc23b07a506d61638359072e0c7400384950a4e16c42d3806301fa040c1d283c50726152c2a685450aaa134c226875f0c060fac19c82cf058606e40da8763135e0fec234842105220c1c3ac82e708b218321e9c0070e310e5e00386170e810d6600386d3000e08ec1288718864f14e421c43218b3e2672181c1b3059d0b1e24a82370af2094426082c70d8d0b8624a85b104a213044bb81fd092e244c1ac8326858f113439984250e62072e0e5857f0aca133c4d781b9059d0b0618182ce80e701cc25342a18a92133c1c982cf074a1134262405f8386017a129c6af0a1e090621680e4846f001c39a41a98c560ca209dc3eb0a221c2a072c4a100e723b44d74007800e1d140038747000e01cc36587490e9a114416e86ae80e701cc09d80070a4e018c08280e50b721d2439c872d0cba1c8418e8427052a0dcc00c4075885207b403a89ae830f00742e0413b800e041c247861708be26641958401074a0ef41e0852f03fa0394161813b02be024c12682370356112c2aa85ad0dfe1d343138748827726641958107091e100410181fd0c2e0f0422f82610106029409d816d82da00e2039c4e3000f01cc10b83d30542001c3aa873b07521d3c380875108a2189c2d684d30d620b84391418386d619d20b3c42f05820ff2003c1a9054201cc1e9841d01ca001c33185fb091e059c0c1873082cf1d741b786750e49001e20e805d042e098c086800708a6059c228825305ba1a920b3c48f0c021ad40b3873303070c8c1c18583060a0d04255829b01aa15420b3c31d0cf21c9a003c3eb0d92177412086c10da21a8c24481670c4e0e5c16385a90306061c003832103f6162a129c4510c4e16b426981cb04a615f2229c6fd0e7e11263568489030a0e5a20ec3a90c121b2439f84510d5a0b760c28429135e16040e541a987a606a216cc38312c106a63b087650daa09e435c842903d626bc2b6850b03510a86039848f042e0f4c083845f13320cac1d283bd07820e8c20080e50586080c078815f05b20b5416e80930b060484091824d130e052411b81ab1222077c49782a1083a1d3c380875108921424313441d883a1b3c3ae86b303d606144578853114622ac4548883111a114c04d8568883b112c2b985770aaa15142ab85ad07a20da4255841f135e10740c286c10c4e1b4220ec64106de1aaa150c7550cd20b643b285830e6e0dbc150439788a210a42598935135d0a8639b86750e5509e628b86d483eb07d4223411f81fa09e2039c5290b9e1a4c3678693023e01cc1d480e508ce123c2f0841d08a20fac1d483970c861b040aa836f03fa0f44150855b01fa18b220ec4510d8e0e0c2c1896101ae11b420e446f87520fac22884b908de12ca039c0730d921a4e11d846788ce1b0a236c29b04a616fc23644678e2a01cc08f85c50e1e0ea4072846707d611441cb86f703fa11b40e584290bd50e5e18e83310752122431385a90a92162c30d81f701fa0e5a233c71508a21c341c1858312c2035c14d85bf08da094c38541cb87d6119c0da81bd03960b3a316c5491339094e21382528543006c0528239080203340d5831b05420b3a09dc48f0646160c08e80d70d2e100208fc3d30975029608f80a5011e04ec48c42cf87d6111a039c10707a6123c22f899906560f041d180e5059e10040fe85bf00e609844c281208803268c0ee43d985ba04821e9c48b0802149c12885b100c603f40838105123e0e9407285b907a61d4439386650e7e1ccc1bc862c87a711341ec87230e761cbc18683d313390f6634986c507b21b1a2dcc48b06460e0c2c183050b720a6c2a8c55108751a4e2268693061a109c232857f0b0e15942ab83cf06f2198c4d78785830a1902349c44d0e4a1c7c2be8693133a0e4c38e831b0b0616cc3b5c3050d2f0a6c2df46938a9615342a284d3135e06f42334633852a25022bec4290d5110062be85cf0d261004349823b0d9e1b1431986428d271c2c38a87130e2e1954319c30d084e0de431989790522160a319c56b0aca155c2bf86328afb185c2be84f50b9e100411d86c507b3)) (q (ReplayFast.packedGroup 6 0x1a6023810f00d20db4398408b8b36155c1e88149007101a603981fd021e011c03184e503ee04342fc85f50ec21cc4034873d0c120c741a3818b0b26164429e85490b16258c47383370c360fb41f78297096e02e409880fe80d301cc023810f00c61d8423f810712b20e9410180390b7a093a023c08b0c1601cc0fe808b00d2011c0b68007014a1b2436a86c1075206d2052c16d008e01a4045807303fa07dc00380e5037a02920dac321031623c4215865681cb039405283a90e7d03961f584250236062c3a187090b26121c267858b01ca0e34277416d82da01a4045807303fa11e423f800704a2149c2d885a7074a182c0da86c1090e1b4421886c4836b11340c783eb0292045c1e883450ab60a442b284cf132e06e4223416d8116018c0b6836d02a7054c363416d80c6011c045807303fa07dc0b686c9058a1b520b6c3eb014a120c12086ad0d560c742c58926814b1c2424381770d71011e0458073008e05b2033c36913be019a023c47f1332041c1d1812301ae0b0c1d286170406080430581b5014a011c4de842b03a623c432b41d383fa1c120dac45f0c0e168a0b6c10700e611fc1d182c313320e9430b808b03fa05b436a86c70d820294147416d8c2e022c0b6836d02a71cdc241815282db01cc10181fd0116041c30b8999074a11fc1d182c302d902962c98591099e239c052844a82db00e44b7855b0aba1564267859511ce112c19280a58a4612da034c08b00e601a40fe860b014a13440b686c30daa1b0412283a903ad05b62428483048208ec35340a587d607f423c81f7014a1b0c36486c10c860ca424381550b26166c267858b0aae06d41e840a589a207f431283eb03fa07dc243823b0caa23c42c984cf0b160c9c1f58479036901a6034816c8117001c36981f901160a843b3408b800e1b4c12885a7089a1d8c0e584270e5101a62e281fd0406080423f8069020e0e8c30b83c1014a098406b808b0b45048e1a282db024501361f8804c80e701cc0e98746848f120c12941d380e61b2c14981d3090605dc3574237859a08da0e9c07303a60c8c12382690e99091e03984e283a701cc031874c839f10940e785a0836b0e941c683d680e70a4c305807282a705dc355411b88a20d62039c0730526046c0da86630752120c2fa85f9049e16442cd8595048e239c2ab8395063e12dc25983d1079e0ba40e981530296139c1b382ca849f0d1c4de42478b2616442a488e704fe0e4a0dac285023606d412387608237046c0398293049e0b161d480470da1093e14281b50daa091e1918268823701cc149811b09060ea402382410d69083e1d481bd89060c84252411b841e0fac149811b03f61ae40c2842d049d046e107828505260c8c1348709064a121c2c98599099e134c3b2832307d610941ac844f049e13dc3ad81b9037a0a4424c844b08d60d1420082c3060e046c173420f850a01cc14981b509060ea41208247041e1a92123c2a505a61aaa120c1850481083e1d48047090605dc35585d50ba2083c1628247094905de1f58176848f164c2c8859b0aca1524473855707c6186c25b83d1079e049c123809f0a190c862c8859b11ce155c25b83d1048605240c7428585260a141bd864305260a141bd823b0ca90a1622d807305260a1419086c30c86055419c81fb0daa120c1d488d886731b0c32181550d820ca42cd855707aa1b1418685ce864301cc14983210752011c2e64321850a0a4c19081fb09750c862428321074a08ec193c6f7090e1c2c21885ce864308ec24a83eb0caa1bdc38588f1090e14442c981b9099e187c223428580e60a4c0da848307520a1411d86c705bb075c121823505a703f419041d78906075a142c3a9008e120c38685e70bd2083c16282850ab6164c2d483cf07a226f425b84b30256027c21584550a190a16386856507c61c2a127c32707f101ce127815f05261b2439e865b06f61ab40c2842d00e5093e127828505b907ee1a881fa850b0c8c24e8401020e13420fdc9c50646127400d8567092e07ec169817f06a6035c19f82850b850b7612784d1059b061c0838999046a07741e083bd04b2003c00a83e913010b1e4bf83f30b85093e12784b109a208de08382371331093e0da824f09a10a4e003810f064607e413482930ebe1b4c150c6b703d21d8a149c0070ecd09a612884950b66169a0afc01b02bd093e0348107077e08de1e085ca83f7125c191896106a60b4a0dac10f00c606d43b086d506da07ec28b807283f710b435c41b580c61cda0bbc42d09d1043e0688007021e1d2a0afc1070472242c0ee8911020e08e40bf8235049e26641de815f0301043e0fc823700c6043c0fe81f708fe001c3b380070ebe1c1c1f5848902ee1d0418e855f0a9615cc2d5846f0ec505de003875f07d6041c4ac83a5010e0ef4301860502be024c3b1824d0b6a06d2087c1f9046e001c031810f0ebe001c3b383eb02ee0a9407e897703561d0430d854d0aaa111c228876282ef001c3b380070e0e1d041d4817701fa186c2a785af0c4e1d8a0bbc3a9046a090c49285a90a7a05dc3198728821f1d9c3af83eb020e08e448881dd1216006c08382a50e0e08e40bf81ab046a093c0af8181059a043c1d281b50ec507e600383390da505b6083806308fe07f4101895908be0f04130808302d907a622882dc83b30cb44bf41b588a2) (ReplayFast.packedGroup 6 0x193c3238245084a184201cc6ed00721bac36d86d7084a040a076c061003203b422d4103848a23aa076c00b0976046c2e7407380e60dc41ba864880e71b841be864a8017001c0998369000e0edc27d898904be0974005807280c3043c24d40398dda11443754019800e006401c804f8702011e003816307ce0b7c2ec4039809e080400c847f01da0d0406b81930072127c0fe8223067e22c4030804680cb0d940a2835e808f000c023406180ca01842f088d50376217a020c3f50206045c0be85070081047614885d8809f03b401c80190246047422d896107d6061c00d80d70646127419f89df0522013c0988423084a1d5a098c3f711da0b9208ec3510239048e0768039093e0ccc111843f11c5047600d80070116048c12e807281db00641c08006807300e424d404180ce0f9a01cc039008211e40fe898a808300e400c8041000e26cc191811d01ae021c4e14041800e00e40768019008226cc2c1811705be0f9a043c01b058d010600385cb010e056c0204123800e006c045823301fe06bc0ef84c108ee0cfc182829b0bad03fe00a807281db001c099801880e7019c1ef83e707722522031c3eb088900e60038019070e126a00cc063014a00e400c80730eba1cc427284250942164c10a896280e70064031849f00e6001a052c1fd02d900e6003806301fe07dc23f8163003200e4084815302c603b418e83eb014a120c2794015802a06c207fc06302be001c0b180190262054c0bf812301fd05fe0af816d02a6001c0b180ed02fe1c2408d870482ff121c052811b094a164c2b283e30e4d029618e8765014a1caa076c73f01da1d0a0b6c187000e058c4bb824b04e607540d885c90277003c06f81248263001c084806281ff1bbc37880ed884a074407f824301d9018e22d857900c607f40fb8019026204ec1f5823b0d921b0418e8487035104ee0728006826315e403181fd03ee006400380e50e1e0c741f587170dee10942438634820f096c27d40638b9e018c00c8107072208ec21286d503a2099407f41078e2a1b0c08d871a80c7173c031810709ea116c11d86c902470c7409d41078032018c3868715084a04c400381cb089a086a031c019020e018c11a82430b9e05b4091839082db1c54091c42503a212ea07fc451132a26f2020c61d024100660208019000e039439a875f0ec61d041e187288073041c1ec83a28033001c00c83850e621b3c11d871502c60f9c3598725060e048a00cc00703fa023423c83850956107c07282030032058c01c83e707c203f418382e3074a0494066816101fe059e3a1873f0d92112437e41618e661bec2f88736803311e4255841f0af2134418e813b00320a542f9408d876e023427d413b8da20294362410984a213ea072c3b11331010607280410ebe126c0af80e5000e1cd4084831d023202943b141198efa1b9c3bd81e90d7d04263c080750eea1dfc4bb829508a2109c0d582c080eb1e043bf876908a201d41838775032e109c2b2827080eb03a41d286270eea16a42b281968083061c00d8007070a01040b1803907c20f9c08183b5062e0b8c09280df001e002427e824d03e608ca020c2370af2043c22d8007136e06340f7848f070a12ac20f811905c60b7c02083e1024204941d280fd019a01d4364831d021104c636e86df07861b6203ac0ff0e1e04c414a80748263218c45a40758eee1dcc03a86bc81ff0c7407f4041800e0f6c0204119800e0f9c1ef816102b60ed4145813102320b9c14889790ad615044a084d08263006c11a81dd047208340bf818082470a540b3410f931e001a084c019066e0a5429d862f0dc503fe00c8337052a14ec2a383930e3d0106003815b02c206341c2801b07be26244e1805700ce0b8c16f8259046a08cc08b81af008207642eb407588a2061403a40e5800e0edc27d82510692126c046c385136e0f840b0808c81a3040c0434039800e058c01c40a5852a109c00c408b84be040c11a407382c616da034c421089e072a033c317062a024a031c0070036041c1d9823503ba042412e8015122a0e84049404788fe1daa003c0470e8a011c3a78069008e0c2c031807301a207f40348047000e1cec03387550752022a033c04700d203440fe807308f2001c12885b1074a063c0a483d10e02251c2ae406380c601cc06881fd040211e423f8069008e001c08389990c2e0e8c1d2812301ae019c045c1bd0ea9018e06881f700d2011c03187550116029439d872f07520c74072408b80d2011c052804700d2018c068875513320e9424184a5020e080c04540e58906129416485930b22133c2c588e7088611040fa40d181a201cc0af8069008e0394125897703f627140bf81b103aa0c2c39d875509060ea4252859b0aae23e41e840e580d2011c185804700d201cc068815f0e760c8c1348755000e083a068c07302be018c03480470eaa029439d83a909060b7439740a586da1cba039c0470a5101a60688047808e1d1c0398069008e17fa039c07300d2011c36582470e9901ce02386cb00d2138c128813b0b4d01a6003874b008f001c023806908fa19fc1bc877880d3011c03981fd000e1d7c36780a50ec201a4304823b0e2a0c84127406980e6011c2fb85fb00d2080c100847f020e0e8c09180d70b45029602380730d9e001c3af81fd0e06121c23c823b0e2a16c41d282b90eb9)))) (q (q (ReplayFast.packedGroup 6 0x1ca0c8c65500320dd42bc80eb832203ac32a4191890e10cc25185930aca00641be80b1041e0a444bc8722803307e400c85fd0ded05360a6815481d708ec32140198032066c0c884330032121c25085930aca06641f180ea8323064421984870942164c2b289790522083a0c8c23d0322089e0e68654832310cc11e825d093e089c0b5819104b509760b5849f044e1a1c388814f04b710fc450423d893e089c219843f1026074e02b803100aa19ca0e6c23d0c75070635381850d85055634e81550d4106d612d828303821db2075c49f01d5048e17681cc813f027c0914159813e05620bec22f02f904ae0e481b4813b027409541d1825a074a0e6c12d03a1048e175812282b304b40ac411d839a047200cc0190a51096e34d863d02aa1a7a0c8c23d03221a3a12cc8dd11be0abc470424d803e0aa4126425786ee0df432e4253876e13ec13683e4802b0054240424f8d0208fc351424d865a019201dc03b0041092611f8680848f08944af4245890612d206fc4fb076e0cd406f42418da208fc34a423982c6001a0f8c273011e02040f8404181b212740204203810202141e340eb92e61c8c11b86390e4e044c003801906d2058c241820307ce090c18380eb0b4908de084872a841f0e042ec4203841e10f20f0c5630a3a0b3a0a0c495078a0782001c48b00060f72085c141077e042a084c113000e042431c41138d1208fc362410b8226042c10185b28163001c1c44003800602c2026c0030099082e001820a81bf000c06f40678006019a118c0030b7d088e00185c68127000c04940218006008210cc0cf0cad0856004872284230a7419f420f874a06020f1c3a50c3d03ae0f180ea841b1ec40d087ae831f063c3eb420988ba1b32103c861022a2282100c0a904e907de1c283de8163130c1f080b107bd06ce2518593099e07dc0d9844681230204048831883f7076433241b585de06d2059c0b30631045e097894b022d075e0fd81d70c6e1cb20fdc6570cba0dac32c41d786f20dbc38e410f884e043a0dcc0f70f21064e0c9873682db101c47941518cf619b40a8863e816302c40eb411b85de046a097c2f10bb5035e17581b881ab0c8c0b6404781ea011a05dc12f0175013606b80d50099065608983648297052c0ca41f9873200243a741f7932a128a0ebc2fd03ad057e0d08171037e009c0af41f589320d920c4c03d031102f61b280bd00c904fe0148299027e01aa03fc07f12d207d203fc4bd00fd055e094815683eb26a42c741f389260ee40f0c457097d077e22882ce83bb0bec1b04101817e042a04bc029012e04444c1810083b7007c00880d883b31ccc067869483af07844d041d3813e165a0e8c3cb075d072e140802e838b02cc0f841bd882e106c24041b9855e16220dac461040d04ae09581c709bd06c6201827705ee0a9a0d6c40b134d00e601c861306fa0ddc33b41a98c861a1406786c6833b1aec11e8682832f24fc188419388e21a620c7c7c903461f2a07fc7990f5206943cb4017802e03fa0c5c795034e1e620c4c33d053d061e0c286c68303058c1f0417f838a06720bec231022616ca0bdc21101e105661e5815882eb0c8c4b0833f007a240a0b6c9b30702059e01e833e82c31144223415f8a0a13340c440c3817e030c1cf415b870e12aa07fc84d10ce044443540eb81fe11aa00ec01d01b102ee05d80ea82a7006c06c41478a02144c187413f8a061372098c09f0af504960bd81db033d048e15a858c81f703ec19d412188fe11e41b1411f865e0d9208ec175049206b208dc0a1129d046605483e6822f0bc413d82a2821f0c3433540ff9326128a07ec0f30fad004e012801281db03cc1844099891e03b2025c147009501b604c806c81db0e1425540e58926116426040df84ae0954049404181de0d94020836281a303bc10c40c185e60e3c2ed40a58f9a276c3cd408b89320822043c08711a621740dd88ac810f021c0d981bf10b5021e42a81b7114d01d6014813e80c31e943de804781e61f52020c301055900e601c866f06f61dc201cc37506da19c200dc0c10186120200ac0c706c9002e1b588e4801300641b4800b008e029400c83690016011c00480150e4a0dc43984015800e0da40b183e1076e0e941f38307008e0054215837102c10056003836902c60f841db80e501a20e941f38315062e0c1c02389ad007200540fb82e30242049407e80cd0666006a00ac2730466075400a892e8073093401c8067084a188201cc243049a10f4311806680130064005800906d2011c392873106e6198a004c00700320da4005816307c20edc07283e7074a011c004873500ea0b8c18e8121024a046407e80cd052a09f41c94009800e0da40b183e1076e039406883a507ce0c5418b8307008e26b424782e309560484092841f01fa041406680df0012019c1268273125e08cc0fb801b87d6059c0b0831d07260b442a582950abe1be4244872a801700641b4800b007207f400d800713660c8c24e89c501ae0cfc20089df010e0a6c020403988b6006401c85790c860dcc36240398032002c1b4803904761c6c35381e90e2d00e60fe801b000e159c12d89a50116077c07f400b80320184005803901da043c08b86e506fa193208bc483023e0da408e84f6821f243437441038e560df4334403980c2006400580ed08b600e41ba86510c8a) (q (ReplayFast.packedGroup 6 0xdc04a8059061e14cc298853709ae13fc010815900d6000401381d1114a1fa401a88bb03ca01ba010c02510e605bc44c8021010204340888052804b02fc463803b119605bc44c83cb05da00dc04a8025022a01c4035402187160844010803f021a1fa40548033113100fe0e580bf118e00ec46582ed004202041e5812d007e22fc0218885075a154c27880ed10e601543f4404580e201d201fc03b119602fc463804502b2099c01f40458076232c05f88c707960bb401b8095028d010e063817a806704544398033120d00ee3f4804300da230401b80bf118e025405580a3015200ec45d88571132230c02c834f06ba232444283cd008a04a412f812b10e6233c019804b09b2136c278852b09fe02ec1bf8157111e0cc408680e08097008423c80bf118e01d420c810d022206dc447817d1171010e3f480a9113200ec461834f06ba232407b8884807701b446080a30096215a010c7e9007623240108037017e231c04a8081014602a442b8899079a016c4608051021a04540888873111e01dc08088c507160ba4050804280a3028c42b80bf118e016c4608051118600ec46480a911320f340108037012a01d426d84dd09fe144c1878079026203dc1ae888480b7014446180ab1176008401b80bf118e02141408061119a118c3934051817e231c17580a9113200ec4648021006e027c29a85330a4214b426b85150146215c0548899027221cc04a808100d6014408681110716014e080888e8077008401d88c3026a215c3f4806d1182012e05f88c7015622ec01b804b119e046c29984d70405012e02480bf118e0bac02d88bf006e025402580890792014c187405b8152226405588bb00b2027426a8202809702fc463827705d6012401b838b0096223c1cd81171189012e01480a9113202ac45d8037012a044402d8097027e071c05a80b9066222fc439804b0066036a036c9c90fd1014e29a852101ad014604a8081027201ac097812280770d3c010c0bf118e232c01083cb039500864658021118604d442b81cb00b2012405f88c705da00dc04a803b017e231c17687e9015622ec0e188b900a614cc26b808300da24cc452403b83a20a1a010c211119602fc46382ed0042137428980528043232c0288021118a0a2403e87e9015602a445d8899038622e4482806d0272229443980c302f200ea010c0bf118e0bb402985330a5a135c010803f917602ac3f44021817e231c0e381c9038622fc46788b9026a215c03688a502f20704460803f0fd202a4010815111310706021838f03810086042807d0502008415688fb082a006a028c0510423215c09ac0a30fd1014e01b80bf118e02541874051817e231c46582ed006e025402c8051110a011409a805280a301440e5c89902df02a43f44051919604b402c80bf118e0bb401b809500a2014e26f828680a3052401b80bf0c320d541f24037817e231c042805111920aec15a82bf0fd2230446188cd0156028c0548281039622ec42b8899119e11841e681c902de232c01b812d0ade014c1ad8045110905be05f88c700a223243f480ab11760ad446182bf119a0aec46081cb119e072417780a911320f34051885700b2118404a835d110a01140948312824721cc03b88c4806f02fc463805111920aec46087e9006e0ad446182810461014605f88c7010a084402888cd057a1fa446080ab014602a4140834f1176215c44c82ad06aa0d2c4658463079604b4442804500a6071c0e481c3117e233c45c822b0519014e05f88c705da016404a831280a3084405f88c7010a08642068355069e1fa417f8885119602ac05180a900a2011445d88571132080c26a816f03a2048c0e184b100a622e210cc211119e08644658355110a011409a822f0fd1097e08a84ed01d908c603e8230845f02fc46382ef012a02ac05188bb10ae072402c8931040508661a78211817e231c3f488c3055e2724460420380da24ec45240bf815a1fa203bc10d0222223c05f8076838308bc4474151827221ca0a6c14d02a1049e0a7812683730d7c1b0832f12ad01fe34482190e390076007801c8097012c03f412786de049a0bfc1ab12e9057e0b8815f034205fa0d9c1c10e2506661b283610656080a0aac0571212020400680f0829b05540a7814d0edd03e607b87d680c30d5c2b7404780c2066402380f90f5906660dc879282ef00340cc411980ae02b408c417380922022093c12712c905861d2890e824f248c490405f893a017a085c6d1030a1ad2068c7850c85017e0ff80d080170a54186800a8033002400c843300be150c08585268143146c143405f927a1644473859909a6164c26785650906049c1cc83eb135e090422881cf0b0a25b40b08465014204dc0b982ed0bba017a093c93d0b26159424181f907d626bc0bb86b5090611440d94097824e025a0edc38107cd010619189610422076c020425d8d9208fc34642018402015a085c251092a13e408585a684b71a3c11f86ca841712641054233933e09ac1194255880e11d20f0c1e1135d039612a80e481fb03f43d4423d91b623440d088b683c70e3c41d419b8f2a06843cb4199803e0a7a07ec0fd0f7d06463f889e30fc5060e01e829e811f020c0478168821f18a423540eb91fe0ada039c10f03c6060a00cc1f9003201cc3294019803201cc1be86f880e703ac00c81910476) (ReplayFast.packedGroup 6 0x1600c843300361644473859909a6183c1d280350c6200a41838047000a03a4124404780120e22022c40908221202020c8db116e06fc4324017802e147a008c0190d62127c21f8023086e127c1128011102500e612e80090e7500de2178022806710d4011402f8496001c4af85a5047207f44bb82a50466029c08280510275009614a80228027004c2c14023842a044a010c49f004900760108251093e007412381070043001c00ec2e10032082200dc01d003604cc21984a7127a040a00dc433127a008400d80210866129c49e837b0ca2001433e402185c210cc25382570c71007621984a70072041c219893d094e00741ba8668803b10cc49e873680371e0c00286f2802f0174263401381aa0032008c01700ae02a445080ab11ae0214041803110c2242449d8055001e0044459887f055a004c1ff84d902be13c400080ed033e2224109835b0379005e02b80a9114202ac46b80ad11c20254018886111be01241758909127601544e48023116621fc46e8259037e081c01080030d5200cc0f3814a802b01640014005802a08fc0038699008a164c2b2800500b5005605880430866005430584a6802b006401a80e7089a164c2cc8565099e134c15981f90606016a006c0d9016e007c0c1818901de127408f8041002a0cbc0ff81bd043a0074077849d03fe047c1978041037a103c00689090006005c4b9804b0016006a00ec26d0452012c0b5401b80361ad435484270339006e0c781b50852053200bc84701f21efa00ac32f03fe06f402f400b8016093c49486a5091e12ac20f81f90d6a005404686b9091200da00ac007049d002e494804f00ea1234255800300e600544a889c90062015c02a89091276018449c802b0102003407882550232010c0eb800b04e61204115822d010e005c342400b8656032c00e80170d16002c34a4015891a12ac494801b002a00bc4d9811300d2064c0fd804708f6101c202806503f205dc22880711091011e00d84af091a12ac4948003008e0634029807d00f203c40a181f0808f006c197818d08fe000c2578929008e03140a18234808f12bc494804680d3000c089801b002a26cc03987a506e606340c38794808f011c037812511e9014e037841303e900560c68014803b1a240298236802b006c0018929091a0934255801508f6101c20480650126003404581d700ee088a00ac043003601cc0018929091a007400a81090d1208dc03481b9027a01f40cc816880d3000c246804700f2051403282d70656014e38e80530e3d00561bc87a50fc6061400a8065064606a200ec4af0086006c001848d095624a4155841300de0d7400e83790322211403e80b30faa0f2c41e401d895e006c001848d0956104c037892900861a240a7896103ae01fc036886a803724a4246824d09560374034801d0ac20c8c1558413080e022400d85ed02ce082a00dc04300060de40c8801b01661a54186883c8113101c04b80dc80e7000c494848d09561c8c34880730112037403485610826101c00d83790086025e06a8152803712bc06e80030322006c13780d90faa03540a78042811324a403980030e46022404b87a481130de41b9804313661cba039c723000625444e4805700aa242449d80611272020c00785ef0e5e01cc0cf83730112068443d406d84de01f4204806c812f03344b085ee80df011c137806e812703140ca836081170cbc1a04015865e0052044c87710f20aec43a407d92ae01e6063808a80df01bc0c8404f80f21d44393800300fa0dcc1bc804f0e6501f60e9818d02161f8a03cc0090e46074c03e8079123620f4186804280fb000c1b983790e5e013e027804280f3074c0c686cd05c61f8c0f5878d100206ec0e281d50ff101de257826d04d6064405b89870286011a03ac48f138101ce4368871057621ba038c829056220d201bc451006d01be03687b301ea0832036c19b0f3101ae45588bd034608f2034c3230179019e0338069112e069c44d40698346068444e4067912622440d2889480c3272402a834280b707e421989ae80b31aac0678680805f00bc4db4053819e049a014c42508c90086014802080a3058c12589770b4a267c0d781c503b5012e248815b070e0c8c4e2820f02ea0d940b68385076a07740fb402f8132086c1c2802f04a50116219893c8087001c12d403f90fa12a4440403b92a20802019c09b0089000e32f8003006500de48d8181060e0582019c6690cca197c32081f903d2190a013c45103f1000e0138667000600241134027893e006401f8027007619a2001c6570b76010c33080330c8210bc332864303d6000c32e830d08d615fc2b289b103f1000e0728387006e000c1f383bb00cd010e321866500d207e201dc03b042e195400381cc807707e433384330162039c4bb844d035600ec0f0403f8cce006401381070cd1009e33381f907d60064219893d0b26164426788e7004e1144332402f91ee122c1db84fb007e050c064801f005e0d7a01fc36102421034057403b81a2197a01bc16502ba03940f98092806b1d440048240806716ec0a080df0cae197432f8659091601cc3324027848a111c121817e804b00944b9818d087e08a445940258b9e06cc01281ed0bd500964b981ef087e08a446b402185d60abc04d819700d500063f48057042200ec465816f113202fc46383cb05da))) (q (q (ReplayFast.packedGroup 4 0x24e44848057001e020c0cf8027029e1a14340804100d606940098876804f003406e8067002a21a2011c005001a0374005848f06d212b401380a512720014011803e804f00140058385005603ac4064021804200cc358401d8f26001400584a9043e09bc04780d301fd00660068013001a07ec006801903d606a200cc005001a010c008800b0ba603741b4802908d60e942c3855707aa052400180fd108203141a682d5004e0072009c03303f50036002838300160034110892a801b00141c18013001a178c005823b0c29003601780050b060034003802f000a160c0068525009a127421d815a8027004c0028383001602c2009c005005e0024009400580320012017c2d9000a0b6400c40298022043a013c84b03c61f1a011c88701e6227a010c427004500761cf8038801b00f4006401b891e26e2002c00500f5006600280090ea500461868022800b00440028208802300840178010800b011c00c801b0b22239c2c984cf0aca10cc102801d04c60014013802907d626bc13c848308a2073c0ef896d00c60e9409b811d058611cc18d838d073a00e2014c047003200bc1cc4027800a006400d85930aca10cc08589af0de9001600280350032006c2c9856500b6011c00e802704f1001601a8005008e006400d859909a610cc318801d0d71) (ReplayFast.packedGroup 3 0xd541a684a9007605cc4068809012200540788571018e1e6c00280b5001612a4006801b02ee02dc0d68045100e1f6c40a800104ee06c40168171002d005610b80048027004c01b80330ea1004e01086b4801f003c003c00500160e14003400f800a002c1c28003001a0374011800f0056004c00a8005001612a400c87a880270014001800b070a008c007802b04de052400680dd002a004c00e818a802b00140058385001e00ac00680dd002a03ac3d1400f800a000c00583850086008c254800d01ba003c07e8027029e1e4c0098014804f1a0401b8690801f001410f800b0952003406e83850086000c01889511276)) (q (ReplayFast.packedGroup 2 0x443998751004a001c0ec8695029e03ea000c0050026002c007835306aa0e1400680010ba6055406288331082212c3e3809105ea03c400f8177104e09dc00a83ff054e147c29680c110760be40714015800a003c00085d300160e14009815510820244078848f069a031c48b8480800300140058385001e) (ReplayFast.packedGroup 0 0x18009000214a2001c389000300140058369001a0e1400180430002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15201 : (runProg 6 (evenMask 217) (s15201,get4 s15201 0) p15201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h64 h76 h84 h90 h93 h100 h102 h107 h118 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u117 := (R u126 (R u118 (R u102 Z2806 102) 118) 126)
  have u120 := (R u126 (R u118 (R u102 Z2812 102) 118) 126)
  have u114 := (R u126 (R u118 (R u102 Z2815 102) 118) 126)
  have u86 := (R u126 (R u118 (R u102 Z2818 102) 118) 126)
  have good : Claims4 f s15201 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6835 u4 4),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u121 (R u93 Z1279 93) 121),Z2623,(R (R (R Z4304 u26 26) u90 90) u120 120)⟩,⟨⟨(R u71 Z320 71),Z7163,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u65 Z1689 65),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z4905 u26 26) u84 84) u90 90)⟩,⟨Z621,(R u71 Z2021 71),Z3475,(R (R (R Z5321 u26 26) u90 90) u114 114)⟩,⟨Z859,(R u107 Z2269 107),Z3828,Z5837⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6858 u4 4),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R (R Z1441 u76 76) u84 84) u90 90),Z2667,(R (R Z4502 u100 100) u120 120)⟩,⟨⟨(R u7 Z344 7),(R Z7451 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1771,(R (R Z3092 u58 58) u64 64),(R Z5039 u120 120)⟩,⟨(R (R Z702 u94 94) u110 110),(R u57 Z2102 57),Z3645,(R (R (R Z5356 u26 26) u90 90) u100 100)⟩,⟨Z971,(R (R Z2345 u110 110) u125 125),Z3868,(R Z6741 u4 4)⟩⟩,⟨⟨⟨Z87,(R Z6876 u4 4),Z87,Z87⟩,(R u30 (R (R Z1521 u26 26) u29 29) 30),Z2731,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90)⟩,⟨⟨(R u65 Z421 65),(R Z7589 u28 28),(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1844 u4 4),(R (R Z3259 u125 125) u128 128),(R (R (R Z5193 u26 26) u86 86) u90 90)⟩,⟨(R u71 Z746 71),(R (R Z2185 u110 110) u122 122),Z3713,(R (R Z5395 u26 26) u90 90)⟩,⟨(R Z1099 u54 54),(R u107 Z2440 107),(R Z4018 u76 76),(R (R Z6769 u4 4) u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6999 u28 28),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1604,Z2888,(R (R (R Z4794 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z491 u90 90),(R Z7761 u28 28),(R Z491 u90 90),(R Z491 u90 90)⟩,(R u102 Z1963 102),Z3385,(R (R Z5248 u86 86) u100 100)⟩,⟨Z799,(R u107 Z2237 107),Z3763,(R (R (R Z5414 u26 26) u90 90) u117 117)⟩,⟨(R u71 Z1175 71),(R (R Z2503 u110 110) u128 128),(R (R (R Z4192 u26 26) u86 86) u90 90),(R Z6801 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6841 u4 4) u28 28),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1358,Z2643,(R Z4322 u100 100)⟩,⟨⟨(R u71 Z327 71),(R Z7255 u28 28),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u65 Z1698 65),(R u57 Z3031 57),(R (R (R Z4940 u26 26) u90 90) u100 100)⟩,⟨(R u93 Z641 93),Z2035,Z3505,(R (R Z5326 u26 26) u90 90)⟩,⟨(R Z885 u26 26),(R (R Z2294 u76 76) u100 100),Z3833,(R Z6724 u4 4)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6862 u4 4),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),Z2679,Z4582⟩,⟨⟨(R u71 Z365 71),Z7513,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u107 Z1805 107),Z3117,(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100)⟩,⟨(R u7 Z710 7),(R u121 Z2119 121),Z3658,(R (R (R Z5361 u26 26) u90 90) u100 100)⟩,⟨(R (R Z996 u4 4) u28 28),Z2404,Z3882,(R Z6746 u4 4)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6880 u4 4),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1574 u29 29),(R (R Z2743 u54 54) u61 61),(R (R (R Z4772 u76 76) u86 86) u100 100)⟩,⟨⟨(R u65 Z428 65),(R Z7593 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1893 u38 38),Z3321,(R (R (R Z5200 u26 26) u86 86) u90 90)⟩,⟨Z758,(R u107 Z2216 107),Z3735,(R (R (R Z5400 u26 26) u90 90) u120 120)⟩,⟨(R u7 Z1139 7),Z2454,(R (R Z4038 u76 76) u120 120),(R Z6779 u4 4)⟩⟩,⟨⟨⟨Z268,Z7077,Z268,Z268⟩,(R (R Z1631 u28 28) u64 64),(R (R Z2902 u54 54) u64 64),(R (R (R Z4798 u26 26) u76 76) u90 90)⟩,⟨Z514,(R u7 Z1981 7),Z3413,(R (R Z5257 u86 86) u100 100)⟩,⟨(R Z806 u76 76),Z2242,Z3780,Z5486⟩,⟨Z1191,Z2507,(R (R Z4263 u26 26) u90 90),(R (R Z6808 u4 4) u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6845 u4 4) u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1379,Z2648,(R Z4358 u120 120)⟩,⟨⟨(R u71 Z331 71),Z7398,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1712,(R u121 Z3048 121),(R (R (R Z4946 u26 26) u90 90) u114 114)⟩,⟨Z654,(R Z2053 u38 38),Z3534,(R (R Z5345 u26 26) u90 90)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z2316 u46 46) u61 61),Z3858,(R Z6731 u4 4)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6866 u4 4),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u93 Z1490 93),Z2683,Z4666⟩,⟨⟨(R u71 Z369 71),(R Z7527 u28 28),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1820,Z3211,(R (R (R (R Z5082 u26 26) u84 84) u90 90) u114 114)⟩,⟨(R u7 Z719 7),Z2136,Z3689,(R (R (R Z5378 u26 26) u90 90) u117 117)⟩,⟨(R (R Z1072 u86 86) u117 117),(R u107 Z2428 107),(R Z3895 u76 76),(R Z6751 u4 4)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6942,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u93 Z1583 93),Z2827,(R (R Z4783 u76 76) u86 86)⟩,⟨⟨(R Z461 u26 26),Z7625,(R Z461 u26 26),(R Z461 u26 26)⟩,(R Z1923 u117 117),Z3328,(R (R (R (R Z5205 u26 26) u86 86) u90 90) u120 120)⟩,⟨Z774,(R u107 Z2221 107),Z3750,(R (R (R (R Z5405 u26 26) u90 90) u114 114) u120 120)⟩,⟨(R u7 Z1148 7),(R (R Z2477 u46 46) u64 64),(R (R (R Z4125 u26 26) u84 84) u90 90),(R Z6786 u4 4)⟩⟩,⟨⟨⟨(R u102 Z288 102),Z7091,(R u102 Z288 102),(R u102 Z288 102)⟩,(R (R Z1655 u94 94) u128 128),(R u57 Z2945 57),(R (R Z4842 u76 76) u100 100)⟩,⟨(R Z540 u76 76),(R u7 Z1990 7),Z3425,(R Z5291 u86 86)⟩,⟨(R u1 Z814 1),Z2256,Z3803,(R Z5665 u100 100)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R u121 Z2547 121),(R (R Z4286 u26 26) u90 90),(R Z6814 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6851 u4 4),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1391,Z2656,(R Z4485 u100 100)⟩,⟨⟨(R u7 Z337 7),(R Z7413 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1734 u38 38),(R u121 (R u107 Z3058 107) 121),(R (R Z4951 u26 26) u90 90)⟩,⟨Z680,(R (R Z2081 u100 100) u120 120),Z3619,(R (R Z5350 u26 26) u90 90)⟩,⟨Z926,Z2334,Z3862,(R Z6737 u4 4)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6870 u4 4),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R Z2713 u100 100) u114 114) u120 120),(R Z4722 u120 120)⟩,⟨⟨(R u1 Z392 1),(R Z7568 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1826,(R (R Z3235 u61 61) u64 64),(R (R (R Z5087 u26 26) u84 84) u90 90)⟩,⟨(R u71 Z736 71),(R (R Z2161 u46 46) u58 58),Z3696,(R (R Z5390 u26 26) u90 90)⟩,⟨(R u30 Z1081 30),Z2435,(R (R (R Z3986 u26 26) u76 76) u90 90),(R Z6757 u4 4)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6965,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u93 Z1590 93),Z2869,(R (R (R Z4789 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z7708,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R u118 (R u102 Z1956 102) 118),Z3375,(R (R Z5235 u86 86) u100 100)⟩,⟨Z782,(R u107 Z2228 107),Z3758,(R (R Z5410 u26 26) u90 90)⟩,⟨(R u71 Z1165 71),Z2487,(R Z4150 u84 84),(R Z6794 u4 4)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z7103,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u1 Z1666 1),(R u121 Z2957 121),(R (R Z4883 u76 76) u114 114)⟩,⟨Z559,(R u71 Z2007 71),Z3446,(R (R (R Z5315 u26 26) u90 90) u100 100)⟩,⟨(R u65 Z843 65),Z2260,Z3809,(R (R Z5703 u100 100) u117 117)⟩,⟨(R u57 Z1250 57),(R (R Z2582 u54 54) u58 58),(R (R (R Z4299 u26 26) u90 90) u117 117),(R Z6825 u4 4)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6837 u4 4),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u121 (R u93 Z1280 93) 121),Z2632,(R (R Z4306 u26 26) u90 90)⟩,⟨⟨(R u71 Z321 71),Z7204,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u65 Z1692 65),(R u57 Z3019 57),(R (R Z4915 u84 84) u114 114)⟩,⟨(R u93 Z628 93),(R u71 Z2022 71),Z3489,(R (R (R Z5323 u26 26) u90 90) u117 117)⟩,⟨Z868,(R u107 Z2271 107),Z3829,(R Z5842 u114 114)⟩⟩,⟨⟨⟨Z35,(R Z6859 u4 4),Z35,Z35⟩,(R (R Z1443 u76 76) u90 90),Z2668,(R Z4510 u100 100)⟩,⟨⟨(R u71 Z361 71),Z7490,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1787 u43 43),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R (R Z5057 u26 26) u84 84) u86 86) u90 90)⟩,⟨(R (R Z703 u94 94) u110 110),(R u121 (R u107 Z2112 107) 121),Z3647,(R (R (R (R Z5357 u26 26) u90 90) u100 100) u114 114)⟩,⟨Z974,(R (R Z2346 u110 110) u125 125),Z3875,(R Z6743 u4 4)⟩⟩,⟨⟨⟨Z88,(R Z6877 u4 4),Z88,Z88⟩,Z1553,Z2738,(R (R (R (R Z4768 u26 26) u76 76) u86 86) u90 90)⟩,⟨⟨(R u65 Z422 65),(R Z7590 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1871,(R (R Z3260 u125 125) u128 128),(R (R (R Z5195 u26 26) u86 86) u90 90)⟩,⟨(R u71 Z748 71),(R Z2186 u122 122),Z3715,(R (R Z5396 u26 26) u90 90)⟩,⟨(R u7 Z1132 7),Z2441,(R Z4022 u76 76),(R Z6771 u4 4)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z7012,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1606,Z2897,(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z7764 u28 28),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,(R u118 (R u102 Z1966 102) 118),Z3386,(R (R Z5250 u86 86) u100 100)⟩,⟨Z800,(R u107 Z2238 107),Z3775,(R (R (R Z5415 u26 26) u90 90) u120 120)⟩,⟨Z1182,(R (R Z2504 u110 110) u128 128),(R (R Z4232 u86 86) u114 114),(R Z6802 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6842 u4 4) u28 28),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1361,Z2644,Z4330⟩,⟨⟨(R u71 Z328 71),Z7303,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u65 Z1700 65),(R u121 Z3045 121),(R (R Z4942 u26 26) u90 90)⟩,⟨Z647,Z2036,Z3515,(R (R (R Z5340 u26 26) u90 90) u100 100)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z2295,Z3835,(R Z6726 u4 4)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6863 u4 4),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u93 Z1484 93),Z2680,(R Z4650 u114 114)⟩,⟨⟨(R u71 Z366 71),Z7517,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u107 Z1808 107),(R (R Z3118 u122 122) u128 128),(R (R (R Z5078 u26 26) u84 84) u90 90)⟩,⟨(R u7 Z713 7),(R u121 (R u107 Z2121 107) 121),Z3661,(R (R (R Z5362 u26 26) u90 90) u100 100)⟩,⟨Z1023,Z2405,Z3883,(R Z6747 u4 4)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6881 u4 4),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u93 Z1580 93),(R (R Z2744 u54 54) u61 61),(R (R Z4774 u76 76) u86 86)⟩,⟨⟨(R u65 Z431 65),(R Z7594 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1894 u38 38),Z3323,(R (R (R Z5201 u26 26) u86 86) u90 90)⟩,⟨Z765,(R u107 Z2217 107),Z3737,(R (R Z5401 u26 26) u90 90)⟩,⟨(R u7 Z1141 7),Z2463,(R Z4042 u76 76),(R Z6780 u4 4)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z7078,(R Z269 u38 38),(R Z269 u38 38)⟩,Z1637,(R (R Z2904 u54 54) u64 64),(R (R Z4832 u76 76) u114 114)⟩,⟨(R Z515 u43 43),(R u7 Z1984 7),Z3417,(R (R Z5274 u86 86) u120 120)⟩,⟨(R Z807 u76 76),Z2253,Z3782,(R Z5505 u117 117)⟩,⟨Z1195,(R u57 Z2512 57),(R (R (R Z4266 u26 26) u90 90) u100 100),(R Z6810 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6846 u4 4) u28 28),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1381,Z2649,(R Z4422 u100 100)⟩,⟨⟨(R u71 Z333 71),Z7400,(R u71 Z333 71),(R u71 Z333 71)⟩,Z1720,(R u121 Z3055 121),(R (R (R Z4948 u26 26) u90 90) u117 117)⟩,⟨Z657,(R Z2054 u38 38),Z3603,(R (R (R Z5346 u26 26) u90 90) u114 114)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R (R Z2318 u46 46) u61 61),Z3859,(R Z6733 u4 4)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6867 u4 4),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R u93 Z1495 93) u94 94) u125 125),Z2684,Z4670⟩,⟨⟨(R u71 Z370 71),(R Z7529 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1821,(R (R Z3232 u61 61) u64 64),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117)⟩,⟨(R u7 Z722 7),Z2151,Z3690,(R (R (R Z5379 u26 26) u90 90) u120 120)⟩,⟨Z1077,Z2430,Z3915,(R Z6753 u4 4)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z6948,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1586,Z2833,(R (R (R Z4784 u26 26) u76 76) u90 90)⟩,⟨⟨Z462,Z7639,Z462,Z462⟩,(R u102 Z1951 102),Z3335,(R (R (R Z5206 u26 26) u86 86) u90 90)⟩,⟨Z776,(R u107 Z2222 107),Z3753,(R (R (R Z5406 u26 26) u90 90) u114 114)⟩,⟨(R u7 Z1149 7),(R (R Z2478 u46 46) u64 64),(R (R (R Z4126 u26 26) u84 84) u90 90),(R Z6788 u4 4)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z7097 u28 28),(R u102 Z291 102),(R u102 Z291 102)⟩,(R (R Z1656 u94 94) u128 128),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z4843 u76 76) u100 100) u114 114)⟩,⟨Z547,(R u7 Z1992 7),Z3427,(R Z5297 u86 86)⟩,⟨(R u1 Z817 1),Z2257,Z3805,(R (R Z5684 u100 100) u120 120)⟩,⟨(R (R Z1233 u84 84) u120 120),(R u121 Z2548 121),(R (R (R Z4291 u26 26) u90 90) u114 114),(R Z6816 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6852 u4 4),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1392,Z2659,(R Z4486 u100 100)⟩,⟨⟨(R u7 Z338 7),Z7421,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u102 Z1743 102),(R u121 Z3059 121),(R Z4985 u114 114)⟩,⟨Z683,Z2083,Z3620,(R (R Z5351 u26 26) u90 90)⟩,⟨Z938,Z2336,Z3863,(R (R Z6738 u4 4) u28 28)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6872 u4 4),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u62 (R u30 Z1515 30) 62),(R (R (R (R Z2715 u84 84) u100 100) u114 114) u120 120),(R (R (R Z4735 u26 26) u76 76) u90 90)⟩,⟨⟨(R u1 Z398 1),(R Z7578 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1829,Z3256,(R (R Z5121 u84 84) u114 114)⟩,⟨(R u71 Z739 71),(R (R Z2162 u46 46) u58 58),Z3707,(R (R (R Z5391 u26 26) u90 90) u114 114)⟩,⟨Z1082,Z2437,(R (R (R Z3988 u26 26) u76 76) u90 90),(R Z6759 u4 4)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6978,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u93 Z1592 93),(R (R Z2875 u117 117) u120 120),(R (R (R Z4791 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z488 u76 76),Z7725,(R Z488 u76 76),(R Z488 u76 76)⟩,(R u102 Z1957 102),Z3376,(R Z5237 u86 86)⟩,⟨Z788,(R u107 Z2230 107),Z3759,(R (R Z5411 u26 26) u90 90)⟩,⟨(R u71 Z1167 71),Z2489,(R (R Z4166 u84 84) u114 114),(R (R Z6796 u4 4) u28 28)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z7124,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u1 Z1672 1),(R u121 Z2961 121),(R (R Z4886 u76 76) u120 120)⟩,⟨(R (R Z572 u4 4) u28 28),(R u71 Z2010 71),Z3469,(R (R Z5317 u26 26) u90 90)⟩,⟨(R u65 Z849 65),Z2261,Z3823,(R (R Z5705 u100 100) u120 120)⟩,⟨(R u57 Z1251 57),(R (R Z2585 u54 54) u58 58),(R (R (R Z4300 u26 26) u90 90) u117 117),(R Z6831 u4 4)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z6839 u4 4) u28 28),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1341,Z2640,(R (R Z4308 u26 26) u90 90)⟩,⟨⟨(R u71 Z322 71),(R Z7217 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u65 Z1694 65),(R u57 Z3020 57),(R (R (R Z4921 u26 26) u86 86) u90 90)⟩,⟨(R u93 Z631 93),(R u71 Z2023 71),Z3500,(R (R (R Z5324 u26 26) u90 90) u120 120)⟩,⟨Z877,(R u107 Z2274 107),Z3830,(R (R Z6721 u4 4) u28 28)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6860 u4 4),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R Z1444 u76 76) u84 84) u90 90),Z2677,Z4562⟩,⟨⟨(R u71 Z362 71),(R Z7491 u28 28),(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1790 u43 43),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z5073 u26 26) u84 84) u90 90)⟩,⟨(R (R Z704 u94 94) u110 110),(R u121 Z2115 121),Z3651,(R (R (R (R Z5359 u26 26) u90 90) u100 100) u117 117)⟩,⟨Z977,Z2401,Z3880,(R Z6744 u4 4)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6878 u4 4),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1560,(R (R Z2740 u54 54) u61 61),(R (R Z4769 u76 76) u86 86)⟩,⟨⟨(R u65 Z424 65),(R Z7591 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1885,(R Z3263 u125 125),(R (R (R (R Z5196 u26 26) u86 86) u90 90) u100 100)⟩,⟨(R u71 Z749 71),(R (R Z2187 u110 110) u122 122),Z3727,(R (R (R Z5397 u26 26) u90 90) u114 114)⟩,⟨(R u7 Z1135 7),(R u107 Z2444 107),(R (R Z4026 u76 76) u114 114),(R Z6772 u4 4)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z7029,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u30 Z1608 30),(R (R Z2899 u54 54) u64 64),(R (R (R (R Z4796 u26 26) u76 76) u90 90) u120 120)⟩,⟨⟨Z496,Z7808,Z496,Z496⟩,(R u118 (R u102 Z1969 102) 118),Z3388,(R (R (R Z5254 u86 86) u100 100) u117 117)⟩,⟨Z804,(R u107 Z2239 107),Z3776,(R (R (R Z5416 u26 26) u90 90) u120 120)⟩,⟨Z1184,(R Z2505 u128 128),(R (R Z4254 u26 26) u90 90),(R Z6804 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6843 u4 4) u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1372,Z2645,Z4342⟩,⟨⟨(R u71 Z329 71),Z7309,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u65 Z1701 65),(R u121 Z3046 121),(R (R Z4944 u26 26) u90 90)⟩,⟨Z652,Z2047,Z3522,(R (R Z5342 u26 26) u90 90)⟩,⟨(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),Z2306,Z3837,(R Z6727 u4 4)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6864 u4 4),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u93 Z1485 93),Z2681,Z4654⟩,⟨⟨(R u71 Z367 71),Z7518,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1814 u100 100),(R (R Z3119 u122 122) u128 128),(R (R (R Z5080 u26 26) u84 84) u90 90)⟩,⟨(R u7 Z714 7),(R u121 (R u107 Z2123 107) 121),Z3663,(R (R Z5375 u26 26) u90 90)⟩,⟨(R Z1044 u29 29),(R Z2423 u43 43),Z3884,(R Z6749 u4 4)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6897,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u93 Z1581 93),Z2825,(R (R (R Z4780 u76 76) u86 86) u117 117)⟩,⟨⟨Z440,(R Z7595 u28 28),Z440,Z440⟩,(R u102 Z1899 102),Z3325,(R (R (R (R Z5202 u26 26) u86 86) u90 90) u114 114)⟩,⟨Z770,(R u107 Z2219 107),Z3738,(R (R Z5402 u26 26) u90 90)⟩,⟨(R u7 Z1143 7),Z2472,(R (R Z4058 u26 26) u90 90),(R (R Z6783 u4 4) u28 28)⟩⟩,⟨⟨⟨(R Z270 u38 38),Z7087,(R Z270 u38 38),(R Z270 u38 38)⟩,Z1638,(R u57 Z2939 57),(R (R Z4835 u76 76) u120 120)⟩,⟨(R Z519 u43 43),(R u7 Z1986 7),Z3422,(R Z5276 u86 86)⟩,⟨(R Z809 u76 76),Z2254,Z3783,(R Z5632 u114 114)⟩,⟨Z1200,(R u57 Z2515 57),(R (R (R Z4268 u26 26) u90 90) u100 100),(R Z6811 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6847 u4 4) u28 28),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1388,Z2651,(R Z4448 u114 114)⟩,⟨⟨Z334,Z7409,Z334,Z334⟩,Z1726,(R u121 (R u107 Z3056 107) 121),(R (R (R Z4949 u26 26) u90 90) u120 120)⟩,⟨Z663,(R u102 Z2058 102),Z3610,(R (R (R Z5348 u26 26) u90 90) u117 117)⟩,⟨(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),(R (R Z2319 u46 46) u61 61),Z3860,(R Z6734 u4 4)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6868 u4 4),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R u93 Z1496 93) u94 94) u125 125),Z2685,(R Z4674 u114 114)⟩,⟨⟨Z387,Z7542,Z387,Z387⟩,Z1823,(R (R Z3233 u61 61) u64 64),(R (R (R (R Z5085 u26 26) u84 84) u90 90) u120 120)⟩,⟨(R u7 Z723 7),(R (R Z2157 u46 46) u58 58),Z3691,(R (R Z5380 u26 26) u90 90)⟩,⟨(R u30 Z1078 30),(R u107 Z2432 107),(R Z3927 u100 100),(R (R Z6754 u4 4) u28 28)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z6955,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,Z1588,Z2840,(R (R (R Z4786 u26 26) u76 76) u90 90)⟩,⟨⟨Z473,(R Z7648 u28 28),Z473,Z473⟩,(R u118 (R u102 Z1953 102) 118),Z3372,(R (R (R Z5207 u26 26) u86 86) u90 90)⟩,⟨Z777,(R u107 Z2224 107),Z3756,(R (R (R Z5407 u26 26) u90 90) u114 114)⟩,⟨(R u71 Z1158 71),(R (R Z2480 u46 46) u64 64),(R (R (R Z4127 u26 26) u84 84) u90 90),(R Z6789 u4 4)⟩⟩,⟨⟨⟨(R Z294 u86 86),Z7099,(R Z294 u86 86),(R Z294 u86 86)⟩,(R (R Z1658 u94 94) u128 128),(R u121 Z2955 121),(R (R (R Z4845 u76 76) u100 100) u117 117)⟩,⟨Z550,(R u7 Z1995 7),Z3430,(R (R (R Z5307 u86 86) u117 117) u120 120)⟩,⟨(R u1 Z828 1),Z2258,Z3806,(R Z5685 u100 100)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R Z2556 u114 114) u117 117),(R (R (R Z4297 u26 26) u90 90) u117 117),(R (R Z6819 u4 4) u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6856 u4 4),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1393,Z2665,(R (R Z4490 u100 100) u114 114)⟩,⟨⟨(R u7 Z342 7),Z7442,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u102 Z1756 102),(R u121 (R u107 Z3060 107) 121),(R Z4988 u120 120)⟩,⟨Z689,(R u57 Z2089 57),Z3641,(R (R (R Z5353 u26 26) u90 90) u100 100)⟩,⟨Z940,(R (R Z2342 u110 110) u125 125),Z3864,(R Z6739 u4 4)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6874 u4 4),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u62 (R u30 Z1516 30) 62),(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R Z4745 u76 76) u114 114)⟩,⟨⟨(R u65 Z415 65),Z7583,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1830,Z3257,(R (R Z5130 u84 84) u100 100)⟩,⟨(R u71 Z740 71),Z2177,Z3708,(R (R (R Z5393 u26 26) u90 90) u117 117)⟩,⟨(R u30 Z1087 30),(R u107 Z2438 107),(R (R Z4002 u76 76) u100 100),(R Z6760 u4 4)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6988,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u93 Z1594 93),(R Z2876 u120 120),(R (R (R Z4792 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z7746 u28 28),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R u118 (R u102 Z1960 102) 118),Z3380,(R Z5239 u86 86)⟩,⟨Z794,(R u107 Z2233 107),Z3760,(R (R (R (R Z5412 u26 26) u90 90) u117 117) u120 120)⟩,⟨(R u71 Z1169 71),Z2498,(R (R (R Z4189 u26 26) u86 86) u90 90),(R Z6798 u4 4)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z7132 u28 28),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u1 Z1674 1),(R u121 Z2962 121),(R (R Z4893 u76 76) u114 114)⟩,⟨Z599,(R u71 Z2013 71),Z3471,(R (R Z5319 u26 26) u90 90)⟩,⟨(R u65 Z854 65),Z2262,Z3826,(R Z5707 u100 100)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z2586 u54 54) u58 58),(R (R (R Z4302 u26 26) u90 90) u120 120),(R Z6832 u4 4)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6840 u4 4) u28 28),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1355,Z2642,(R (R Z4310 u26 26) u90 90)⟩,⟨⟨(R u71 Z324 71),(R Z7252 u28 28),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u65 Z1695 65),(R u57 Z3022 57),(R (R Z4939 u26 26) u90 90)⟩,⟨(R u93 Z635 93),Z2030,Z3501,(R (R Z5325 u26 26) u90 90)⟩,⟨Z880,Z2280,Z3831,(R Z6723 u4 4)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6861 u4 4),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1445 u76 76) u84 84),Z2678,Z4570⟩,⟨⟨(R u71 Z363 71),Z7508,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1791 u43 43),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z5075 u26 26) u84 84) u90 90)⟩,⟨(R u7 Z707 7),(R u121 Z2117 121),Z3656,(R (R (R (R Z5360 u26 26) u90 90) u100 100) u120 120)⟩,⟨Z983,Z2403,Z3881,(R Z6745 u4 4)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6879 u4 4),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1571,(R (R Z2741 u54 54) u61 61),(R (R Z4771 u76 76) u86 86)⟩,⟨⟨(R u65 Z427 65),(R Z7592 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1888,Z3319,(R (R (R Z5198 u26 26) u86 86) u90 90)⟩,⟨(R u71 Z751 71),(R (R Z2188 u110 110) u122 122),Z3733,(R (R (R Z5399 u26 26) u90 90) u117 117)⟩,⟨(R u7 Z1137 7),Z2451,(R Z4030 u76 76),(R Z6777 u4 4)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z7064,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1614,(R (R Z2900 u54 54) u64 64),(R (R (R Z4797 u26 26) u76 76) u90 90)⟩,⟨Z499,(R (R u102 Z1972 102) u110 110),Z3390,(R (R Z5256 u86 86) u100 100)⟩,⟨(R Z805 u76 76),(R u107 Z2240 107),Z3778,(R (R Z5417 u26 26) u90 90)⟩,⟨Z1189,(R (R Z2506 u110 110) u128 128),(R (R Z4261 u26 26) u90 90),(R Z6806 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6844 u4 4) u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1373,Z2647,(R Z4346 u114 114)⟩,⟨⟨(R u71 Z330 71),(R Z7322 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u65 Z1704 65),(R u121 (R u107 Z3047 107) 121),(R (R Z4945 u26 26) u90 90)⟩,⟨Z653,(R Z2052 u38 38),Z3524,(R (R Z5344 u26 26) u90 90)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),Z2310,Z3854,(R Z6729 u4 4)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6865 u4 4),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u93 Z1487 93),Z2682,(R Z4662 u120 120)⟩,⟨⟨(R u71 Z368 71),Z7521,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1819,(R (R Z3120 u122 122) u128 128),(R (R (R Z5081 u26 26) u84 84) u90 90)⟩,⟨(R u7 Z716 7),(R u121 (R u107 Z2125 107) 121),Z3670,(R (R (R Z5376 u26 26) u90 90) u114 114)⟩,⟨(R u93 Z1060 93),(R Z2426 u43 43),Z3885,(R Z6750 u4 4)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6928,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u93 Z1582 93),Z2826,(R (R (R Z4781 u76 76) u86 86) u120 120)⟩,⟨⟨Z453,(R Z7596 u28 28),Z453,Z453⟩,(R u102 Z1902 102),Z3326,(R (R (R (R Z5204 u26 26) u86 86) u90 90) u117 117)⟩,⟨Z771,(R u107 Z2220 107),Z3739,(R (R (R (R Z5404 u26 26) u90 90) u114 114) u117 117)⟩,⟨(R u7 Z1146 7),(R (R Z2475 u46 46) u64 64),(R (R Z4122 u84 84) u86 86),(R Z6785 u4 4)⟩⟩,⟨⟨⟨(R Z271 u38 38),Z7090,(R Z271 u38 38),(R Z271 u38 38)⟩,Z1649,(R u57 Z2940 57),(R (R Z4839 u76 76) u100 100)⟩,⟨(R u107 Z535 107),(R u7 Z1987 7),Z3424,(R (R Z5289 u86 86) u120 120)⟩,⟨(R Z810 u76 76),Z2255,Z3801,(R Z5635 u120 120)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R u57 Z2516 57),(R (R Z4274 u26 26) u90 90),(R Z6813 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6849 u4 4),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1389,Z2655,(R Z4474 u100 100)⟩,⟨⟨(R u7 Z336 7),Z7412,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1732,(R u121 Z3057 121),(R (R Z4950 u26 26) u90 90)⟩,⟨Z679,(R u102 Z2071 102),Z3613,(R (R (R Z5349 u26 26) u90 90) u120 120)⟩,⟨Z919,(R (R Z2320 u46 46) u61 61),Z3861,(R Z6735 u4 4)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6869 u4 4),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),Z2686,Z4702⟩,⟨⟨(R u1 Z389 1),Z7559,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1824,(R (R Z3234 u61 61) u64 64),(R (R (R Z5086 u26 26) u84 84) u90 90)⟩,⟨(R u7 Z725 7),(R (R Z2159 u46 46) u58 58),Z3692,(R (R Z5381 u26 26) u90 90)⟩,⟨Z1079,(R u107 Z2433 107),Z3947,(R Z6756 u4 4)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z6961 u28 28),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,Z1589,Z2868,(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100)⟩,⟨⟨Z484,(R Z7695 u28 28),Z484,Z484⟩,(R u102 Z1954 102),Z3373,(R Z5212 u86 86)⟩,⟨Z780,(R u107 Z2226 107),Z3757,(R (R (R Z5409 u26 26) u90 90) u120 120)⟩,⟨(R u71 Z1163 71),Z2485,(R (R Z4142 u84 84) u100 100),(R Z6791 u4 4)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z7102,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u1 Z1663 1),(R u121 Z2956 121),(R Z4861 u76 76)⟩,⟨Z553,(R u7 Z1996 7),Z3439,(R (R Z5314 u26 26) u90 90)⟩,⟨(R u65 Z840 65),Z2259,Z3808,(R Z5686 u100 100)⟩,⟨Z1235,(R (R Z2581 u54 54) u58 58),(R (R (R Z4298 u26 26) u90 90) u117 117),(R Z6822 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6857 u4 4),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1427,Z2666,(R Z4494 u100 100)⟩,⟨⟨(R u7 Z343 7),(R Z7448 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1762 u100 100) u114 114),Z3071,(R Z5036 u114 114)⟩,⟨(R (R Z701 u94 94) u110 110),(R u57 Z2100 57),Z3644,(R (R (R Z5355 u26 26) u90 90) u100 100)⟩,⟨(R Z964 u84 84),(R (R Z2344 u110 110) u125 125),Z3866,(R Z6740 u4 4)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6875 u4 4),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u62 (R u30 Z1520 30) 62),(R (R (R (R Z2718 u84 84) u100 100) u114 114) u120 120),(R (R Z4748 u76 76) u120 120)⟩,⟨⟨(R u65 Z418 65),(R Z7588 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1835,(R (R Z3258 u125 125) u128 128),(R (R Z5136 u84 84) u100 100)⟩,⟨(R u71 Z742 71),(R (R Z2183 u110 110) u122 122),Z3710,(R (R (R Z5394 u26 26) u90 90) u120 120)⟩,⟨Z1088,(R u107 Z2439 107),(R Z4010 u76 76),(R Z6762 u4 4)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6997 u28 28),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u93 Z1595 93),(R Z2877 u117 117),(R (R (R (R Z4793 u26 26) u76 76) u90 90) u114 114)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z7752 u28 28),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R u118 (R u102 Z1962 102) 118),Z3382,(R (R Z5244 u86 86) u120 120)⟩,⟨Z798,(R u107 Z2236 107),Z3762,(R (R (R Z5413 u26 26) u90 90) u117 117)⟩,⟨(R u71 Z1171 71),(R (R Z2501 u110 110) u128 128),(R (R (R Z4191 u26 26) u86 86) u90 90),(R Z6799 u4 4)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z7135 u28 28),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u1 Z1675 1),(R u121 Z2963 121),(R (R Z4899 u76 76) u117 117)⟩,⟨(R Z620 u29 29),(R u71 Z2016 71),Z3472,(R (R Z5320 u26 26) u90 90)⟩,⟨(R u65 Z856 65),(R Z2264 u43 43),Z3827,(R Z5835 u120 120)⟩,⟨(R u121 Z1277 121),Z2613,(R (R (R Z4303 u26 26) u90 90) u120 120),(R Z6834 u4 4)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15201 ok15201)
