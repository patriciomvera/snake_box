import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s38576 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 57349) (lf 57349)) (node (lf 11476983971) (lf 105563585773596) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 16643981364) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 8486529217773582450784) (lf 16577781959) (lf 16577781959))) (node (node (lf 79174032212100) (lf 3408241) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288703013) (lf 981879282806915112) (lf 3288703013) (lf 3288703013)) (node (lf 6107619411) (lf 116560447045686) (lf 6107619411) (lf 6107619411)) (node (lf 140203907735783) (lf 134702523777060) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1543675923) (lf 1026915279751708683) (lf 1543675923) (lf 1543675923)) (node (lf 3691405331) (lf 981879282806980652) (lf 3691405331) (lf 3691405331)) (node (lf 1549291054346977364) (lf 1026926274868248640) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16712130791) (lf 828743704692031500) (lf 16712130791) (lf 16712130791))) (node (node (lf 10404098780955983101962) (lf 1144031961552699403) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 140200686117047) (lf 8486466138791496826924) (lf 140200686117047) (lf 140200686117047)) (node (lf 122610245099679) (lf 123159932829786) (lf 122610245099679) (lf 122610245099679)) (node (lf 3260687) (lf 7453277330577507614758) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 55528894275589) (lf 123155772080156) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535388921925) (lf 1035944469373550644) (lf 44535388921925) (lf 44535388921925)) (node (lf 16644882660) (lf 1103464381204840456) (lf 16644882660) (lf 16644882660))) (node (node (lf 95118293082253) (lf 3506553) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 128649974415400) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 8043735279319965663286) (lf 46734814781461) (lf 46734814781461)) (node (lf 1974385) (lf 1103512761730449446) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 117656804573236) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503480342) (lf 8486322023603420708908) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232909840411) (lf 8855401031261475225664) (lf 52232909840411) (lf 52232909840411)) (node (lf 1121531563521802424) (lf 7453223273088327909388) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10537361549) (lf 10469310492) (lf 10537361549) (lf 10537361549)) (node (lf 12953575601) (lf 9371954890327439704108) (lf 12953575601) (lf 12953575601)) (node (lf 193520556769360) (lf 131956831289446) (lf 193520556769360) (lf 193520556769360)) (node (lf 3244315) (lf 909834889216999492) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483101701) (lf 3211615) (lf 2483101701) (lf 2483101701)) (node (lf 100617059360931) (lf 8265096193911231774748) (lf 100617059360931) (lf 100617059360931)) (node (lf 6375989319) (lf 1053962166686400564) (lf 6375989319) (lf 6375989319)) (node (lf 131407411962059) (lf 1103489670241091596) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187975) (lf 819740897712504843) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 16643981352) (lf 12819226795) (lf 12819226795)) (node (lf 9003002018649834291348) (lf 8486484158687564480566) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974947) (lf 1103492972534120516) (lf 974947) (lf 974947))) (node (node (lf 47832446984211) (lf 981890277923356683) (lf 47832446984211) (lf 47832446984211)) (node (lf 136902151184567) (lf 11543347244) (lf 136902151184567) (lf 136902151184567)) (node (lf 999920078253867162) (lf 9150611986836148224064) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 140204243140798) (lf 972878684514615316) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1564831) (lf 8412490002516081475612) (lf 1564831) (lf 1564831)) (node (lf 14161633475) (lf 12214255668) (lf 14161633475) (lf 14161633475)) (node (lf 15772459235) (lf 8043744303011894837332) (lf 15772459235) (lf 15772459235)) (node (lf 3178801) (lf 8191327260602071187536) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221798021) (lf 3359079) (lf 13221798021) (lf 13221798021)) (node (lf 11745468587) (lf 8634103132980131954716) (lf 11745468587) (lf 11745468587)) (node (lf 62128917192721) (lf 1117019159478976564) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826572574827) (lf 1103496267847827476) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3288473613) (lf 117656804573224) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783085) (lf 1080983764853276712) (lf 106114751783085) (lf 106114751783085)) (node (lf 122609976631495) (lf 9372062982216054931510) (lf 122609976631495) (lf 122609976631495)) (node (lf 1728691) (lf 828752500516749320) (lf 1728691) (lf 1728691))) (node (node (lf 12416376981) (lf 16107044875) (lf 12416376981) (lf 12416376981)) (node (lf 434221) (lf 1053936877918847020) (lf 434221) (lf 434221)) (node (lf 69825498701903) (lf 17046683724) (lf 69825498701903) (lf 69825498701903)) (node (lf 3547567) (lf 7231916400593078714404) (lf 3547567) (lf 3547567))) (node (node (lf 12953297041) (lf 1053928081825628188) (lf 12953297041) (lf 12953297041)) (node (lf 1026937276495052932) (lf 1008911876090232884) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369789605) (lf 8486484176279750525014) (lf 15369789605) (lf 15369789605)) (lf 3309887)))) (node (node (node (node (lf 548869) (lf 3375437) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 8043645193033766928412) (lf 15235113123) (lf 15235113123)) (node (lf 58829979607107) (lf 119852807847988) (lf 58829979607107) (lf 58829979607107)) (node (lf 127008828350631) (lf 9371981942711529554020) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 614411) (lf 3506545) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 1080958476085461032) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698586323) (lf 126456051843126) (lf 14698586323) (lf 14698586323)) (node (lf 131407411994831) (lf 1103492970386636836) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5570224147) (lf 1116987274648551468) (lf 5570224147) (lf 5570224147)) (node (lf 12282388627) (lf 1053936877918650412) (lf 12282388627) (lf 12282388627)) (node (lf 136903762043093) (lf 1144019866924712000) (lf 136903762043093) (lf 136903762043093)) (node (lf 17114783959) (lf 7453151215494289850380) (lf 17114783959) (lf 17114783959))) (node (node (lf 10537361555) (lf 1117012562409111563) (lf 10537361555) (lf 10537361555)) (node (lf 12819292319) (lf 8265123224305089069100) (lf 12819292319) (lf 12819292319)) (node (lf 140202699579551) (lf 136354072559706) (lf 140202699579551) (lf 140202699579551)) (node (lf 3195157) (lf 891813892429758502) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 94569074278532) (lf 131951865233436) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495239061920104516) (lf 1144030862041055284) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 61030076801099) (lf 1103490769484300296) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 774704907479523466) (lf 3416479) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7449485359) (lf 12885426216) (lf 7449485359) (lf 7449485359)) (node (lf 12544182333624451366932) (lf 8634031089679745056822) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1657386792661942320) (lf 1103512761998884906) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10182836931262867980292) (lf 123154362794036) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101717107859607) (lf 9371765739143089799212) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224209946) (lf 8486484164185122619456) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 16376496348) (lf 882806691430170636) (lf 16376496348) (lf 16376496348))) (node (node (lf 14832345229) (lf 1008892084880736284) (lf 14832345229) (lf 14832345229)) (node (lf 4765294659) (lf 9371972904725949218860) (lf 4765294659) (lf 4765294659)) (node (lf 15101321425) (lf 136355146301546) (lf 15101321425) (lf 15101321425)) (node (lf 3309861) (lf 972886383511928902) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3342687) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583015338118) (lf 9371900838335818137628) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448519) (lf 1026943867054456884) (lf 14027448519) (lf 14027448519)) (node (lf 1071986469458690218) (lf 1103500665357533196) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1302667) (lf 85767007469579) (lf 1302667) (lf 1302667)) (node (lf 16040583343) (lf 128649974612008) (lf 16040583343) (lf 16040583343)) (node (lf 48934106488855) (lf 9371927874227233570870) (lf 48934106488855) (lf 48934106488855)) (node (lf 811059) (lf 1103496271203270726) (lf 811059) (lf 811059))) (node (node (lf 10256777044239291965446) (lf 1026926277485690944) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12819259563) (lf 123156845821996) (lf 12819259563) (lf 12819259563)) (node (lf 15101305051) (lf 9150639008433912496192) (lf 15101305051) (lf 15101305051)) (node (lf 3187075) (lf 828747003898052630) (lf 3187075) (lf 3187075))) (node (node (lf 14966579355) (lf 9150359765465805717532) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021443) (lf 981884780365135924) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007363) (lf 8265123246295321624660) (lf 15504007363) (lf 15504007363)) (lf 3309875))) (node (node (node (lf 319495) (lf 3359083) (lf 319495) (lf 319495)) (node (lf 15772000427) (lf 8855473069064303984668) (lf 15772000427) (lf 15772000427)) (node (lf 12396716473473078771728) (lf 1144042956669141044) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 69826572574799) (lf 134702523662358) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5436219409) (lf 126453166161960) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607917) (lf 1080987063388209192) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804116066455) (lf 119859653066816) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007253) (lf 7969741112153366380552) (lf 2007253) (lf 2007253))) (node (node (lf 1777815) (lf 125351037075467) (lf 1777815) (lf 1777815)) (node (lf 69823350956087) (lf 7896161321232462676012) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364418591) (lf 125358553464916) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227913) (lf 909828290805055524) (lf 3227913) (lf 3227913))) (node (node (lf 1843345) (lf 7084369465202851627036) (lf 1843345) (lf 1843345)) (node (lf 12027664488512300269574) (lf 1080969471201902644) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9003074083391570215076) (lf 8486511197877514797142) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178821)))) (node (node (node (node (lf 548875) (lf 3490125) (lf 548875) (lf 548875)) (node (lf 55528088969251) (lf 8633941003393546321948) (lf 55528088969251) (lf 55528088969251)) (node (lf 120410416439491) (lf 128649974612020) (lf 120410416439491) (lf 120410416439491)) (node (lf 9076870067985174806694) (lf 9371999958209550696550) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1663115) (lf 3506547) (lf 1663115) (lf 1663115)) (node (lf 130304007577765) (lf 105557411659816) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134467) (lf 954863182198439990) (lf 14430134467) (lf 14430134467)) (node (lf 140203773452495) (lf 1103512761596231716) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12013707411) (lf 105562176487476) (lf 12013707411) (lf 12013707411)) (node (lf 3557072917) (lf 7084369473998944649260) (lf 3557072917) (lf 3557072917)) (node (lf 16711885015) (lf 8412670166292385923136) (lf 16711885015) (lf 16711885015)) (node (lf 16577650871) (lf 8781316788803793485836) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111123) (lf 1117015862219309152) (lf 14698111123) (lf 14698111123)) (node (lf 140200551833775) (lf 8855419034664868462636) (lf 140200551833775) (lf 140200551833775)) (node (lf 9371954918371161129118) (lf 128657893703776) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162391) (lf 999900283486847014) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3277145) (lf 1597579) (lf 1597579)) (node (lf 1026915284114751620) (lf 963856087936237596) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 1035945568885194804) (lf 1695823) (lf 1695823)) (node (lf 1630363545429098570) (lf 1103512759717183496) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 647185) (lf 3441023) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 1144019866924613672) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 8043744286519220420662) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175194321) (lf 134703463465030) (lf 16175194321) (lf 16175194321))) (node (node (lf 14295408787) (lf 100060658843655) (lf 14295408787) (lf 14295408787)) (node (lf 105015642742935) (lf 7896071249239915102252) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510733439179) (lf 9371927879724791709760) (lf 121510733439179) (lf 121510733439179)) (node (lf 1720444884563640382) (lf 999900281742016524) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2080595991) (lf 774704901304713244) (lf 2080595991) (lf 2080595991)) (node (lf 6644359235) (lf 9371981911925203976236) (lf 6644359235) (lf 6644359235)) (node (lf 1859683) (lf 139654620758136) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 1071967774337515594) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663461) (lf 8634040082585348653084) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972619) (lf 1117015860944044084) (lf 14966972619) (lf 14966972619)) (node (lf 16175177963) (lf 1103466581033435156) (lf 16175177963) (lf 16175177963))) (node (node (lf 1433735) (lf 1080949679992307723) (lf 1433735) (lf 1433735)) (node (lf 35737416605737) (lf 981901273039798312) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511405016791359471638) (lf 9371954895824997842998) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007267) (lf 1103512764146368586) (lf 2007267) (lf 2007267))) (node (node (lf 14429642899) (lf 15033171979) (lf 14429642899) (lf 14429642899)) (node (lf 12752142506) (lf 131952938975276) (lf 12752142506) (lf 12752142506)) (node (lf 15101304989) (lf 9372062987713613070400) (lf 15101304989) (lf 15101304989)) (node (lf 3260675) (lf 828753601236353050) (lf 3260675) (lf 3260675))) (node (node (lf 12953313437) (lf 10469408796) (lf 12953313437) (lf 12953313437)) (node (lf 11953940561512599404548) (lf 1080963973643681844) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876069) (lf 8634085149367948017748) (lf 1876069) (lf 1876069)) (lf 3506485))) (node (node (node (lf 1368199) (lf 3506539) (lf 1368199) (lf 1368199)) (node (lf 8633859947400709554314) (lf 9371999917527620468764) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123159329751184) (lf 105565330604086) (lf 123159329751184) (lf 123159329751184)) (node (lf 110620845065368920025317422) (lf 1103500666028621846) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14026940557) (lf 864785690750451723) (lf 14026940557) (lf 14026940557)) (node (lf 1080969475564880044) (lf 1144042956669141032) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9076770979996205891734) (lf 128655746220096) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147479) (lf 972878683709308936) (lf 8121147479) (lf 8121147479))) (node (node (lf 1777813) (lf 1008922871206674443) (lf 1777813) (lf 1777813)) (node (lf 11732417495893667069982) (lf 8486457131592242069548) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025195735) (lf 136353669906516) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178765) (lf 1071957877390688292) (lf 3178765) (lf 3178765))) (node (node (lf 1335331) (lf 7896026204447548293148) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 14227767348) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400242012121219142) (lf 9150611998930776129622) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3293509)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260753) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 10469605404) (lf 55528357437477) (lf 55528357437477)) (node (lf 1053955576127045770) (lf 963886874261880884) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712081637) (lf 9372063010803357253738) (lf 16712081637) (lf 16712081637))) (node (node (lf 81000833945388945089052676) (lf 3408249) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907620) (lf 117653515960360) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8043744303020015894674) (lf 1080963973643862070) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8855513644349823500462) (lf 1103492970520854566) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161207443) (lf 5100699655) (lf 14161207443) (lf 14161207443)) (node (lf 11437260579116744491030) (lf 7896026213243641315372) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16711950553) (lf 9371900858127027437632) (lf 16711950553) (lf 16711950553)) (node (lf 25233924214) (lf 6125057699778824273932) (lf 25233924214) (lf 25233924214))) (node (node (lf 1946378261) (lf 1080992560946429963) (lf 1946378261) (lf 1946378261)) (node (lf 4362592305) (lf 8486511174787770613804) (lf 4362592305) (lf 4362592305)) (node (lf 53332690018385) (lf 128658162139236) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293463) (lf 936849889374634032) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 1080949679992700956) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449747535) (lf 1144031961552699444) (lf 7449747535) (lf 7449747535)) (node (lf 13355938164155175485482) (lf 1103472078054785036) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 647199) (lf 85770966990876) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 15033172008) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834406084) (lf 9150548930943806783542) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175177905) (lf 134705074077790) (lf 16175177905) (lf 16175177905))) (node (node (lf 14295408773) (lf 12885426187) (lf 14295408773) (lf 14295408773)) (node (lf 9076626847213796245654) (lf 8486367059599694495788) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 9150593972437638709312) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204310257855) (lf 6493992585651732906004) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6375596055) (lf 774704902915325980) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 9150666019036560490540) (lf 15235326147) (lf 15235326147)) (node (lf 6778806307) (lf 1053968763756265548) (lf 6778806307) (lf 6778806307)) (node (lf 3195179) (lf 1071975470918910040) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074117765) (lf 3424613) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 8486511165991677591580) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 1117018059967332404) (lf 16040845519) (lf 16040845519)) (node (lf 16175177901) (lf 134702523645972) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695919) (lf 100059182333963) (lf 1695919) (lf 1695919)) (node (lf 62125695639569) (lf 1117009263874179112) (lf 62125695639569) (lf 62125695639569)) (node (lf 135804653084887) (lf 9371981917422762115126) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023635) (lf 5460866824533992112136) (lf 2023635) (lf 2023635))) (node (node (lf 118209782145171) (lf 15435874315) (lf 118209782145171) (lf 118209782145171)) (node (lf 104465551409306) (lf 963864884029259820) (lf 104465551409306) (lf 104465551409306)) (node (lf 53332690034775) (lf 15033172044) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326211) (lf 7231871364596804927524) (lf 3326211) (lf 3326211))) (node (node (lf 15101075615) (lf 981870486713958428) (lf 15101075615) (lf 15101075615)) (node (lf 125908377182341) (lf 105558217064500) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603336999258325028) (lf 9150611997831264501844) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473719))) (node (node (node (lf 1188959098322862084) (lf 3285391) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055131661) (lf 11543085096) (lf 26941055131661) (lf 26941055131661)) (node (lf 131956429430928) (lf 8633941017687197483062) (lf 131956429430928) (lf 131956429430928)) (node (lf 132507192090855) (lf 1103496268250480666) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1450129) (lf 954857684640038923) (lf 1450129) (lf 1450129)) (node (lf 1080969475564863632) (lf 11543150636) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 53332287348821) (lf 954868679756578880) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800631) (lf 6051198665889813790732) (lf 8523800631) (lf 8523800631))) (node (node (lf 1777849) (lf 1008923970718318603) (lf 1777849) (lf 1777849)) (node (lf 12953575599) (lf 9371900847131911159852) (lf 12953575599) (lf 12953575599)) (node (lf 140202833862863) (lf 125358687682646) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326221) (lf 8781532974780047196196) (lf 3326221) (lf 3326221))) (node (node (lf 11208532131) (lf 8633895967397272535068) (lf 11208532131) (lf 11208532131)) (node (lf 963883583311200390) (lf 15301640244) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15504007335) (lf 8855464095949909688410) (lf 15504007335) (lf 15504007335)) (lf 3227975))))) (node (node (node (node (node (lf 90117) (lf 3195211) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 864776895462899740) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 17046683700) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 9150612004428334268512) (lf 16577781927) (lf 16577781927))) (node (node (lf 106507) (lf 3441009) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 1008900880973791272) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586627) (lf 119858981978166) (lf 6107586627) (lf 6107586627)) (node (lf 140203907735759) (lf 1103486373316771876) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1812111379) (lf 1053936877918584839) (lf 1812111379) (lf 1812111379)) (node (lf 11289650596080848748562) (lf 1008900880973856812) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 1549304248486510676) (lf 1035933474257207360) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16712130775) (lf 7010429357724455305228) (lf 16712130775) (lf 16712130775))) (node (node (lf 85232590831888008332066826) (lf 1008926169741606923) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200686117039) (lf 8634040091381441675308) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202699612367) (lf 125358956118106) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293455) (lf 7969786164642314584102) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597573) (lf 3424597) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 125354795368476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388921869) (lf 1053958868151468084) (lf 44535388921869) (lf 44535388921869)) (node (lf 16644964582) (lf 1103466580228128776) (lf 16644964582) (lf 16644964582))) (node (node (lf 95118293049477) (lf 3539321) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719403) (lf 131948911951912) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 8265096208204882935862) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856716849) (lf 134702523826218) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801122323) (lf 119852807651335) (lf 46732801122323) (lf 46732801122323)) (node (lf 101717107957927) (lf 8633895976193365557292) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033349713947) (lf 9150548936441364922432) (lf 50033349713947) (lf 50033349713947)) (node (lf 2007277) (lf 7969732107153134878732) (lf 2007277) (lf 2007277))) (node (node (lf 14832345243) (lf 85767007567900) (lf 14832345243) (lf 14832345243)) (node (lf 12953526449) (lf 8486529189186280128556) (lf 12953526449) (lf 12953526449)) (node (lf 123710025212113) (lf 136354877866086) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277083) (lf 936856486981271620) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630585349) (lf 3244383) (lf 4630585349) (lf 4630585349)) (node (lf 127005338427555) (lf 8486457122796149047324) (lf 127005338427555) (lf 127005338427555)) (node (lf 7449731143) (lf 1080983764853276724) (lf 7449731143) (lf 7449731143)) (node (lf 131407411962027) (lf 1103490769752735756) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1302673) (lf 864776899422322716) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 17046683688) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 8634058111277509328950) (lf 1761367) (lf 1761367)) (node (lf 974931) (lf 1103496271069052996) (lf 974931) (lf 974931))) (node (node (lf 10256632915856606773254) (lf 1008911876090232843) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711622839) (lf 116559775957036) (lf 16711622839) (lf 16711622839)) (node (lf 999920078253801626) (lf 9371972915721065496640) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 140203706269886) (lf 999900282278887444) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1826975) (lf 8486276978811053899804) (lf 1826975) (lf 1826975)) (node (lf 15235375299) (lf 100060658843700) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 8265105231896812109908) (lf 15369789635) (lf 15369789635)) (lf 3211569))) (node (node (node (lf 7231862348606289805445) (lf 3408231) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 129204361732267) (lf 9150611967044938924060) (lf 129204361732267) (lf 129204361732267)) (node (lf 12396644407632502292496) (lf 1144040757645852724) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 62129856929839) (lf 1103500665894404116) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5435957261) (lf 119852807553035) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849709) (lf 1117012562409111592) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976631447) (lf 12885524544) (lf 122609976631447) (lf 122609976631447)) (node (lf 1108019663920054450) (lf 7969732104954111623176) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14563860629) (lf 16644104312) (lf 14563860629) (lf 14563860629)) (node (lf 434205) (lf 1080958476085723180) (lf 434205) (lf 434205)) (node (lf 69825498701855) (lf 117661971955796) (lf 69825498701855) (lf 69825498701855)) (node (lf 3383707) (lf 7969786163542802956324) (lf 3383707) (lf 3383707))) (node (node (lf 15100780689) (lf 1080949679992504348) (lf 15100780689) (lf 15100780689)) (node (lf 1026937276495052932) (lf 1026926274868150324) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676933) (lf 9150566962934502342742) (lf 15906676933) (lf 15906676933)) (lf 3350935)))) (node (node (node (node (lf 155655) (lf 3391821) (lf 155655) (lf 155655)) (node (lf 8338730055520019054755) (lf 8265006121918684200988) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 123151745384500) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805726941351) (lf 8855491123045232099428) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155211) (lf 3359091) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 1116987273641295912) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 128655075131446) (lf 14295916739) (lf 14295916739)) (node (lf 131407411994799) (lf 1103496268921569316) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3422773267) (lf 1116987273641295883) (lf 3422773267) (lf 3422773267)) (node (lf 1466531) (lf 1080958476085526572) (lf 1466531) (lf 1466531)) (node (lf 14564384981) (lf 7896161332227578953792) (lf 14564384981) (lf 14564384981)) (node (lf 17114783927) (lf 7674512144379207122956) (lf 17114783927) (lf 17114783927))) (node (node (lf 14698127515) (lf 1026943867054456843) (lf 14698127515) (lf 14698127515)) (node (lf 17114325175) (lf 8412697176895033917484) (lf 17114325175) (lf 17114325175)) (node (lf 9371954918371161194702) (lf 139652607492186) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3227925) (lf 909828290939273254) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 125355869642914) (lf 136349911810076) (lf 125355869642914) (lf 125355869642914)) (node (lf 1495239061920104460) (lf 981902372551442484) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 61030076801067) (lf 1103496267042521096) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 774704907278172292) (lf 3359103) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3154468903) (lf 954868679756480552) (lf 3154468903) (lf 3154468903)) (node (lf 1531270608053633044) (lf 8855392018564662329398) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 202317723467824) (lf 134702523875376) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10182981046450943836164) (lf 136347495333895) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802102669479) (lf 105564659515436) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558295504352788506) (lf 8634058116775067467840) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2089087) (lf 909828289194442764) (lf 2089087) (lf 2089087))) (node (node (lf 121506572181645) (lf 1026906483658653724) (lf 121506572181645) (lf 121506572181645)) (node (lf 5033730115) (lf 8634112148975479734316) (lf 5033730115) (lf 5033730115)) (node (lf 15101305041) (lf 139653681234026) (lf 15101305041) (lf 15101305041)) (node (lf 3162407) (lf 1071965575314260038) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981061849222) (lf 8043744272225569259548) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966989007) (lf 1035951066443415604) (lf 14966989007) (lf 14966989007)) (node (lf 1071986469458493610) (lf 1103503963892465676) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1433739) (lf 963856091224653852) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 131948912148520) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 8486511180285328752694) (lf 52232641372183) (lf 52232641372183)) (node (lf 679987) (lf 1103512763877933126) (lf 679987) (lf 679987))) (node (node (lf 84023517546408279781031942) (lf 1144019866924613643) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819259547) (lf 125355869110316) (lf 12819259547) (lf 12819259547)) (node (lf 14832853205) (lf 9371999937318829768768) (lf 14832853205) (lf 14832853205)) (node (lf 3195139) (lf 828753600967917590) (lf 3195139) (lf 3195139))) (node (node (lf 12819095703) (lf 9371720694350722990108) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 1008906378532012084) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 9150566961834990714964) (lf 15504007331) (lf 15504007331)) (lf 3391797))) (node (node (node (lf 581639) (lf 3391851) (lf 581639) (lf 581639)) (node (lf 11745452195) (lf 9371981903129110954012) (lf 11745452195) (lf 11745452195)) (node (lf 132506252353743) (lf 1117024657037197364) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826438324327) (lf 1103489670912180246) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9731940489) (lf 128652189450280) (lf 9731940489) (lf 9731940489)) (node (lf 132503030833297) (lf 1117015860944044072) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798002144061571270) (lf 123158187999296) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 828759097586614280) (lf 2023543) (lf 2023543))) (node (node (lf 14564139159) (lf 128649974611979) (lf 14564139159) (lf 14564139159)) (node (lf 69823350956079) (lf 8043735273822407524396) (lf 69823350956079) (lf 69823350956079)) (node (lf 105785658228184424664186958) (lf 126458065109076) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3260681) (lf 936849888569327652) (lf 3260681) (lf 3260681))) (node (node (lf 1843393) (lf 100066027552796) (lf 1843393) (lf 1843393)) (node (lf 12027736546106338197510) (lf 1116998268757737524) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892455) (lf 8634085150467459645526) (lf 1892455) (lf 1892455)) (lf 3195205)))) (node (node (node (node (lf 286739) (lf 3178833) (lf 286739) (lf 286739)) (node (lf 55528357404707) (lf 8855301932278463594524) (lf 55528357404707) (lf 55528357404707)) (node (lf 129207314800843) (lf 131948912148532) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175128805) (lf 9150666050922397696102) (lf 16175128805) (lf 16175128805))) (node (node (lf 1155085) (lf 3539315) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 426024) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134419) (lf 963870381587398710) (lf 14430134419) (lf 14430134419)) (node (lf 140203773452463) (lf 134702523793446) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161191059) (lf 1105972) (lf 14161191059) (lf 14161191059)) (node (lf 1387137825643986964) (lf 100067101294636) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136904298930389) (lf 8486457142587358347328) (lf 136904298930389) (lf 136904298930389)) (node (lf 9372063017957162926262) (lf 6125012663782550487052) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 8043492070650799079562) (lf 1144037459110920203) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200551833759) (lf 9150566939844758159404) (lf 140200551833759) (lf 140200551833759)) (node (lf 9371954918370892693662) (lf 136354475212896) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3211543) (lf 1071957877524906022) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3342681) (lf 1335443) (lf 1335443)) (node (lf 125355869642884) (lf 1008892084881031196) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436465227) (lf 1053959967663112244) (lf 5436465227) (lf 5436465227)) (node (lf 1630363545429098538) (lf 1103463281961631756) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 385035) (lf 3473791) (lf 385035) (lf 385035)) (node (lf 7449468967) (lf 622632) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237829) (lf 8265105215404137693238) (lf 121510599237829) (lf 121510599237829)) (node (lf 16175194289) (lf 134703731900490) (lf 16175194289) (lf 16175194289))) (node (node (lf 117108525670547) (lf 981884780365135879) (lf 117108525670547) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 8043645201829859950636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439131) (lf 8412724209487914467392) (lf 121510733439131) (lf 121510733439131)) (node (lf 1720444884563509310) (lf 1071957875780075532) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 4228112411) (lf 6715389547731715719196) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 8855491092258906521644) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 1117009263874179148) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 972891881070067792) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 9150548916650155622428) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714443) (lf 1144037459110920244) (lf 16040714443) (lf 16040714443)) (node (lf 15906726117) (lf 1103472078591655956) (lf 15906726117) (lf 15906726117))) (node (node (lf 1695879) (lf 1116978477548142603) (lf 1695879) (lf 1695879)) (node (lf 62125695672361) (lf 1008922871206674472) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441748167) (lf 8486529194683838267446) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007251) (lf 1103500669920936016) (lf 2007251) (lf 2007251))) (node (node (lf 12282224791) (lf 15301640203) (lf 12282224791) (lf 12282224791)) (node (lf 12752142490) (lf 136350985551916) (lf 12752142490) (lf 12752142490)) (node (lf 14832803997) (lf 14227767372) (lf 14832803997) (lf 14832803997)) (node (lf 3285391) (lf 972878684917268506) (lf 3285391) (lf 3285391))) (node (node (lf 15100797085) (lf 85767007666204) (lf 15100797085) (lf 15100797085)) (node (lf 11953940565910645915652) (lf 1116992771199516724) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 55531981545509) (lf 8855446078252865290324) (lf 55531981545509) (lf 55531981545509)) (lf 3522869))) (node (node (node (lf 1630343) (lf 3162479) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 94561490010152) (lf 1417261) (lf 1417261)) (node (lf 131955422773392) (lf 7822284278442500816950) (lf 131955422773392) (lf 131955422773392)) (node (lf 110621361578709332567638062) (lf 1103512760656707606) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1187977) (lf 11543085067) (lf 1187977) (lf 1187977)) (node (lf 1080961229026328720) (lf 1144046255204073512) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076798002144061472918) (lf 131954281152576) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147447) (lf 999900281473581064) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563844233) (lf 1008922874092453972) (lf 14563844233) (lf 14563844233)) (node (lf 11732696719620923834398) (lf 8634031084182186917932) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123710025195727) (lf 139652204838996) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195149) (lf 7231979450987862016036) (lf 3195149) (lf 3195149))) (node (node (lf 2617548835) (lf 8264961085922410414108) (lf 2617548835) (lf 2617548835)) (node (lf 118211393151171) (lf 14362001460) (lf 118211393151171) (lf 118211393151171)) (node (lf 13208400242012121219110) (lf 8634112172065223917654) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342661)))) (node (node (node (node (lf 1106053) (lf 3293521) (lf 1106053) (lf 1106053)) (node (lf 55528894308389) (lf 116558702215196) (lf 55528894308389) (lf 55528894308389)) (node (lf 1053962173398212746) (lf 981901273039798324) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 136355549855972) (lf 9372063014101892137072) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693907596) (lf 119852807651368) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1744981) (lf 1116992771199696950) (lf 1744981) (lf 1744981)) (node (lf 9372026984762365821102) (lf 1103496269055787046) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12013756563) (lf 9328754740) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578662) (lf 8043600165833586163756) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1117015867454570708) (lf 8043744292016778559552) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 206716307161176) (lf 6272631652368769122316) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1946378253) (lf 774704900767809564) (lf 1946378253) (lf 1946378253)) (node (lf 175926223028272) (lf 8634085127377715462188) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457315920) (lf 136354743648356) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326231) (lf 972878686393663536) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1089541) (lf 3473755) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 1116978477548535836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214727) (lf 1008926169741606964) (lf 5302214727) (lf 5302214727)) (node (lf 131407546245323) (lf 1103473177566429196) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 647215) (lf 774704900767711243) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 15301640232) (lf 12819243183) (lf 12819243183)) (node (lf 9003002018649834406036) (lf 9371909859828724056118) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057660081) (lf 134706147819630) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117108525670533) (lf 12886040640) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 8633941012189639344172) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 9371954901322555981888) (lf 122610245001371) (lf 122610245001371)) (node (lf 140203773386943) (lf 6494001592850987663380) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6375858207) (lf 7822194192156302082076) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 9372026947921477763116) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 1117021358502264908) (lf 7181492323) (lf 7181492323)) (node (lf 3244331) (lf 1071978769453793374) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221601413) (lf 3457381) (lf 13221601413) (lf 13221601413)) (node (lf 10994466657705893576714) (lf 8634085118581622439964) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8781650092566125297862) (lf 1144039658134208564) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906676909) (lf 1103486372243030036) (lf 15906676909) (lf 15906676909))) (node (node (lf 7600842271574581133446) (lf 1138728) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 91880723694654925561987088) (lf 1008923970718318632) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610110881943) (lf 8855491097756464660534) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023603) (lf 6051198663690790535176) (lf 2023603) (lf 2023603))) (node (node (lf 7896026205551422750854) (lf 15704580202) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 532533) (lf 981879282807177260) (lf 532533) (lf 532533)) (node (lf 69825498701915) (lf 15301640268) (lf 69825498701915) (lf 69825498701915)) (node (lf 3350935) (lf 7453232293481722200100) (lf 3350935) (lf 3350935))) (node (node (lf 1286289) (lf 1008892084880834588) (lf 1286289) (lf 1286289)) (node (lf 125358554259650) (lf 954868679756480564) (lf 125358554259650) (lf 125358554259650)) (node (lf 1603336999258325028) (lf 9371981933915436531796) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3522871))) (node (node (node (lf 9740061023700435124228) (lf 3309935) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3020251173) (lf 94563100622888) (lf 3020251173) (lf 3020251173)) (node (lf 1728595) (lf 9150449851752004452406) (lf 1728595) (lf 1728595)) (node (lf 140203907735787) (lf 1103473179177041956) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1712273) (lf 981879285827190828) (lf 1712273) (lf 1712273)) (node (lf 1466419) (lf 94563100688428) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 963875879145537600) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798647) (lf 6124985642184786214924) (lf 7986798647) (lf 7986798647))) (node (node (lf 14564139145) (lf 1008923973604081750) (lf 14564139145) (lf 14564139145)) (node (lf 12953575583) (lf 8043744281021662281772) (lf 12953575583) (lf 12953575583)) (node (lf 140202833862815) (lf 128657222615126) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162383) (lf 8191291207615796346916) (lf 3162383) (lf 3162383))) (node (node (lf 11476967587) (lf 8855256896282189807644) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 15435874356) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577847527) (lf 9371981937213971415130) (lf 16577847527) (lf 16577847527)) (lf 3260743))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 7822284264148849655836) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 116553870311476) (lf 58829979623499) (lf 58829979623499)) (node (lf 15503777959) (lf 8634112177562782056544) (lf 15503777959) (lf 15503777959))) (node (node (lf 221195) (lf 3457393) (lf 221195) (lf 221195)) (node (lf 3288702989) (lf 1026915279751708712) (lf 3288702989) (lf 3288702989)) (node (lf 6107586579) (lf 123157516910646) (lf 6107586579) (lf 6107586579)) (node (lf 140203907735727) (lf 1103489671851704356) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3422724115) (lf 1053936877918584843) (lf 3422724115) (lf 3422724115)) (node (lf 1499315) (lf 1026915279751774252) (lf 1499315) (lf 1499315)) (node (lf 1549304248956297302) (lf 1053947873035124800) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16712130743) (lf 7231790286609372577804) (lf 16712130743) (lf 16712130743))) (node (node (lf 10404368998033136959498) (lf 1026940568519524363) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 140200686117023) (lf 9150548925446248644652) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202699612319) (lf 128657491050586) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326223) (lf 855785095410728998) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1138823) (lf 3473749) (lf 1138823) (lf 1138823)) (node (lf 125905692565667) (lf 126454307012636) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336231399437) (lf 1080980466318344244) (lf 42336231399437) (lf 42336231399437)) (node (lf 16644964580) (lf 134702523547656) (lf 16644964580) (lf 16644964580))) (node (node (lf 702640716170477700) (lf 3187075) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288719399) (lf 136347495333928) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522516036) (lf 8412670160794827784246) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 202317723713616) (lf 1103489672254357546) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 46732801187861) (lf 119855827861556) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091751) (lf 8855256905078282829868) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275530) (lf 8265123235300205346880) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2007261) (lf 8191093036038052151308) (lf 2007261) (lf 2007261))) (node (node (lf 121506572230797) (lf 954848888546983964) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115624272048) (lf 8634103141776224976940) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025179345) (lf 139653412798566) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293467) (lf 972885284000301124) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1409392645) (lf 3277151) (lf 1409392645) (lf 1409392645)) (node (lf 127005875298467) (lf 8634031075386093895708) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 1117012562409111604) (lf 7449862223) (lf 7449862223)) (node (lf 131407411765419) (lf 1103492968776024076) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433745) (lf 10470088732) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 116553870311464) (lf 12819226791) (lf 12819226791)) (node (lf 52232775721031) (lf 8855419040162426601526) (lf 52232775721031) (lf 52232775721031)) (node (lf 974899) (lf 1103503967650562116) (lf 974899) (lf 974899))) (node (node (lf 10256777031044682629126) (lf 1026926274868150279) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16711688377) (lf 117659287601196) (lf 16711688377) (lf 16711688377)) (node (lf 990912328639266970) (lf 8634112159970596012096) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1148553160883421374) (lf 1071957876316946452) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10671579287) (lf 8633850931400998748188) (lf 10671579287) (lf 10671579287)) (node (lf 8338874188302428700867) (lf 954863182198259764) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789603) (lf 8412679184486756958292) (lf 15369789603) (lf 15369789603)) (lf 3244337))) (node (node (node (lf 73735) (lf 3424615) (lf 73735) (lf 73735)) (node (lf 11611234467) (lf 9371972895929856196636) (lf 11611234467) (lf 11611234467)) (node (lf 12396716465226540220432) (lf 1080992560946430004) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 69826572574823) (lf 1103473178237517846) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3288473609) (lf 123151745089547) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607919) (lf 1144034160575987752) (lf 132504104607919) (lf 132504104607919)) (node (lf 135804653068487) (lf 116561118134336) (lf 135804653068487) (lf 135804653068487)) (node (lf 2040053) (lf 828753600028393480) (lf 2040053) (lf 2040053))) (node (node (lf 1237129) (lf 17046757502) (lf 1237129) (lf 1237129)) (node (lf 368669) (lf 1116987273641558060) (lf 368669) (lf 368669)) (node (lf 69825364451415) (lf 119860995244116) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178761) (lf 855785095276511268) (lf 3178761) (lf 3178761))) (node (node (lf 15101075613) (lf 1116978477548339228) (lf 15101075613) (lf 15101075613)) (node (lf 125358554259588) (lf 1035933474257109044) (lf 125358554259588) (lf 125358554259588)) (node (lf 15906676901) (lf 9371927891819419615318) (lf 15906676901) (lf 15906676901)) (lf 3522881)))) (node (node (node (node (lf 155659) (lf 3440973) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 8412580074508629049372) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 125351037075508) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407143297191) (lf 8855491124144743727206) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1269899) (lf 3391859) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 1144008871808172072) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 136351656640566) (lf 14295916691) (lf 14295916691)) (node (lf 140203773485263) (lf 1103500666968145956) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10134659219) (lf 1116987274916986924) (lf 10134659219) (lf 10134659219)) (node (lf 1466515) (lf 1116987273641361452) (lf 1466515) (lf 1466515)) (node (lf 136904298930391) (lf 8043735284817523802176) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577781975) (lf 7969660049559096819724) (lf 16577781975) (lf 16577781975))) (node (node (lf 10671579283) (lf 1035951068926492768) (lf 10671579283) (lf 10671579283)) (node (lf 17114325167) (lf 8486484153190006341676) (lf 17114325167) (lf 17114325167)) (node (lf 8265145767599913156766) (lf 125359358771296) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3277077) (lf 936849888703545382) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 1026915284114751620) (lf 139648446742556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495237412451287052) (lf 1008923970718318644) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 61030076604459) (lf 1103500665089097736) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 139275) (lf 3383707) (lf 139275) (lf 139275)) (node (lf 4228243499) (lf 963875879145439272) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522401300) (lf 9150539923744552026166) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16175194349) (lf 134702926594110) (lf 16175194349) (lf 16175194349))) (node (node (lf 10182981059645083369476) (lf 136347495333899) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015642841255) (lf 864785691555921964) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610379350219) (lf 8855419045659984740416) (lf 122610379350219) (lf 122610379350219)) (node (lf 69826438225983) (lf 936849886958714892) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 990878240020267148) (lf 1053928081825529884) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033746499) (lf 8855473077860397006892) (lf 5033746499) (lf 5033746499)) (node (lf 15101272273) (lf 136355548954736) (lf 15101272273) (lf 15101272273)) (node (lf 3211559) (lf 936859785516154954) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981531652230) (lf 8265105201110486532124) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040730831) (lf 1053965465221333044) (lf 16040730831) (lf 16040730831)) (node (lf 1062978719843958954) (lf 1103512759985618956) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1695883) (lf 1008892084880637963) (lf 1695883) (lf 1695883)) (node (lf 26941189365801) (lf 136347495530536) (lf 26941189365801) (lf 26941189365801)) (node (lf 103367511432038939215151174) (lf 8634085132875273601078) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1666396739890462770) (lf 1103496271471706186) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10671546515) (lf 14227767307) (lf 10671546515) (lf 10671546515)) (node (lf 12819194011) (lf 126455380754476) (lf 12819194011) (lf 12819194011)) (node (lf 14832853149) (lf 9150666030031676768320) (lf 14832853149) (lf 14832853149)) (node (lf 3227907) (lf 999900282413105174) (lf 3227907) (lf 3227907))) (node (node (lf 14966841503) (lf 819740897712701468) (lf 14966841503) (lf 14966841503)) (node (lf 55531042021381) (lf 1026920777309929524) (lf 55531042021381) (lf 55531042021381)) (node (lf 15772442819) (lf 9371927890719907987540) (lf 15772442819) (lf 15772442819)) (lf 3424565))) (node (node (node (lf 1122439) (lf 3441003) (lf 1122439) (lf 1122439)) (node (lf 15772016811) (lf 8855491083462813499420) (lf 15772016811) (lf 15772016811)) (node (lf 132506252353681) (lf 1144046255204073524) (lf 132506252353681) (lf 132506252353681)) (node (lf 69826438324271) (lf 1103490770423824406) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1187981) (lf 94561490010119) (lf 1187981) (lf 1187981)) (node (lf 132504104607889) (lf 1117018059967332392) (lf 132504104607889) (lf 132504104607889)) (node (lf 8191327264458147414166) (lf 125357211287616) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523817079) (lf 7969786148149640167432) (lf 8523817079) (lf 8523817079))) (node (node (lf 1220745) (lf 963886877550231636) (lf 1220745) (lf 1220745)) (node (lf 69823350956063) (lf 8265096202707324796972) (lf 69823350956063) (lf 69823350956063)) (node (lf 105784551419033653416149022) (lf 128657088397396) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293449) (lf 972878685588357156) (lf 3293449) (lf 3293449))) (node (node (lf 15101075601) (lf 819740899189112860) (lf 15101075601) (lf 15101075601)) (node (lf 12027736550504384708614) (lf 1144019866924613684) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 65428391780423) (lf 9150593984532266614870) (lf 65428391780423) (lf 65428391780423)) (lf 3227973)))) (node (node (node (node (lf 548883) (lf 3211601) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 9150449837458353291292) (lf 55528894275619) (lf 55528894275619)) (node (lf 129207314768067) (lf 136347495530548) (lf 129207314768067) (lf 129207314768067)) (node (lf 16711999717) (lf 9372063008604333998182) (lf 16711999717) (lf 16711999717))) (node (node (lf 42334217805837) (lf 3252619) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 5100699688) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569923) (lf 981884780365316150) (lf 14698569923) (lf 14698569923)) (node (lf 9372026984762366017742) (lf 1103489671985922086) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10403111059) (lf 425995) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 819749695282135084) (lf 1499191) (lf 1499191)) (node (lf 15101272277) (lf 8634031095177303195712) (lf 15101272277) (lf 15101272277)) (node (lf 2039929) (lf 7305604284502109274124) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 1080989262411497483) (lf 1286173) (lf 1286173)) (node (lf 9371810785588483047582) (lf 9371927868729675431980) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9371950412022486253726) (lf 139653010145376) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3227927) (lf 8191327237512327004198) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 56628540153895) (lf 1035913683047907356) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465223) (lf 1080981565829988404) (lf 5436465223) (lf 5436465223)) (node (lf 1630363545428901930) (lf 1103464381473275916) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 385031) (lf 3506559) (lf 385031) (lf 385031)) (node (lf 7449600047) (lf 14227767336) (lf 7449600047) (lf 7449600047)) (node (lf 119311307415701) (lf 8412679167994082541622) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507191877809) (lf 134704134553680) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10537312389) (lf 1035927979182309430) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 8265006130714777223212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733373595) (lf 8486511185782886891584) (lf 121510733373595) (lf 121510733373595)) (node (lf 1720444884026638398) (lf 8191327223218675843084) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 6375596059) (lf 7084324429206577840156) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 9150638997438796218412) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 1144030862041055308) (lf 7181475939) (lf 7181475939)) (node (lf 3326247) (lf 1071971072872398928) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3375461) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663433) (lf 8412697168098940895260) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972615) (lf 1053967664244621364) (lf 14966972615) (lf 14966972615)) (node (lf 15906726061) (lf 1103473178103300116) (lf 15906726061) (lf 15906726061))) (node (node (lf 1433759) (lf 94560953106443) (lf 1433759) (lf 1433759)) (node (lf 62126769446957) (lf 1053958868151468072) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441748119) (lf 8634112154473037873206) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007219) (lf 1103503968455868496) (lf 2007219) (lf 2007219))) (node (node (lf 14429708439) (lf 15301959780) (lf 14429708439) (lf 14429708439)) (node (lf 12752076954) (lf 139649520484396) (lf 12752076954) (lf 12752076954)) (node (lf 1008927827197329564) (lf 14362001484) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3293443) (lf 999900282681540634) (lf 3293443) (lf 3293443))) (node (node (lf 1581215) (lf 954848888547082268) (lf 1581215) (lf 1581215)) (node (lf 97926681115943859833552900) (lf 1144014369366392884) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 195719848542276) (lf 8486529211176512684116) (lf 195719848542276) (lf 195719848542276)) (lf 3359031))) (node (node (node (lf 1122313) (lf 3244399) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 819749693805658152) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069898670224) (lf 7896071254737473241142) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 110621361578709332299202606) (lf 134702523695130) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11879456905) (lf 94563100622859) (lf 11879456905) (lf 11879456905)) (node (lf 8855301943827497320592) (lf 819749693805723692) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9076798001593970114710) (lf 136352327729216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800679) (lf 5534689831825006821388) (lf 8523800679) (lf 8523800679))) (node (node (lf 1515657) (lf 1080980466318344203) (lf 1515657) (lf 1515657)) (node (lf 96114251527134608588390430) (lf 8855392013067104190508) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202833862875) (lf 119861129461846) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244301) (lf 7305793448880598712356) (lf 3244301) (lf 3244301))) (node (node (lf 2885984291) (lf 8412535038512355262492) (lf 2885984291) (lf 2885984291)) (node (lf 127008023044291) (lf 14630469684) (lf 127008023044291) (lf 127008023044291)) (node (lf 13208400238163494748198) (lf 9371981935014948159574) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3162439)))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 1138821) (lf 1138821)) (node (lf 55528894341157) (lf 117658213859356) (lf 55528894341157) (lf 55528894341157)) (node (lf 1053962173196812426) (lf 1008922871206674484) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136355549855972) (lf 1103458883646619656) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 81000834017453136196747268) (lf 3449251) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1062944631225090188) (lf 123151745187880) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972369477) (lf 1144014369366573110) (lf 48933972369477) (lf 48933972369477)) (node (lf 9372026984762097385646) (lf 1103500667102363686) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14161240211) (lf 116557292929076) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578646) (lf 8264961094718503436332) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794139) (lf 8265105220901695832128) (lf 1794139) (lf 1794139)) (node (lf 25233924184) (lf 828752500785184780) (lf 25233924184) (lf 25233924184))) (node (node (lf 1946329101) (lf 85765396955164) (lf 1946329101) (lf 1946329101)) (node (lf 106115691389105) (lf 8855446056262632734764) (lf 106115691389105) (lf 106115691389105)) (node (lf 193520556818520) (lf 139653278580836) (lf 193520556818520) (lf 193520556818520)) (node (lf 3162395) (lf 936853188446388286) (lf 3162395) (lf 3162395)))) (node (node (node (lf 872488965) (lf 3490139) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952419553286) (lf 1144000075715411996) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989323) (lf 1026940568519524404) (lf 6375989323) (lf 6375989323)) (node (lf 131407546245291) (lf 1103475376589717516) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 81605370723245044590002182) (lf 85770967089180) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 15435874344) (lf 16040468655) (lf 16040468655)) (node (lf 9002984002601856041108) (lf 8265123229802647207990) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16174948529) (lf 1103500668712976446) (lf 16174948529) (lf 16174948529))) (node (node (lf 954848892909928580) (lf 954868683447631936) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 9150449846254446313516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 8486529200181396406336) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204243271902) (lf 828753600833699860) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1302683) (lf 7895981168451274506268) (lf 1302683) (lf 1302683)) (node (lf 14161600707) (lf 9372062976718496792620) (lf 14161600707) (lf 14161600707)) (node (lf 7181459491) (lf 1117024657037197388) (lf 7181459491) (lf 7181459491)) (node (lf 3309867) (lf 7969930296323065118788) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074183301) (lf 3506533) (lf 11074183301) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 9150593952646429409308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 1053968763756265524) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1103489670777962516) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 5100601355) (lf 1187857) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 1117010363385823272) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804250415303) (lf 9371999931821271629878) (lf 135804250415303) (lf 135804250415303)) (node (lf 1859795) (lf 6124985639985762959368) (lf 1859795) (lf 1859795))) (node (node (lf 1237141) (lf 15704342539) (lf 1237141) (lf 1237141)) (node (lf 532525) (lf 1008900880974053420) (lf 532525) (lf 532525)) (node (lf 69825498701911) (lf 15704342604) (lf 69825498701911) (lf 69825498701911)) (node (lf 3482023) (lf 7969741127546529169444) (lf 3482023) (lf 3482023))) (node (node (lf 1581213) (lf 1026906483658752028) (lf 1581213) (lf 1581213)) (node (lf 116561454579844) (lf 963875879145439284) (lf 116561454579844) (lf 116561454579844)) (node (lf 195719848296484) (lf 9371999948313946046548) (lf 195719848296484) (lf 195719848296484)) (lf 3244351))) (node (node (node (lf 1188972292462395396) (lf 3342703) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 24741897609229) (lf 954857684640038952) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 9371810780636921724982) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090831) (lf 1103475378200330276) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14027202705) (lf 981879282806915083) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 954857684640104492) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 981890277923455040) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 6272559594774731063308) (lf 7986667575) (lf 7986667575))) (node (node (lf 972878684649324680) (lf 1117010363385823243) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 17114341567) (lf 8265105209906579554348) (lf 17114341567) (lf 17114341567)) (node (lf 122610245099727) (lf 136353804124246) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211535) (lf 828755801064947750) (lf 3211535) (lf 3211535))) (node (node (lf 12013838499) (lf 9150404801462079504412) (lf 12013838499) (lf 12013838499)) (node (lf 1035945575395639430) (lf 15704342580) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 9150639022727563657306) (lf 16040911047) (lf 16040911047)) (lf 3293511))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 7896071240443822080028) (lf 12013887651) (lf 12013887651)) (node (lf 58829979639883) (lf 117653516156980) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407143526567) (lf 9371981940512506298464) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 352267) (lf 3482023) (lf 352267) (lf 352267)) (node (lf 3020201997) (lf 1053936877918584872) (lf 3020201997) (lf 3020201997)) (node (lf 14430150867) (lf 125356540198966) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485287) (lf 1103490771363348516) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1812127763) (lf 1080958476085461003) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 1035922479140732972) (lf 12282388643) (lf 12282388643)) (node (lf 123709622509781) (lf 1116998268757835840) (lf 123709622509781) (lf 123709622509781)) (node (lf 17114783975) (lf 7305577262904345001996) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671595675) (lf 1080983764853276683) (lf 10671595675) (lf 10671595675)) (node (lf 12819292335) (lf 9371909854331165917228) (lf 12819292335) (lf 12819292335)) (node (lf 140202699579599) (lf 131956025983066) (lf 140202699579599) (lf 140202699579599)) (node (lf 3178773) (lf 882806693175001126) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204359) (lf 3490133) (lf 1204359) (lf 1204359)) (node (lf 125905692565637) (lf 128653330300956) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388872717) (lf 1117009263874179124) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 1103489669972656136) (lf 1925227) (lf 1925227))) (node (node (lf 774698310208405636) (lf 3219847) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228259887) (lf 139646432870440) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522515988) (lf 8486457137089800208438) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 202317723713584) (lf 1103500667370799146) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 46732801122309) (lf 119852807651339) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802505339063) (lf 9150404810258172526636) (lf 135802505339063) (lf 135802505339063)) (node (lf 1558297154224275482) (lf 8412697187890150195264) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1941725) (lf 828753600296828940) (lf 1941725) (lf 1941725))) (node (node (lf 10537312397) (lf 981870486713860124) (lf 10537312397) (lf 10537312397)) (node (lf 1597507) (lf 9150611975841031946284) (lf 1597507) (lf 1597507)) (node (lf 15101321433) (lf 131957099724906) (lf 15101321433) (lf 15101321433)) (node (lf 3326235) (lf 1071964475802632260) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 819750800901554310) (lf 9150539909450900865052) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027448523) (lf 1144034160575987764) (lf 14027448523) (lf 14027448523)) (node (lf 1071986469458690250) (lf 1103496267310956556) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1695889) (lf 10470121500) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 119852807847976) (lf 16040452263) (lf 16040452263)) (node (lf 52232775720983) (lf 9150566945342316298294) (lf 52232775720983) (lf 52232775720983)) (node (lf 811091) (lf 1103512763743715396) (lf 811091) (lf 811091))) (node (node (lf 10256777044238822162438) (lf 1026926274868150283) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 136352328261814) (lf 119858310889516) (lf 136352328261814) (lf 136352328261814)) (node (lf 999919527894007962) (lf 9150620994035402981440) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162371) (lf 7674755343157132083220) (lf 3162371) (lf 3162371))) (node (node (lf 12819095707) (lf 8855211860285916020764) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 963870381587218484) (lf 1613893) (lf 1613893)) (node (lf 15772475619) (lf 9150548947436481200212) (lf 15772475619) (lf 15772475619)) (lf 3309873))) (node (node (node (lf 188423) (lf 3457383) (lf 188423) (lf 188423)) (node (lf 129204227498147) (lf 8634112140179386712092) (lf 129204227498147) (lf 129204227498147)) (node (lf 101553901350691461298487312) (lf 1117021358502264884) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129856897071) (lf 1103478675795738646) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5435957257) (lf 125351036780555) (lf 5435957257) (lf 5435957257)) (node (lf 106114751766673) (lf 1053965465221333032) (lf 106114751766673) (lf 106114751766673)) (node (lf 122609976533143) (lf 117660629778496) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007269) (lf 7453232278088559411208) (lf 2007269) (lf 2007269))) (node (node (lf 1515671) (lf 17046683659) (lf 1515671) (lf 1515671)) (node (lf 1564735) (lf 1144008871808434220) (lf 1564735) (lf 1564735)) (node (lf 69825364451359) (lf 123159530176596) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211529) (lf 882806693040783396) (lf 3211529) (lf 3211529))) (node (node (lf 1581201) (lf 1144000075715215388) (lf 1581201) (lf 1581201)) (node (lf 1630279) (lf 1053947873035026484) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 8412724221582542372950) (lf 15369543845) (lf 15369543845)) (lf 3547567)))) (node (node (node (node (lf 286731) (lf 3457357) (lf 286731) (lf 286731)) (node (lf 29139809902627) (lf 8486367050803601473564) (lf 29139809902627) (lf 29139809902627)) (node (lf 99740291233317385788735498) (lf 126450682921012) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135805189808295) (lf 9150639029324633423974) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1400971) (lf 3424627) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 100059182432296) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698602707) (lf 139650191573046) (lf 14698602707) (lf 14698602707)) (node (lf 140203773485231) (lf 1103503965503078436) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10403094675) (lf 105557411659783) (lf 10403094675) (lf 10403094675)) (node (lf 3557187605) (lf 1144008871808237612) (lf 3557187605) (lf 3557187605)) (node (lf 15101272279) (lf 8265096213702441074752) (lf 15101272279) (lf 15101272279)) (node (lf 16577781943) (lf 8191020978444014092300) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698143899) (lf 1117015860944044043) (lf 14698143899) (lf 14698143899)) (node (lf 17114325151) (lf 8634058105779951190060) (lf 17114325151) (lf 17114325151)) (node (lf 9371954918371161194654) (lf 126458870415456) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3293461) (lf 972878685722574886) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335435) (lf 3178841) (lf 1335435) (lf 1335435)) (node (lf 125355399856260) (lf 954848888547278876) (lf 125355399856260) (lf 125355399856260)) (node (lf 1495239061920055308) (lf 1026938369496236084) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 58830516477995) (lf 1103503963624030216) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 253969) (lf 3408255) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 1116998268757737512) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530437) (lf 9371900852629469298742) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192107185) (lf 134703329247300) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10537312403) (lf 12214919222) (lf 10537312403) (lf 10537312403)) (node (lf 105015642841239) (lf 7822284272944942678060) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610379350171) (lf 9150566950839874437184) (lf 122610379350171) (lf 122610379350171)) (node (lf 1720444884563640414) (lf 972878683977744396) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1302559) (lf 1116978477548240924) (lf 1302559) (lf 1302559)) (node (lf 5570617411) (lf 9150620983040286703660) (lf 5570617411) (lf 5570617411)) (node (lf 1013431976714764496) (lf 139654083887216) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227943) (lf 972888582535184458) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 8486466129995403804700) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198023) (lf 1080987063388209204) (lf 13893198023) (lf 13893198023)) (node (lf 1071985919098699946) (lf 1103464382010146836) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1302663) (lf 1026906483658555403) (lf 1302663) (lf 1302663)) (node (lf 62125695688745) (lf 963886874261880872) (lf 62125695688745) (lf 62125695688745)) (node (lf 103367511432038939215151126) (lf 8855446061760190873654) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023669) (lf 1103503968053215306) (lf 2023669) (lf 2023669))) (node (node (lf 12282159251) (lf 15033171975) (lf 12282159251) (lf 12282159251)) (node (lf 12013887643) (lf 128654404042796) (lf 12013887643) (lf 12013887643)) (node (lf 15101305045) (lf 9372026958916594040896) (lf 15101305045) (lf 15101305045)) (node (lf 3252619) (lf 1071957876451164182) (lf 3252619) (lf 3252619))) (node (node (lf 1302685) (lf 864776894657495068) (lf 1302685) (lf 1302685)) (node (lf 11953868503918561476612) (lf 1053942375476805684) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15772442787) (lf 8412724220483030745172) (lf 15772442787) (lf 15772442787)) (lf 3473717))) (node (node (node (lf 1237127) (lf 3457387) (lf 1237127) (lf 1237127)) (node (lf 15771984035) (lf 9150638988642703196188) (lf 15771984035) (lf 15771984035)) (node (lf 131956429430990) (lf 1144050653250650164) (lf 131956429430990) (lf 131956429430990)) (node (lf 110621361578709332567834670) (lf 1103496267982045206) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 11879456909) (lf 94561490010123) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 1080992560946429992) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9076798002144061571222) (lf 126456722931776) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147495) (lf 936849886690279432) (lf 8121147495) (lf 8121147495))) (node (node (lf 1515669) (lf 963886877818667092) (lf 1515669) (lf 1515669)) (node (lf 69823216672815) (lf 8412670155297269645356) (lf 69823216672815) (lf 69823216672815)) (node (lf 105785658228184424395685918) (lf 131955623329876) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326217) (lf 999900283352629284) (lf 3326217) (lf 3326217))) (node (node (lf 1008911880251736208) (lf 7822239228152575868956) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 12027736550504854511622) (lf 622644) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 61029808136231) (lf 8486529212276024311894) (lf 61029808136231) (lf 61029808136231)) (lf 3260741)))) (node (node (node (node (lf 548899) (lf 3244369) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 9371810766343270563868) (lf 29140078370853) (lf 29140078370853)) (node (lf 981897982089117834) (lf 139646433067060) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712081639) (lf 9150666053121420951658) (lf 16712081639) (lf 16712081639))) (node (node (lf 80999653353768227677749252) (lf 3375481) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 116553870114856) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569875) (lf 1053942375476985910) (lf 14698569875) (lf 14698569875)) (node (lf 9372026984762366017710) (lf 1103490771497566246) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12013723795) (lf 1138740) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 7822239236948668891180) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885013) (lf 9150539929242110165056) (lf 16711885013) (lf 16711885013)) (node (lf 206716307161176) (lf 8781343810401557757964) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 15944730714125) (lf 1144039658134208523) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 8412724198492798189612) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 126459138850916) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 999900283755282474) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597603) (lf 3391835) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 1053928081825824796) (lf 56628540203047) (lf 56628540203047)) (node (lf 6376005711) (lf 1117010363385823284) (lf 6376005711) (lf 6376005711)) (node (lf 1630361895557480490) (lf 1103466580496564236) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 385055) (lf 9060024331) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 14630469672) (lf 11879702699) (lf 11879702699)) (node (lf 121510330671253) (lf 8486466144289054965814) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175177937) (lf 134704671424600) (lf 16175177937) (lf 16175177937))) (node (node (lf 14295474325) (lf 12886007872) (lf 14295474325) (lf 14295474325)) (node (lf 9076653869361651925142) (lf 8412580083304722071596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066955) (lf 8634085138372831739968) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204310388927) (lf 6125057704176870785044) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 4228112407) (lf 94568469331996) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 9371999926323713490988) (lf 14161584323) (lf 14161584323)) (node (lf 6778806339) (lf 1080989262411497548) (lf 6778806339) (lf 6778806339)) (node (lf 3162411) (lf 999917876880851032) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000375941) (lf 3391845) (lf 10000375941) (lf 10000375941)) (node (lf 26940786647049) (lf 8486484144393913319452) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714439) (lf 1080989262411497524) (lf 16040714439) (lf 16040714439)) (node (lf 16175177957) (lf 1103475377126588436) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695903) (lf 9060122664) (lf 1695903) (lf 1695903)) (node (lf 62126769446953) (lf 1080980466318344232) (lf 62126769446953) (lf 62126769446953)) (node (lf 122610110881991) (lf 8855473083357955145782) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023651) (lf 1103512764549021776) (lf 2023651) (lf 2023651))) (node (node (lf 14429905047) (lf 15436144742) (lf 14429905047) (lf 14429905047)) (node (lf 11946770586) (lf 954857684640301100) (lf 11946770586) (lf 11946770586)) (node (lf 1826911) (lf 14630469708) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 828753601907441700) (lf 3318163) (lf 3318163))) (node (node (lf 1843359) (lf 963856087936040988) (lf 1843359) (lf 1843359)) (node (lf 125908377182403) (lf 12885426228) (lf 125908377182403) (lf 125908377182403)) (node (lf 195719848542244) (lf 8855464092651374805076) (lf 195719848542244) (lf 195719848542244)) (lf 3424567))) (node (node (node (lf 9740061023700435124228) (lf 3260783) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288703019) (lf 864785690750451752) (lf 3288703019) (lf 3288703019)) (node (lf 1080987069898670224) (lf 8486367065097252634678) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 110621361574202983892762670) (lf 1103489671180615706) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14026940553) (lf 954857684640038919) (lf 14026940553) (lf 14026940553)) (node (lf 1080969475564880016) (lf 864785690750517292) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1777753) (lf 139650862661696) (lf 1777753) (lf 1777753)) (node (lf 8523800663) (lf 5682263784414951669772) (lf 8523800663) (lf 8523800663))) (node (node (lf 1777801) (lf 1117009265149542484) (lf 1777801) (lf 1777801)) (node (lf 12953575607) (lf 9150539918246993887276) (lf 12953575607) (lf 12953575607)) (node (lf 140202833862871) (lf 123159664394326) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260685) (lf 8191237164420267802660) (lf 3260685) (lf 3260685))) (node (node (lf 2886000675) (lf 8486322014807327686684) (lf 2886000675) (lf 2886000675)) (node (lf 127008023109831) (lf 15033172020) (lf 127008023109831) (lf 127008023109831)) (node (lf 15504007367) (lf 8486511200076538052698) (lf 15504007367) (lf 15504007367)) (lf 3211591)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 55528357404677) (lf 119857237147676) (lf 55528357404677) (lf 55528357404677)) (node (lf 8634058124478159274122) (lf 1026937269984591924) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16108011748) (lf 1103463281693196296) (lf 16108011748) (lf 16108011748))) (node (node (lf 95117487743109) (lf 3473785) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693858444) (lf 125351036878888) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48933972369429) (lf 7896161326730020814902) (lf 48933972369429) (lf 48933972369429)) (node (lf 9372022478413690945710) (lf 1103503965637296166) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7748434236364146507923) (lf 116557561364532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512780695877238806) (lf 8412535047308448284716) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909905995) (lf 8412679173491640680512) (lf 52232909905995) (lf 52232909905995)) (node (lf 16711884985) (lf 7231862344203410636812) (lf 16711884985) (lf 16711884985))) (node (node (lf 10537361557) (lf 864776894657396764) (lf 10537361557) (lf 10537361557)) (node (lf 12953575609) (lf 9150593961442522431532) (lf 12953575609) (lf 12953575609)) (node (lf 193520556818512) (lf 128658296356966) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195163) (lf 972881985465417790) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1409359877) (lf 3162463) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 7896161312436369653788) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 1035947767908483124) (lf 7449731147) (lf 7449731147)) (node (lf 130307900137643) (lf 134702523580428) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1187979) (lf 85771235524636) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 15704342568) (lf 11745452199) (lf 11745452199)) (node (lf 9003002017000365523092) (lf 8412697182392592056374) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919390896) (lf 1103512763341062206) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1237015) (lf 963875879145439243) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 9371810775139363586092) (lf 12953526455) (lf 12953526455)) (node (lf 999920078253867210) (lf 8634103152771341254720) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 140204243271870) (lf 855785094202769428) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1302679) (lf 8043555121041219354652) (lf 1302679) (lf 1302679)) (node (lf 15235342531) (lf 864791188308672564) (lf 15235342531) (lf 15235342531)) (node (lf 15504023779) (lf 1144050653250650188) (lf 15504023779) (lf 15504023779)) (node (lf 3326251) (lf 8191327254005001420868) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221666949) (lf 3539301) (lf 13221666949) (lf 13221666949)) (node (lf 10994736874783047434250) (lf 8486529180390187106332) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62128917192781) (lf 1080990361923141684) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856929895) (lf 1103490770289606676) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1140957193) (lf 116557292929064) (lf 1140957193) (lf 1140957193)) (node (lf 91882494649641645491159056) (lf 1035947767908483112) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311441649815) (lf 9372026953419035902006) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859763) (lf 6493920521460625080328) (lf 1859763) (lf 1859763))) (node (node (lf 10134659209) (lf 15704612970) (lf 10134659209) (lf 10134659209)) (node (lf 532509) (lf 1035922479140929580) (lf 532509) (lf 532509)) (node (lf 53332690001951) (lf 16643981388) (lf 53332690001951) (lf 53332690001951)) (node (lf 3514795) (lf 828759099465662500) (lf 3514795) (lf 3514795))) (node (node (lf 1843357) (lf 1035913683047710748) (lf 1843357) (lf 1843357)) (node (lf 125357547602052) (lf 981890277923356724) (lf 125357547602052) (lf 125357547602052)) (node (lf 15369789637) (lf 8412697199984778100822) (lf 15369789637) (lf 15369789637)) (lf 3277119))) (node (node (node (lf 1188972292932182022) (lf 3375473) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 3020251149) (lf 963864884028997672) (lf 3020251149) (lf 3020251149)) (node (lf 6107603027) (lf 12214435894) (lf 6107603027) (lf 6107603027)) (node (lf 132507192090799) (lf 1103478676735262756) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1204243) (lf 1008900880973791243) (lf 1204243) (lf 1204243)) (node (lf 3691405347) (lf 963864884029063212) (lf 3691405347) (lf 3691405347)) (node (lf 66526963769429) (lf 1008911876090331200) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114800375) (lf 6493920523659648335884) (lf 17114800375) (lf 17114800375))) (node (node (lf 1269787) (lf 1117010364661170262) (lf 1269787) (lf 1269787)) (node (lf 106115691372703) (lf 8412679162496524402732) (lf 106115691372703) (lf 106115691372703)) (node (lf 140202699612375) (lf 139652339056726) (lf 140202699612375) (lf 140202699612375)) (node (lf 3244303) (lf 828759099599880230) (lf 3244303) (lf 3244303))) (node (node (lf 15235063971) (lf 9371765730346996776988) (lf 15235063971) (lf 15235063971)) (node (lf 1035945575865442438) (lf 16107044916) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040911015) (lf 9371999951612480929882) (lf 16040911015) (lf 16040911015)) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p38576 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x86c7ec511180e2444288fc1bf01b5447601b83e2a237053c08f5119a162097a3c0c2c30d3d02f63c080bca22f03f422480daa1c303f4867c44b01b5421e843809a8f2b0af4867478d90f21e323bfc065017a01943bf88950f2a43840a151158d461192889c405156d44462ff8248a21f197c579510d810e42a2885c7f50ec91d6e03280890eb643c2884c79f0fed43a603890e8a20f22344315105875a438a834c2ab20d1440e07e877aa2031fdc401c8a710051dee04782b701b5106e048841a80f7019405e877b114a1d9403d8007046543fe17580daa1fb019487e5089817a42240a247f9817a1dec3bf88a5112a1d943fc90fd80f200241f4441f8122107a7f2cfe508d143ee03882b901b5439e03290e68f670c5c3d950f9862e42a287bc0c705ed43ae875841ea1eb00f404d50f38ed21eea878c43300ca0eb41f550ef80ca0faa876c81308c943ae01580daa1d318141ff50e7801201e23c2c78501794396309822ea1c718b420750e1862a091a86fc769102d1d3e032874ea1bb1dec05e50db8d7a11da119c23304752236454888d0d99436635e82f6a1af0194129804100ed1f163b487c4a123420c03f5077835e030c06a872d0cea0dd4350839705ed1ece0329091108e1ecc11c8013000e41da848c0650eda1e6484847df90f21f7a86ac6bd05e5434e13982eea1a3422c3d0507b803202f483d874a8f7b211c3de47ed912a1fb23ffc7e30ffd433e35982f6a10f421c05e428d80b20a34866c1fb04511df63be80bca0fb02f483e81808f4707e43d150cb80ca037c04b807921931da43ba50c7820e050a862c4810ab2149a830c07120c1430e23f84a484b7021c12d50c1903a1f8c3bc47578eae207285fc2b9048d419605e906500f11d7e3af8826a0c30ae483050bd88f2167285dc8af106f22a441b50b98b3a11e438d489b913a226a3c1c783017920864548820a16f1bdc2ae8732915722b4455904e8f131e244538766a16b113406d50b388b21642858c0bd20f61ee23dbc8a50f6d42be587835b167d42b62d284f0a15707dc2f7823e8f5f22543d74769912a1da2853c06904aa429a854c067017a42240a550a7807e01da3b9c8a70ee5419e83382dca14b3f4442a50718d9a41c442a5095810e01a40fb909504ba1eb4851c8a70f7142860349094a10f1dec45287708f57038414182dc8eb71ffc3abc0bd0eb61e123a4c7ab0f661d243ab87650ffa421a84fc77f01791d3e05e877b0efe1d243a787650ff2421e843807aa13b0ea484dc0bd07d61dfc84cc8950ff1425e3d988470ff942560fb823aa1270eb426583f0a12301dc0028142a11f014c7f447c3914e1f0a846c091088e036a3a9c7530179422e44a8794a1131e5444a877e8ea71d4c3c047c78eae1f1a843c00907d51e464528790a10b01dc841c0bd20cb41943b247a3858a01c419282468f2f21e43d147538ea61e5c0a15075a0ea1eaa840c1b1028541fe45287aa8f3f229c3cf47f5914a1fd283ec79f20f7229c3be50798f2e21e43d85077828601dc3c89075914a1d92839c8a70f1141c6456888aa0df1d5c3d9506d8c6241ae457886b915221aa119c7b3017a1d5c3c1422b84560084119506983ee08e2833c0bd0f824196452877aa0c701c4162906183f2091a442c8b30d4e1d763ae8884a0bf1bb48268730a0bb008c01b82289fc301547f04fd38dda3f4a82dc6ed0e311d8e4558763112e1c6282cc6810e7d1f6e388833f02ae0c1c19b47618ec21f6a82bc6e90a121c8282ac203040a1b8a3afc75f1141413682688aaa0a7055c19c50518dde1c5a827c6ed0e651f2e45487caa09b1d8c44b871aa09703ec0f750498e0a1b941a08720a08f1bb438d504585ae1a9a821cffd0071213e2ce847d109e208c25350418df21cca3eac8ad0fa940fe37484870a16154c09b84baa07b2cdc81dc35b160940e61b189c0a06f11fc253503593820d8c582503385fa08d418d488f911e1b32411c89d104540c637f873ea05f207c41ac8ad106940b641a88ad112d40ae07c82eea053149c813c6cd107222744474829915a20a2812c35306aa0c2c13847cd913a1f32811c2ed05ca036a810c209058609c280fc2bf04e1121623f8485079e00643f488a50e8d407639786a5203722ac456887ea0331c5c2cd847991362274427446f88de031c23c50178df20da418d501588fa1292809c01f006a0f72808c1fd03f60d5a807c35306ae023c0fd82c104e140361be835289e70eec279500b8122113c1dd841ea01301cc1fd870d07f100060048005000210d426483e9028a401e3fd900590f21e5a801c3fb200317dc30086e29fff033406980389ffb07f40ff86e29ff701cc22783f89ff31bfc381858a9fef116406d4ff58dae1b742774ff388963fc60e1858c9fdf10cc233483f914a20fa7f6c6e50dfe1c827f5c5a9089611da040c06d01ea02027f4c06d01013f9e07c83a305ed3f963fa88a510253f8e15e869c89e70244227841689db13cc36c84ec8b5716ac3944fdf81220ed47ef458f80e60ecc1fd458b8b1e035c2c54fe180da03dc0404fdf888e105a7eec44907f13f6e20286349fb31c642eb8fd79132215e45488569fab10142954fd38e321cc444b8fd1915a22aa7e7c11d03253f36379871a9f97122c24680389f93080415f824e9f8f15647e2c4810a493f0e67384fd19d5) (ReplayFast.packedGroup 6 0x166a90ec71102ae142c277521b8ab614a290cc8a10e35485e44c871aa42b1534909c18b0a814846361871aa41f17142e18038a41b122429f520b8db214fa904c089010e18d287fc2e321fd481e367872883c71a1406d41d383c6074c06d5205826e12ea901c6530e51480627d871a8c771a6431d8728a3ff09a432451fd84d20d428fdc80f107547e617486bea3ef07ec13851ef8112020c8f751f58112021c8f151f38c6e1c5c8f8c89b10d947be22f842aa3db1ce41a951eba18a47a641c91e791361c6a8f2c37d0e7d478e2da8636a3c311fc29551df8e121d128eec0690ffa4264837909f001e08ea8edc08b01da036a8ecc01f0451475e1d983f8a20f441c2f951d581e2474e02d80a4a2fb03ec8be51d18ee61fda8e7c3eb221601da29cc455037a13848de853903c61632867c1c301f6433a8e6c0670996224c803814aa3971b9c11751c98b8e191a8e3c04307d647168858078a387007c05251c1809e02928dfc48f0a7d46f629c8fcea3771c2439f51b981ea46de02a8fe8a36b06dc18b8142a367123c2a485710a7d46c60718049084e026a8b5c65322d546be3b28076a14f173c85351ad8e5616528d5c6e90e5146a604581aca34f094c83451a58aa61ca28d1c3bf077a1b8a83ec087055a41f288cc087055a44628d0d0750475431e18b90c720f208e28cfc1a90149467615d839d21b1466e1dc83dca33311241fd42938526029a8cbc86f107214928cac6830e79464e15d80f907420bba8c8c1f321ae41d411c50d981fa43628c7c06f0396036a89dc2ab2275463638485770e81462e01e842700f246268648098a30f1dbc40e8468a30b194433d864aa2470af4891511f80de447a8c1c6bd08e51aee35d8728a3030abc84f517f81b211c28bec5a903dd45ee1ca9179860a0d5a8bbc65905390dee1bd80daa2eb0aec0e690e09fef07347fb51738d3a1a6c8b8c5c70c9945be1d483e8a2db19f406d516788b2459a7fbc2c91fed45ae2e0864ca2d3194432651678e76452a8b2d1290305458e350861ea2c3109c04c515f828a41e411f515d828a40143a85159a2ae45628adc44908e145660768472a2af1adc39441ab81e206ac052515587660f728a9c03707bd45463728728a29f013c0758fe8a29b132c0a550ed90a643b28a5c2c90d394526251812aa28f065409e514590f219ca8a1c78d0ea145061d98400a27f00a4114513b83ee44ea14ac2950e5144f67fe8230a12f039484b513b8f6e097a89cc3a907d544de384873ca22f1cec1648394a22b20d42925105812e424c3ba50f58ed201fa877c3b307bd438e07880a6a1bb0ecc1f050cb83521ca21dcc3b9076e1b8a855c1b510a5425e351843908c9425638485770e79424e3b48076a10f21442cd433b81f611c2199c3330db60cea83bd09707d51dfe038877ea007111483b44858106421a119c0690465120e2418484915b01cc80148a981d244523adc43b0eb51d260358748914f039c23148a58112438a44ec0892209225603590aa912710f484948918106432a447cfc319e9222e0399116910f10d4877487d810643d243dc2ab212901de032807680fb019403e407980ca01e203fc06500fd06060428180847301a411c409b8106026a04ec08301390976043825c830702140c14185810a06121f6c06b07d90fae03583ea812f020c04b440d811210321f4c06b07d10fc603583f087df01ac1f7423f80d208fa11dc069047508f6034823c8297019c0a5414580ce05120a3c067028d052603381488287019c0a1440b8112102a04cc083013121ce22f842884bf021c12f440f8112103a437c89d111d219644e88649057227441547d7913a1f5a42cc89d10b1202e454880a8e9b22543a6478b912a1e2a429c8a521b91d1e45287469003229443947e7914a20023f2c7e70fc91f4e3f387d290a3214c428483d90a620f2416c8531059209e42988269023214c4084869910e21ba433c88710cd203e443880e90b7221c42d4759915a1d62430c8ad10d1212645688608fc71f8c43e48478fc62122419c7e3106520763f1881c8fe71f8c3f94303908e0c0a43cc84710f51ea642387a8908b21e4422483190f220c23a5c8a70e951fae45387ea8d9b224c36647c991221b323acc88b0d990c0e3e4830280331d6400c47558eaa00623a8c75100311d363a680188e971d2c00c47478e8e006289ac1b3055a0dc2834c06920d142060838067210143a622490e8a17f01c485f50578e06415a810c08f2041407e047901e9fbb01cc7ee4feb81f63faa20bc091082d02ae04580aa814f022c053424780e2091a20cc09108311076048841c849f01c4127424b80e2092a124c07104910936038824c84e3023c13844bb8dd212ea1fdc07307f5056e037815a814b022c05240a9811602a22f4c6e70bd1130637484c0897b1ba425e44b98dd212e225fc6e9097d1c8637287209f9f02347e74193811a064a1fec07307f90ffe03983fe87f301cc1fc4ffb87763fea040c053010103de07b908e9f9301c47e451338b860f12853c5cd00711f0e07290a68f731f0c3dc50c7836601a418b90c69fe716a47f951318bce0f7a3cec107036202143b288a50f3a0602200c073080144be32a829aa25b19ec3a147e1908e1f82895c55d16f5201e3f18806a25322943ce5127806a0f8a892c10f0071448e35982f2a243)) (q (ReplayFast.packedGroup 6 0x169423848d78e3a11fc9eb48b991be22e409288d6a7e3126437153ef90a216829f6c1b909960512259c4b30e51472e7ef882da4820f72266c6f1099a20b490c402980e6006c01491cb1d0d44fe00d913ea7d71c4419e53e98aa648b29f3d2b10d494f9638684f4a7c70a0c04d53e188f61b8a9efc6650be11d7e3af871ca7bb01cc03786dd0dae13d29edc6db09e94f66378871aa7af1d7c25253d5874643629e9c1f70465428615590a0a323094c8c853d19156416a9e7c6590e514e5e1289396a79b1a1c39f53cb81a2030417b53c98e2e4f1e3ac8896a78b1fec84c9005213e00340a253c38dba1b5c27853c18c4a188c2df85e8a77f0ac43d953bd8bc61ca29ddc34b0dc54ee6376872ea767034c01593b2a76f0eb420552d983624b629dac54b0e514ece3288418a763005c00391cea75f010c03c83d10fd61d9a86bc5b30ba908de86b8765046e214a9d6c2fd2759471e1d491c69ddb09441298eec8f8b01dc3e282dca75b16cc93786fb20e14eae3f583cea753034c0608470a74f1ccc9d2d08711694e8e14482eea74315343944f5f84aa094c7af539f926e0d6c489539d8c3208ba9cdc535082d43f63b587fb21f94e6638891a2a72f0a9411947498e9208ea9cac30506a54e4e0f99391856608ea9c7c4632127424c40b538d8866108420583cf0fdb1fb4402538b9ffe0fea9c4c45707f54e1e30292e0a70b0ed420b53838e161cfa9c0c2a901c2427a9bfc52103094df60d8810702954dee03381b90f054de61e186e2a6ef14ec2795375855608fa9b9c1b702954c5698a8670a6e31b8c9b7c4530c820f0c20c53378a0e4c640ae9336a6db21a441d536b80e2092401780daa6d3226442b85d4a6cf1a049b2c7070e794d8e24393618e221b8a9afc6c906254d762da85d4a6b71c2c1c08740a6b3070494d52818ab64a0436386c326af18c4835872ea503156c94093508bb71b1c25085daa6ab204442e53538e2213aa924c5b5249218c29a8c55b0a494d3e2da885510c218c29a6c65f0b7618c2893c01f224d45c6048808f22e14d2e16586a6a6933df47c5862d1f254d1e10685d6a68b216444153438a2e1c828d0d1a100ed4cb606680cb0122023c36b87010dfe4cb282cc70720b14d062118fa2a67f08642ee51078df608d4883533d812202342a68542a67700bc12353398a1a4bd299bc4870aee1c2427753359fa21cc2999c3cb0f924cc641384a4a65f10147e3532d8c9a193c328869ca657197439853118a924c42994c65d0e7d4c9e045801d011e00bc117829ca64b022c047829b052e196c97e53238de63f62990c85b0f9d4c06045808f05d24c0298fc72705354c76045808d0aa604dc0d6531b8de61c6298cc54f0a0e48b298bc675262b21e43c153138b6a175a988c091011a15d42a1530f880a18c2986c4050a494c2e048808d0a964c1a984c4050c6d4c1e2448544a60b22d4428859ea607472c14e53018cb20a6a97fc29d25fb0074017822ea5f71c643b088a2a5f3156c29352f7807a01e4864887ca5eb1c0c39052f390de22c2978c67b0d7d4bbe38185110e414bb615f820104914bae15c92e0a5d3016c05352e7840e082437152e58dc608241ab52719f8e13f42ac883724e14b8e04382a30f054b860fc8248a20310ec1d683f12202103a96fc06903e61d1a96ec43f075a17bc1f852db8bde0fba96cc10721114b5e044843d10a515be2cc856ea5ab1bd439852d381f24b460e080daa59f1af41d182f0a59b03e4965c1c301b54b2622b83fea58f0adc13882f30ca2191a962c6bd089211ca455c8ab112d4b0e2da8fd8a58311fc29352bf8bba4af67eb8718a577123c90952b98b6a176a95bd29b01b602341ab52b58846108478252b38d4e4ac63ae889ea55f0eb421d91c5a38a0fa2956d0bb0a4d1b1620b864e864303ec0768f0a86330c643628320a557108c04c52a98a42102a3dfc7e30f7d4a9e0d8810703014a96073843321114a8e0728078a54307dc94fc62d04bd45260259148a53b18b4339529b811e0b0406d478989461e2403c52998202041c77b47898f1204aa94bd18700f14a5601f8078a113019c84450d1836206048688144a1e743cc12d529380c2179c117529180c200e2947c1f504fa096a946c5c90f731c3c37142db85460b6c3dc825aa5170a8c0fa827504b94a2626f9287838a04540ad524d889e4932942c63325070d9c12c8350a50320f445a883b10d21984318927f8d821cba93ec34b22f50be607780a685e30be406282f0a4f70ddc93cc30506a149de22f901ca4eb199480e5273846a3e12427c4f90aba213a938c84d0b3949be2d985d6a4db11f427c84a6a4c711f4931526b89f249a62ae90b724cf1674932c8511169498e27c90b7094e208c45852618a9e1ca292fc54f097149762478540a4b71984398525986ce42da92bc55122a149561608394a4a7122425c52518ca21ca2927c3450e4149361dd83faa497196c39452498baa491e42c886c87cb195439443db87b6008c1f2524580b60ed41ee52438ab61672920c54b091212ea91fc899208d48f641088570baa1b1c252523b891212fa91cc6e70e5148de0c581aca46b055c38884f4a4671c4419b5231890e12f2917c8690c6d48b624384baa4571c440ab8336a45309a41ab522789ee16ba912c6610c69488e2e08646a4431b54394521f909a) (q (ReplayFast.packedGroup 6 0xeac9c6502181064e022b7c4370add3c860dc91cc9e370ac486348a9887222a23adc0e70eb53c5e07c943689a31bc42684f158caa500a023c04727c53c4e3309280933306d49bf49978dd24d8a4cac44325b5264e0719160931f03f4962498b85764b4a4c4c10721a1261e07e90d4930b038c8c54983855a096a452c43f1149227621d889c912b0abc44a489380d6224a448c03d112124e62a6893892fb152ca254979840650e24bac061283925ae219941092d30724a05496783924fd24b0c345268525761b4904092b3073488b49538a9a4aea4a5c1c322f90a4e0788292922b03b48cf487d81be21f247ac653244523762fc940091ab0d1497748cf839246f20d5c0570355190e32190208157196432885290156031c05480a71216008c20e40ab8cb21944294841b0832242c01180aa8a5323cc4a180a68857245421585290ca219544b545298856258446785290106022432c8657122a23541158f2091ab195c32c88d48a53245421588f50a5225aa31ac41b083212241da84be8a53195c48a842b0a5223d446787270106021c31a894b010a020c80f894d01b2114c2278271006e082420e818b0a823c4c78b8f150db223724a6c41b08320f049094635922a10ac47a8634929708ac46a8f1a92870084011894184e2036420c493f8e4e1cf43a186d9069a1502480c5bb0c6d23462f78748919f2454215852911a203b446748fd810a0224043883510c247d431b89850d8e14aa467c8cf11ea25ac053805701524ba439380850112195c1b08901127247d447e8871107a14ac8f0847b097e23e249cc18b0a85234648a842b0a5224e4063841b0832008c46888f3121602aa468c65901420d8c468493991ea02a405380210046107420c80d904e2242e3938907831623fe2a086e106ad235646a821b042e240247ac65912c1233e1b088ce91e703140638271006e1062294c42b122a155c29448f188b2239e16180da91ab239c10e88d491bb17bc30889589177115426b91d68a530d8c1b088cf0a52234432c88ba8a53237439380850112020c47889070cae24048fa8871102220f42168529078e0f2c47e88e511f123c646e8727010a0224041865b0cb226548fa8871102220f42168529078e0f2c4c3897511cb1224469c137097d233e4cc86591209233622f859a91831b6c1a8463586c618d2215c42b122918d61b088ba885710ac4ae865506c223ca215c8dd0e4e0214044808306c20d8c1ad863511e6196c466886d10e2226c408883d23de10b421583c708ba230446783cb1272234c4c9897111ca12e423d84890a56260a472c4f7129a411c4c748d38e4e259c2d781e509ee23d482388d29183237431a836106b623cc32d88cd10e220448f78869116620f404280890aae23044a585290cc21cbc4a189410dee15c449f48cd8112021c8fa9225132d23062ab88dd06c20d8c31a88f30cb60214044808310da21c44348859102220f445991ef085a14a4460866112cd2306460898b0b6a511c47248c18aae259c39793b90df21bdc466894d2092079446048cd92fa15c44c4463586b623741b08089010e233432d88f106fa254c47f88a110e2242c994863491ff155c0428089102220f48f7852911fe15d447e490b8dd61bfc38c890a92a7022404387430e82197437586ff0c6a242c4a3c86d11c7226c38c48cd86b60d8c46e80850112020c04389690c6e21b4438889b10b2204441e91ef085a10ac22e88e3119e254c46689430a560df424087410e1225e2467c8cf128e07944c548cd8e4e0f2c4a988cd130625c4a25c18b2831254e39385af09ee23d449c81e50e3a234a471c0850112155c2948953288e23942ba88e292d3021404480870d8e16ec2da8959128e1c1c1be873f0e82197431a8871102220f48f7852b12a7512c4c5495183f2091a4a6c95111eb144c4a983cb1299237646e865b11e9237646e8968a89715d44c2496b86c2241a47ac36111e923761b088f50caa25ac8fa85b510da2164a2388dca8930c1419a54478436175aa22c8590bad510e3789441a3d23f1aa1fc381270550f610c926ea8770ae412651c58066007c11747f98ff2000c00891c4a8730c8c1255437874607baa1ac1f904950fb61d483eca86703c405453b188a60b0c32286988e934ec43a4537583ee4dd292ec57f24b950c602e813ca5730f2c95c44d189f611f4268542f86c60d94586542d8e221c3c1fe4db9a4de175c2da8db8a857367c6d2865f1b55367e33286611b3d50a607a82f6a84f0d5c144900ea84b0f2c5595105807a4412a11d3450d4d50860f982b10471470607591c0a83f26e44e083cb1375507614485e7283707ec116541989121502a0bc6e3077250562e58038a7ef1bb49fb541387663f72a08c3ab0842102aa07c5fd271150363228418a03f080480f510581be4412a05c4510a761642a04d409281626c410d89c0a817085c10c89dca813266c4d5821d1339501e177865905ed50162a893ce8d2f072c1ca46958d2a036434b540384d20a62364c6650e6222c43eb886506361b242f954018dae1b4436e905527ff0ae412453fd810a041c0d8907aa6d31bbc2d993690e314f1e9e38718a72317bc9c853fb834202929fcc1a103254fbe9f788a0a7ef4134397539783e64e5a2d2c5a50a3a16329fac53b03254fce11485e8a7af096c3de92e291bf) (ReplayFast.packedGroup 6 0xc44a954a5189ee13eca968a50aa571c6c44c88571042176c2525527aa2e4fd41b1924eaa4b0d8c51b4a3ba3c60d8c436887110b22044a94889b1476416c51e5509aa2e4fd4927945129670d8c51153f586fa4fd43a0853528731b6c806524faa2e0ba412c950508062fe49278c231852478c43488b32872309c8a885490a6214d460e94b9296619ac30b8c20a9672f1437c87310e5e0d9c2ae83a506a6549460c543988060964a598c22a49f5414a28952713c231a460883cb2a56319c8a885490a6214d46269439249e13e43818c32a87331346088c6913c20ba4a8284032a122134a1c83a506a61b6c2ce81670aba13d4619543986ce2354a1c552b87961bb49b48c5d2a5613dc27d8c332a5b123ca6e552b8806485ca84c80b10425422a93c2e904b2100c8f1886d10e2216440895272a530f2c95c842d041a024c14f5527880609648f1886911660ba4a828c172a4e30548a885490a6214d460595290c2e303aa94c66b0dea4b5439783670aba0e941a99525180d549e20194b3a966478aa92c6db2a47059c27a4d45a6d23512a90d2c511864b6c8f1886d2a1621641af935d07962f62a8fcc1118ba54761e59368a6e31b9437f921322a21cf41a4853126e1546e1c595198e161d02a8bd451258a4d0c12c94510806230c1ad8363141a280c8f1886d10b24ae410d899eaa2b380427c8dee9be3380c27c8df0a68751449a155138e06544628884eaaa1f274c4eb950d87964052a85c9d313ba491e1e59246aa1312b40ce842caa0f0c1494655058776113c20c5487a90e2832a28c54d03165142a81c19322f54f6e4608740838b07140e381cb27b60d5a0e2c35106aa1b6c0e284f4949b13ec5265501860a0e241a85027a04e4d42a7fc35729fb0d440e38192a9f7057427654f981223f2c25c84bb076a04cc01c54c78aca1492a5ed4c12979449606b8394a05b19842b293f69bbf40b42954d2f812212e425d83b52249348e2ae8dde98f734bc6a38d391a4631ec23f94c6a43f20dc90f524f89ee493aa7bc35b1a4d53d627f8d94a3e713fc8f94d4386b6350aa79c35b1a8153c617e831281a700ac06954ef86b634da6a5c35b1a9553b61ad8d48a9d70d6c68854e188fe5382a74c35b1a2d35461ad8d50a9cf0d6c6974d2b86b634aaa72c86110fd538e37c83690e61073e0e780daa45f3164637922f18a1538638d8899104220dc25391e1024205fc0d640d381a6107aa6bc38b29ad537e9a8855b107a22d439754dd8e1a13aa9e3c5bb0dde4f1aa6dc50d29b31c0c27554d78e161d12a08c5bb0dea5042a6ac82710b9534e3838610a933306ca4c8c22a9a3277c1af8be4a99f507445854a589fe3642a22c6f50cd6516ca52886906ce5112a52c47f0b761bd4a2d886d10e221bc41e82fb294a4782a66c89b208d532e19b94c9838a04540c954c79f8e0bf42dd9026a98b1b2c25354c3a05a3f32911c37d244553061b194bf86b62852a5ec9e506be2faaa5dc39506a552e61bb9394a96f0d8c53754b591321c62a4cd499185152ce3768946a96331147898c6ea45f48bc9a854af91361c72a56c8990e3952ae27f8fcca953523ca1b54a786ce52960bf8352a9470d6c68a54a185f60d4aa4fc86b293b2204352549b8dea19943975499984a3c4c60e549786c628b2a4ac5b5288d524e10d926e942303f417b48c39422230aa48c35b1411523e1b1835b142d3686330866b1b41523611a831e9e7f0c4479f548b81c61212a44c55b0aba37026b1c4fd1ac5521e2da863706c621b4a0e8a14a8d71c5c23f946aa6a311fc9a8548597be2f6c5f08beb17da519623f93510dda5192a41c039061a520624986e2a8ff1bfc8ca547d82a213d2817c47f205e4782a3dcc41189a319c634847f09fe4d44817d02f0949491e2da92470ba951e69039194a8ef19ac7e94de98aca37a2a3ac35306ce4f42a39c66b27ed51c6335905ea8df48f444c546d86c627a2a35d02d26a149c66938d4124e2347aa34c0e921d9519e011822ea8cb40b438c522f8b6a48bc41d546388a61afaa30c7070c39517e27f84aca8bb0b9c14f44798b4211e438e53ef8dda4fbc38b5247a48e18daa08d41128b522ae455871aa8b716ec3358638a8b319849fb54578aba1672a2ac1fb0bd1514e82387170de230e26cfcd9f1b4d486641386f1243151462a086d30e51513e330905ea89b413485b544b93c60d7c5f4544591661cc2a1ccc4d184631a49358c32922324447e6543793ce0d7c5f64f45844e17a279fcf3f1e8a1cb47a1541d9136416aa08c86f10d9503633292d4a81706f406d5401a802500e1b1835b141550064ed835f17c14fd69038740a7c70d8c52953df86c629129c7d44510d94e3627f8a2aa7030d6c67a537f86b628029b1c6ed1fb14d0e4e8932986be2f5a981c2b705ed4b6e5f192d386be2772962d2c506c60d6c50252c593aa0d7c5ed48c393c20d7c5f348bd918622f295dc4f919cd4a0627c8bf2a4471d0c3a087072761484e37f8740a3eb13fc27c8d7ca3df1afc16186130d3d47360de81ee91870d8c1ad88c294230d6c1b18a108d370b0c34d51bd89fe13e461b519fa08e3f345ea518b868e3ada8bec4ff180124468f88636917b22f41af8910a2c3039c9c7513180c244c283ec1b320f944660d99118a22f114ca0650fd8e464c0a86ac6f527bd434607390fca18f)))) (q (q (ReplayFast.packedGroup 6 0x2beca8e8b069283491c20c42098412241c2988941138226ec4ea539d96e60d8461149c1928214c41b1881092830824483853112824e74a5f85310412241c4a0939d1382184c30c952d2a5f0d844e4552d8dce1ca429a835506ce54a61b09477939651dc4e1547186c251c2a93ca3d20da28d2a38c35b136927062988209120e25049ce95052a4e4e741b089b9138227244e5835b22a226d429a927b28e20d544d988af06ce1be4398866b0c2e270aa93c361120e26e44e089cb283e1bb49b489c328e2226438d84f709f654b44de547190ae21c29cec0910806279c4d889e1273a1b9c872841901b2184c4ef866b20da21a445992d506ce409429a8728a73b100c4f091ef93a627741e585b52a16175413f91ee920f153448349418a6225049bcc36328c54d4e1e0937892830d8c4a04de789f613fc6f34941841214c44a093530c3250ba9a9c365161e48e42a4853516060d5430984ff06ce51c458350e5806e008c872524781b2031c9ce506d8b7619ac3184941841214c4201894126a614d41aa835706ce0c1492385b506ca50bc5878af50df241b433595238c2e2c1a9a9c9410a624544a1749418a624d4c2a492470b6a25041e58365161e2c0c27f9354a6a7082429884030a521ca436a8351248e16d41b3894107960d9458786ed101a10a422e935320db41b439853538cba0e8435f480d901a21642ea524786ca2c124a0c36515f514a61af9352882325044a18529203e02444a6818b01b2035c2088fff0a8206b481282070db205740b781dd06720e52104c5310412491ca918bf0aa4b0d845b95523a8a226ee1b089ba965f0d6c1b08b2ea48f0d8c298820910230d9457e42098a62250410482590806491ca28951728a22044a4691e310da0d8442c89b910e3502495c481193a626c44ee83cb23c60a1e436887110b2204495c82870859545e4f094bf86c22712a46c3611381491e2988941041209642018363248e518e1b28b08a48f0d94582924715f550061b08b3aa7bf0d74584539d85de28ea9a9c36515ed25060198035128108264a18209006e43961e183b527e5082620c8fff041207ec7cbc3dd0bd118ae02c80a48a630244a2885310c56454429a835506ae0c2c18293531f2e51fc20c802b004643fc9ce82989f2f3e5c8728394a6a7030c06b8419004602949ce829c8c5718aca28935327ea4b129a9c62b28a214c487292c4955f086c557462ba8a218ac9fa88c30a6251447cb862b27b60e3c9ef93f52a364d9c2019353280228544e78a0b141e27a427f85bb0dde0bf438d889910d62234318847d0cba44dc5035401a8a24d4c1ad89d0a7bf02442a49479083200ac87f91db05354d4e31593f52a4523065f58be117c62f645f284ff079651bc828462b8c56514429888c09223111c2d748c1a1ca230a315c62b28a214c487295272a0a23044888a17142a280c5058a510d9e1b9c50685b507964d5427b84fb09d6281a488d51714a21b3c373835b13ca4f7c27b84fb09d6275a0e2d35303892306a28853121ca3e5ca93950506be23042a48a5111fe1b54373818f06a20e541b18beb28c613dc27d935317b923061af862b28a214c487294be838b07142758395118118aea28853121ca230c298945121ca165ca008f972a4e5414a919525142e28544e7899f0dda13fc38d88971fa21f5448889e9068e0bf43158a07038a0e541a886db09ea184c09f948d141d3e5e06280d905c6106414d8023014918ae7e886ed08fa15743ac93b90c563e5a872c2e914760a6414d841900b200dc05280c501e247e4872869eaa4f1b8429e835692232854376830506ae0d4429e8367216e1cc4503866b1222283aa92d52506b62792a92c4ff06b6279c376871b112e3f44a9289cd29c619ac30989deaa4b0c141ab83510a7a0d9c85b873113ae19ac48889deaa470d7ca66c36317ad5076a6688b0a8035144a0e9400aa2f282ca84c35b13b552fe1b18be0a83b51444619451297a514427f94bf283a4f7e4ee89e727be274aa5fc4ff06be0d8ca31cbed17c64f7c5ec541d86b6283450b8a0327bf16d49b8c3cb26ab17547eb9046a3e74ae48f7d35508592446387815709e914c6a2885310dce29448f7937127ea4b1446194bd26ce546c12c840327be47cc4e689db1222277a9efc3632a364d9c12c840306be53445f08bbf122316ec27f8910a3df14c43738a5128a218648f793dea823309c9f7c363148d4f7e9ef92c4a6870d8c52151efa68636a4298934317fa1b9c528945106c629c452d84ff11860ba451d91ef08ba4fba9a1c5310dce2944a28934327be0d8ca5f825908060d8c30991f3a3e6500e1ad8a0ea3e716ec37791f328054d0e29886e714a24d0c9efc2e914760cec8f7524f93a60d7c5ec4a518a921ca251dc44728c528c624b81910a8114c612c94510806545c9fa924f2a1214c451886171ada478c1b1886d1486269442c94929463514429895092a2e4fd492793df27ea0964a28840323c60d8c4368a49283a291a298d5092a2e4fd492782e904b25414a2884031476454429885352972185c5188363144d28c68f1836310da21c44348859102222cca948a3d13da28d417e86f90cd65044398847d06ce28c41d287032a4528eea84951727ea493c17482592a0a51442018a3b2a4a0f2ca938a6f14e21bb49b48a6714a21c6c44c8821095a) (q (ReplayFast.packedGroup 6 0x2abc6948d39a1ca10724dfc361137d34961b089e68c73100ca8b863929ce351c69c46398806545c31c8d2506c21bb45cc89b524f3226482d49b58b7611fc41b886b111a47844da945a8c73519427f83610dda2ccc5c685bb0cd61c6c44c889710d63f4431c94e30e62096458d836724f1545ea818be126a2156ca32883d18c234ee45a944497c3545c5f04d29841234ec55794852ab634a469c82090806184c6c48d47a6a2156c41e88b5288a0d6c6a354458cd61bd43974d299a52082480584030836107406c83c10c263494aa484f709f6363c6bb944504b20712aa4d04706b62264aa48d349a53082420184ff28ca184c823889910d60d6c8368d28aab7521455782090806184c6008bf709fe51948238c3f2a922262a42cc0327770d6c67b4aaf8412100c55794852ab64eecac195852b13561c23f958906c229baac4c5b5107620f443491e306c2096493d8b2705fa1be43e4558786c22e4aac2c361174d560e20186ed2af255f4abb9582a7930bf49e455838b6a56061b09121150555fe1b08b88aafb0d845a3557b879648f2abcd57328ca0d845cb557386c22e2a9ddd55b080655cc62c8c4518a248bc2da847f26a2156c12c8839107a49ec45a8bd320821be41b393bb10dd55de23f85b50dda4d442ad8839107620f44378869116a0bec8f19283209d55d62da90471132215c43585d704f6478aab9c6ed0806559c2da937128ca2c0c54e957184323f629b8cc3b181213fc9b85567987a5194624555baab6557cab3956b86c22ef2ab3c47f2acd55a61b08ba0aacf55841b08ba116ce13fca9a556186c22ea2aafc3611729556e62d8c4718de314c23f84ff182e54d61e59535104a1292a42caaf0412521259ec3611679521620194f7290a554c1ad8361166a519459e555386b6552e1b08b32a90b540ca42951728ca54761ae8b0caa2f0d74581550397be0d7458054f7a9ba2cfe1ad8361167d5376587835d17d92abe1048aaf1a770ba4684ca3b08352abe1048d09155e34eaa5dc36727770bec1a84aaf88064eec5578d3986b634e2557d4f329ce4d4441c885906b6341c55792b8a7774eec1ad8ceaa8d70d6c6994d2586b634929ddc6ed09fe51ac9d9d4f70b6a0d6c9b88cfc9a773424104900b0806106c20e80d9078234ec62c8c15188a314423f922f101e096427b81c5237934ee5fb86ed09fe34ec2da946b1a874dc46044d3b89fe1bb4a358c3c9a1308249d984031aa234241ad8d3a9a13350c27f835b1a62342423f880ea76708242018c5b188e31bc629847f09fe305c407c3cb094a209442d880f10d24ae421691e3041a024c12c829ca6df00dc1385247a48e106a994c45323f2230a8f9c6db297526d612c89b4966f4394923841e929b0d8c4a64a6f97264d445cf494d8412253499449b582fe0bec1ab494d832a106c20e80d901ae111c2298a3b006e00d48fc827103260e841aa480d8326203249fd06d187e4d44625480daa060d52104c2090e4e203449f9553121623cc1be92c4927f24fc10486592ab620344a68659137525361b1893f84121964aad880d10e32bf41b289d4901b082432b86590e4e1c8c201887126ce47cc485893f101a0d8c5308a3714de5474533480d901a278249fc20910e21c9caa988f306fa1c8c8f989b526de0d8459b490b8e4e242c4a68453127d2cde32c8b3706b62cf259bd3670cb22cdc1ad8b2d2a3a2ce259bc6570cb20d6c59b536f8e4e554c479837d0e4647cc9b386570cb2100c4e0936f26f30d745f5536fa6de4de41ae8287139e478c12c890aa6f3274ca98890b11320964aa5536f86ba2f8a4e0c9c1161923ce9d9865901221d0c9ed84530d0a23cc06d51f38dfe484ca3f873d08324dbc1e093bb0a8140e612c91e2936b0824438836306ca26d2518c37d27b526d632c89b5161a484c1be8528936b196432b9367138121c610486592ab621c4a8b865926f121c68f9836123e6082432c955b2abe40e4ab395691396082432c88710c2e2722438c2090cb21c8c9d9872714620d6c4da956113661be417e83cb0b6a5414a95887110aa21743ac882708f611f425689bd09ee5372438c2090cb2195c438552b879616d4188952b2572127c838556986c647caab3c2090cb2556cab391f2a073082432c955b23e6195c81c555f8cae1964201955f2ad60d8c4e19569139555be182927b06ee1c141a0901f066955b610d8a8caad71964ab3c3631371557e32b8659207147ce10486592ab6195c201955f2aae559c1e5828723c609fc13d91f2850f0f2c1435569a0da21b442c8870aacf0d944e9556586ca2732ab1c35d17b155863878091297249ec29e894325ce541c01c555faaaa0822aaec55d0e5d556e3938411121555661b289deaaaf0d944ee55558cb22be2aa9c18f071e150436c8740aaa3212444b554f8b661bbc7ec554d85fa1bec3ac554b90d6478aaa4c86b20d9551e27f8a20aa8b14f43715543967a55061b08beaaa7f0d6c4ee553b86c22cdaa9bc35d17cd51c680f9448a7eb0b0c1a84c5d8cd6312a4a0c6ff0e7914c68728940841314c41048c5d2a764fd4a9b9470aa7b0d844da553baa6e4fd4a9cc9b106ba273aa9bc54d28f2253262ec53104120d8c62e553590b64d7262ed3f50a5120366088b0918aa31741e580950b66203421655338cba18c2a98cc0f2a5b1bbc38c49c1960a) (ReplayFast.packedGroup 6 0x8241be874308a6106a298c657024e546c104841b083a14c406b9195147600d401183c3076a1c242f4815b068e020428d8289167a05f26cbcc7b0a51350e1e095108a5314a4a9c4c7b86b60d8ca9e49b586c65232460c37d0e864f6c229868526de107a055c1272a364d9c10484030836107406c80d708a64654a3f8037006a1d0c36d86cf0dd61c241be88c1136a1c9c32c80ab04e20d5c0bf81931a8631ec5ae84ff09f60d845be4c7b86b631ea5aec36116ba226438b8b652b0e352e1e5902e96bb20dc8f08b5c9a8727146f38df0938b0d845d394e1171526d6104812726ce106ca3f91950db61b3c375870908a61d0c1be88c1083a00dc0118403147627144da4d41834a0a724e2d51b232a1c2437586cf0db651fc06380d926ce0bbc3948555045e271414e825923c60d6c43688e318f526d68ca870906fa51fc4da4b3da32a1b6c09e947903460d5a4e2c1a505160d5a4dac35b24e234ca460c41d004600dc46089b506ba27024dac4030cb21ca42aa822f136a16d44e2886d23c6096414e81a506ad271644d88590baa0f2ca988c14936b312462c8c3d185e13fca20493f86c6270a13fc36106c62712093c209024e196413f841b01b2107401b8271006a035c0f581df101909fe093865904fe2ff441ac361169d09fe1048127083a106c13f86170cb2036401b82710cae100c49f8835167a16d46a0956f06c22d1c23f89b516422e6417e86f9204d3506aa989b506c20d6c59c4b5d86b62cca59ecd83136a0d845d14a6197ca0d74583493f8cb218e6601828786c22d5213fc209024e195c32c840304fe34a46958b3d18aa51ec1e58c1084ff100c10481270cb202ac32b841b08a610741da8023006e08c406c82710e4e24fc13f80d70e460a1c31c927b2b121bb4530847f2aee0d842da8b5d163a0f2c17e87592a56207c2554a61aafe0d8427f86ed16b62c6c1e582fd0e3654ac44c882128bd18e601b827107860f04805863914ab541c1ca83510db625361238610850f55e4ac2427f929a09fc6288c15161a3114917855b079609ec7bb427f8b6a29549b8957718160f2c14391e304f609fc78f4a55960655dc580494daace316249fc403129a106c06c841d006e09c449f94f724f6557cab4956b101e13fc1b08b290de653824a6cc6f182e316c6298b0f188e0f2c27f847f094a0a1c41291e310b609ec95c493f86c60d945874127927e18641048a55127e049c4a6900b1a82491cab781e5083610744f089c514c228dc2298a3b006e008c1da821d079642fc11886171eea3de47ac85ef14cd35061048a5511fa24fc37281270e521544994841a94ab24fc30c8209024e24fc805841d006e008c1e083b5045e36ac6c28bfd1b3229546a085650ab6544c6f54d419eee086c55f4a558796357249fc94d024e24fc1048a551a82491c0f294be9a83278458481e52a6d2956093893f041223f420d845323f2077c461493f824e082449f8a549a7b1714a2a4a55880634a46958b3d14aa34aa59ecb3d1a730d845cd4d2b971e0d846204d2998d2341e1b08bb6967b5194532c361176924fe10481270836111c22991f9080624fc5328d2b29de24fc532946529d929966208a5598ce5194626493f9a9631a2093c127129a08248058091080624fc30c8b3d248e079420d841d01b2035c01b80350782185c138819329b650248128357073e1b6c39084f714aa16d42eb885510ba218441395272a1e54d423f89be94ab299452a89b514bd2cf6201841b083a036401b861704e220d459e85b506c22d5468383cb0baa2154430906d1699341e5ad89b516bd2cf66ce8d831b2e26d623f85bb0cd61bd483689b510da22bc43794bb0e6124fe09386e5129a082420187290836107406c80d7088e114c01a861923f224fc2a8937f2a152abe1ad8a0c927f100c20d844708a647e430b8835277624fc2da8aaf07960d6c2ea885510c241b46774aaf86b6338a49fcd8328d64d4441d886906b641b469e483598062fe441a885526ba0f2c5f74835906a218449f45bd873a3d9a093c209155e049c69c830f8dce23f439485510836107406c80d708a628ec01a83c3076a47e440682890bd1049e1048aaf11fa253418781270b7923f6223841a824f402c201841b083a036406380d708a628ec01b8035074e0f0c13888fd024e25140f2952e928b0d6c59e4127928a049c93d90bf03ca064c1ab83550db60d9c3089528824f049c27b85af0aa220324a2c2ef03ca26fa47ec80f03ca2cfa407c361139516f61878aaf129a100c0ef91ef13610c3e557894d0412203c69484030836107406c80d7088e114c01a83a723f20c3ca73847f06b635046838a152a6a1544913430f9a86049c27b85af0aa2203412c835b290d049e23f86ed06b6411c8f38899112e20e441088fd0a4a47842538567024e048c1878181111a1e5c2de85b5128a1d426a1d3b309ee16bc2a894909a53203c557894d0412100c20d841d01b2035c2238453006a47e4a8585510b5e13dc6948c59188a305423f95349a53350c694550b901a0964a854d4388fe411c44c8821106e129c252852523c2040c025856703021e843c581289a5330f44ec85b50aa2489c6a1480f955e203c1048d289a8f01841f04d298836111c22991f92775203e4a6820913ce316c2a88c4708fe100c20d8c17088e489c4074aaf8412))) (q (ReplayFast.packedGroup 6 0x9ec5808fc715fd295606b840303260d5c12c91e329a221b444d952c8a530ed41e08a0b076a0f0c01a80d7032614a432c835714760a242f492da8857203c20e83b5078204240558a551416106c06c841d006e114c223831d04e249ec1e1803501ae402c04884030326409421583671746324463ed559160d2e8e587836513cd2956084880f083a0ed41e080ab0dd2282c20e83c3078200d401b841b08a6035c06c900b0806064ca1b894729a2541c8f9894c9417154c469466da03e0d42215c2210db618444a6901f058a0d52110c35706a60b041384109901e02ac505841b088e114c18e81eb1182107401b841b01b2111c229831d04e249ec1da83c307820e9c01187c901a6402c374840314aa154ca7c84bf0e5213dc090842b063a2e8c2da831d06c231f437689470e36448444c889711361f2c43587d523c618c43368ca505fa223418982150442096c3dd87af21420c7c03381090e9932965908b1b163a253436d86cc98fb0c746a44ba3aac21bb438d83611132226c5c58b9710d61b3483686db129a2e8a52ac41b088e114c18e841d006e036413883c3006a035c805809103264094a5c835706ce1b6c4a6844708a60c741b0836328ed282e40780d301560d8c20d841d006e008c52a8c7b232a1c2437584031416154ca7c947909ee19641ad8ab18e3622641b08837166a2ccc7e38b309417100c1ad8a0b14122abc5034a55901e106c0558c7b101e10741e183c1004600dc20d845301ae03641b180d3201602ac37484031e3e16d4652855329f213dc1ad8ab10dda251c90b80370dd221ac8f1825914aa33ba558cab10dd61bcc371830518f92ac68908ab09e3f203c20e836301561ba478f855306b64f3c7ac4eef9f1a09547774f59841254ea78fc40306b6282c5068a171412184c2ad8127141d37c61b08b2a96730d8459c4ca58b6a0d6c6528a169bd70c144cb4de386ce0d5268cc0d7032531ee2a78d1893cb471440649b18dbe0d42407c0ab0dd2152c4be87290cb2203c4d8942f13c926c640780ab0a961ba4394865912fa23ce1b1952e901f02ac244854b0a82063c63d86e90e5223cc32b865912fa203c6f589b113ce27742018de31a8937ae407836501561ba42a595550e51378e27b957493370864553480f98f602ac374854b0e52195c32c897d06c6203c376948d0b6a0d84890899a901f12242a58541031e1ba439488f30cb225f44074d4b9fae1c5a53ad12114e9352659486f322422a326a2c54b091212e492083b500be0f7a479c37d11e534f638686e29943086454e4c7b994202ac4be8c7b194202ac4be85289a33111c28ac5150b5d32963768ca49a2f0c141c38350994b44844cf4ca1815631ce374865927692cf62a5848900c2017425f46cd8ab620e4458921b061f529c82742098cae4392055c0ab061e4e7410480ab061e106c2298447184619648fc94a2861f0c3c0558209167a2fc420d84530c2e111c18e861928fe100c6398ca120da21b442c86cc99430d845b84c918cd641b483592d498e70d845bc4b3d81562cde5f8835b19c914c637283050e0a1b8a187c209061e1f2429849d59a7a09c2408cc1b185230746a48c208f93195c20d841d088e114c8fc90e48d9b0d845b7949514f914c61878b3d0156082480584030836107406c844708a600dc01a802307860ed418e827124f614c4366831d0ec30d845bb46cd888e114c18e840301b249ec29880d70ec207940c983570db62534366476188060364223845324f614c4063831d014e08c43b086f3088e114c18e927b01b2100c3e4894d0db61c341ab817f296a20dc408852b06c212045b4481186c22daa3e4c31d0d991d866528caf192232846518b17043a156c7bd8f77084e3c92366c36116f2251c5b84531863a306c6138c290dda20444ea81e5183a156c0938c21129a1c345578c18863b19648fc430f815614c41878d451a2e02aca8d8c7305fa4d9c68985bb04121bcc68684030836114c8ca87430e120d9c68584810f921b343ac883d0ec2225c292831d098e1c5a187c0ab04122cdc1878d451a1a3464687855b0806184c0938d129a93156c0934b37815614c459b8d451a32345c37685b522422aaa6a2c35b0a61251e376894720d934fe182835896bb4af49ae4b37815653ac2984aaf89fa5102187c657061e2cda298c0ab17e1049e836906b288902ae1048127167a02ac3738657166e1ca420d841d01ae465451d803507860ed436d85e905122abc29840ab824e08245ae80aa938354dc58440ab8156049c9b38b3d1382352469f8d05079635124e0c12726ce02ac1ad8c552a3e319a055c127167a08240558d4b13821b9c32b8729083610742a880d7232a28ec01a83c3076a1b6c0c994270bd1352e1048b5da8fe106a50ad33110b9270610480ab11fa049c20d841d01b2031c01b803500462854053827113812abe2a8819306ad271623e8de29383465437586db01ae100c4e08aaf0e4e16bc1ab84f702fe064c5ae89c4955f2abc63d49c1a32a1b6c9b38403138237ac39385af06ae13dc0bf835d17c62f7c6a58bd89bd714a4557c55128f1285609382090836114c20e91950dd61b3c36d80ab212a00d406b84030cb21ca42a8819306ae0964a90835b155e478c1b1886d142a281c44d9200955f0d8c5574b378cae2cda055c0ab0a6318640938531167b) (q (ReplayFast.packedGroup 6 0x1bcc3778cd881a32754068826b29210a1e2a993bd050d541e22f8beea9f331a42ad8c40a9df076c97481aca9db13f45f954b5988a13f461554778dfe0df4a00903108b21634064947691cb11442298940850f154c4728286a6e31c5c45088510b36117ca3d4287a07e0a1a469c35d15e90a1e2a99371050e234aa2ad56315f535ee29284d982fe52d2143c55309b247e414394551af62f82a70c5bb0cbe18ca6bdd47b1af62702a6dc6f30de22f1aa2ac6d906fa5154a0054d995f24fce1ae8bd6a05b2bfc1ae8bdc89b30a1c2a9902d09124c2c4be818b097212fc2ab854523e613dc09d84510b2648bc26c93a504421b7c9f98bff1802300ca2c8bfca05b3dec81654d7a7ba311c2ac8c38a7bb15742ad8c2a9af72fbc5f98d7b17e940b681f902c819f033c2c893dca05b04dc81654c19812156460354b195220d74539547b96160d745f454539822514c604502d83ba40b2a29d0c51faa301a816c553240212fc370947b02fe130427b8287205a514c6358c67188a305420294b0a8a711eca5f889928a540b661d8c2d189a314c628902d189d52fe41b94bf06ba2f9c5ec8fd517bd52fe5848afb1faa2c02143c2870aa64ef637393bca9770d4c1aa808f243d52d62ab9486a94f02340478354a94711647f85491a43e00e40c48220a91f031c2c6547187161c2c336835102ce51c2952cb93218a2e1290fc30b061a00e28d4c08d235131d604492a495630ac48c842878aa6239414344db8e361bcc3788c74850f40fc7bd8ab1050e136c2a984bf243e0df40cf948d86aa0d4c04786db28d551fe06c80c705e52ac6a3f828709b651541be835b128a3f0c558547f8aa651fc469521fa43e12e2a43d43928012ac663886f3156135ee22f8d7aa8ff154c14386d92802121c26d81371ef6130490fc4f7243d51ee09b8553035a08840ed8021014d487e4a2921f0de60d6c558c3611eee2ac459984051659487e1ad8c709af7101490f44db8aa61b9c182838b0e163c941a8818709b609c46bd92e689b70e2c18283510cda036416194d728aa163426d84b8a8f30adc1385477839247caa2ac48728a951ae1be902506aa518e161873ea8bf1bc43798cb28cdb0c141c5870b0cda0cf2a2ac6e10db20d4c0e494418b1a50de22c873e9af71b8436c855307160d4480f833d289205ac6bd541786a2190c371540186fa1d02143c2870912154c0c5854512fa114498591f3207e164a994c66108be4ca29f9c65727e54f9e1da8418a76719849dc53a58dce0c2c2e286e2a6ff1014789536786c22e7a143d367050d3dee2a98f7aa43f156490f8fc6a6e3154c27b8d7a9b0f117c6c34da788be369a9b3cd23240220d49b3957ca6df4f9c823536786c22d042028f1316a14a162dd866b250a4b5228ad03f0a2949de3309276a66319843525329a74a4ee296dd27b0e1e407c95c52bd8aba346a95cc377067e5122471c8e3110549c62b293b8a48f4acc82d522f890e142425c52278cca1a92911c45707f148062a991f98cae48e28f9c0d5039a40925d6c55b1e26049c5d651ef84b2378a872c5650e5d41b67fe8228a04f0d841ad8b34901f1c141828351203e203a7bdc5171af53c96182838b06a53376182838b06a131ee22091c6954315342088906946300e41859416941749ec1bb947093c3156ca4d493f905620e2460d22314610f0e37686f319b909fe055893f0786034c49f841b08a6111c13f831d083a0ed41e08a0a84ff09fc069893f083a082462a80370836008c11880c7014e2c246268c4118220ed41e080ab13822304634855b15421c9c25f8365026e2782550c6e90e52154c4f08aa1012a0864792427f84fe24fc20d8453088e0c7420e83b50782034c505c0ab1416230a13fc0d3127e02ac63d827e9ef30d6c6784f7786b650026bdc1370981324613f8c90927f02ac2a5897d01a61ba43948659127e3246a3189e0927f1ba42a587290cb225f413f48fd844e089401c451589fa35ea069c0ab01a614542a785130b5e111c47e841909120ed492f451581a602ac648900b083610741e086170a2a3ddc2a9844708a651fc2018f7b1ef2111c22988f3127e0c741ad8f1f86c6280249fc36108063c7c49f4f7b98060d845aa831d291d297e1b18a5e9eef324405580d3083610741e086e90e52196480586170a2a51fc2018f7718063de65fb8bf50ab6049c5fd4f77850e348c78f8f7586c22d327acc36117193c7e093855b0aba37b61b08b7a9a930d845cc4d2386c22d22652c55b1a45324605580d30c32145c6a248f386c62882407c343289114a610e821b1505145628494d881a702ac40780d30787153c47e851481a7034c600880f08360f0c229874306fa034c05586e92982154c394865912890f0e407841d07860f0401b841b08a60364069900b01561ba42018529188a3144637855b024e31843099507129a31645e986db0e1a30dc7e3883b107a21a445a91e325064102294c80f083a0ed41e080ab1416203c20d8453088e23cc18e852891e7203c05588f318f710741e083b5141523ce06988f294ab54745f5452981a65302215c21d04362a2a084c5650ab637b2069c80f0156042420d845308564d9c8ca87430db61c241be8c7b083a008c01a80370836034c37484030a5216d452a855329f21ca427b865914c2414444c8be110ae20dc43585d723c6) (ReplayFast.packedGroup 6 0x10462a6818b0822150aabcc54d031648542a291f3292155be2dd86fb0cbe559e11a85f2aa9740c422c9212927f24fc267553ba6da18c2a99c037093140ee81d9458aa3f0d845a5459f8b3e4b02a6ec0d114a94c1e2a9818b260d295652a953b17c553661ae835b160151deaa58bdea8b340e49b8c35b16bd40e66f88bd6a05f10141e590c3205e20940bf886920720d5a81dd48d03164dc2550d5532a0529561ae903a92170d6ca2a44e3965a0d845ec42878796430ca6a85dc81a3138c143945901a2062c2a68aa123e607744858a54a8b3062ca4694d8a8a71bc48f5537981ae11c2271c4e3050e0344a6c937191aa51da994c65d0aae2502982c0d9058649d2958c18724ef11642c65275a37616343a152559112166a883c7070e7d413695886aa975b1a9c4408bad10fd2eae228841a89c72eac271500f85a61a9a789c3c7278135be24886e2977719849234bb3a0e61fda5d6c86b1fa24a125d5c2870c322fdc5fe8bf518062d8e5f7937f17fd2d8668d835d16f52d7e1ae8af8969b117c5a8459f9072208c861428781a254bcab78d230c321854143818b291a2a842ab859f06c22d7c5a8845f16aa198480e86f516992d7e6d38bb717662c8c5b08baa8b3f0d845a042878c321854ab7828706c22d7c5b186ff06fa500481885570cba2d4422f86a50b3e2226428888896c72d8c5d68b47080a3c4c5aa4bad97762e442028bac96c7369c5db8b8f17662c8c5d5855b16c31be493a4b5f96ae2d8458a8b6316b629ec5af847f05fa16ec32f91069a77117c6794c6588be35ba5dcc05b03592e7633094e294ab275437086db0a8a11442c984190046556c288816f0e4127561ab925506a5250e41e8d3a921703441a1818b050e0344182870513aa178c3908171201d203e1c5880e8953212443f40d189c6062c5ce80d1161a12a4a4693788953138c0c59561173a03446358c51182a117c6338b0d18de2a843308557095252e45e9956311661d7435482d3154912a65ce8a5501a30a1c271818b2ac22e742a68bb918ca4974792948d29b6545c27f80d10aae4dc4a2a40d18316547c2a6854111fe4cf42a1847b092a242c4a1953301a204841e384a898cb2ee414384e3031655845ce8aa10aae4c14a5c927709fe31948269459182e2f5422f86f320314136a5c8c110786559a632c18b2a3e153463686ed209a3194827944527720d9c9948c5ea4ef155c6028c23185249dc61253058aae53744e0945524ee51ea5dcc287173a45f4271818b260a52345dc88b111362e74a5c8fcd17954c165ce8be09773138cab08b9d189e3134550945318a52e762719561031654bca5c948d1542155c5ce936706c22ed45b28bbd17722c9c22f93052ac7198437c872ea6530d541a9865d203e1b8436d86112a0a15125cec28709c6062ca97948d1542155ca5c9561173a0d84ab184ff2af22d4499486f30e36225c4508fd110a24ecc2cd845f16cd4ca658a9329165155e61e18bb316c2559e22f9018aac7155c5b98b7916ae2dd493bc6ed24ed2e76271818b2a5e523455085572ac20d845d08b9b173a1d8e3768763276552361be948caac315348fc555f88a210624eac35706a60b044ea4aa1831615345508542aa67556c0d6805900b617a2a29c557276550e644f88670be5246e27f847f12362f0ca1c86f302fe1c6c44c883725825554a2954bf85fe450e8a18128a8d753749bf9454a87350e4a35549982ae19b28f3c37d106e21ac7e384d916d246ec363953289c7479c60091e7050e138c5fb917d293252fc5fa55558aae54de3849400a97f11fc5f794bf15f22ff45e084050de60d745eb91e909b152fe601952917f9136629284d90a5552668f3828717e147ee7e68bc4a3cf138c8fd95371a460d845a98361168e13fc1ad836108fe2d0458986f323ce20e45a78b2b1af710146bd8fd4a3f70a1ca988d2306c22d4c1b08b4706c247ec5aa836128ca10145a751fb88fe13fc1b08b1516ce2d8417e86f328ca156c8f3871b116222643978629111920460c087970ea1138eaaa828722fa1b9c4088f250cda33740bf818709c6546ca9c855717e22fdca81847f297e21342cd950728f52046143955522fa20445fb9499180110a68fd8428a93352640ee9502a93352bc41c8c6902fe52e4a6e89c128aa10149a8500faa3e403c11085e900421c9caad4c69a5f2478460b840518d120461438c051836308c20294990c262042aaad55503ba2512aadc1ad01da029a9f5c15727d55556a979537050e52e4a9c817f24f6348c1b0955b0cae5552aadc36113aa031406c82b7058611c435f955589fe1c7444c889f106e1d74aaa8bb716ce2e54aacc47f1fa9555697c8b8f17222d6caa4c45f266127564ea82712a7b008401b83dcaa7349ec80f870b257154de143953186c22d0aa97c3610c870d6c59544e38e160e2c182951b27061a0c321858d09c61b8a3dcc6e70b7e1ee2a94c40528c94be623f92f8aa4f15fc4a95521928a2952597cb2f2a2d1d863b08c268ebf0b4c92346c98df21b22254c75f0951547e36f85c50441545e57e951386ba2f6a8becbf722fa2fc2a88d0b7208232e28f9c0c923e552462288592a3eb116c06d4025811a0094a5d4d63a92247d46b18d70aa1f487c1a854919ace52446c9550b86c24a92a48c4fb1aed4ef604680c901960e54a5d426b8dda))))) (q (q (q (ReplayFast.packedGroup 6 0x1974496956d2b260d8449443c984f62f82180d0c108c50bfe16d801904f637445b685b5183a526410e932319450b6e411827b8032549c38481950906247427f827b05fe0c04a469401293246ec046817f030e155c2c383c905b64b042cfd4af10710b6e32e8397171e23ec58d85b52b261bcc5c891210e36226444f959510d61d7410a957f0d4a1a9c07482da879313fc5808af529864b02180c70907920d6c27f949906010f2627f8b01161211fc1e48b6115e90f262da86f31f9a226444682fb06a60d440bf825912450bfe27f837d07160bfc1ad830196762ccc58885b508fe242a17fc4ff16022c2447788ed15ea11fc2da86f31f9a2264410888d2186129c17f830107920f348a1427b8906247400c8b170b3e0d7413d459f962e120c48e80192a4e1c24a0094992376155c2c38361291a061c0bf808d09fe24942cf83cb1235249632e89251882564c4968c4284f70d84a9384ff2b0e11fc3848be704f62d867928cdd02fe096449194ac84f72f9ca9384ff2b0e11fc3848bbf0de616d438b9595113209ec446947712452c5e1ae8361090624741c5837d177e1bcc5f384ff2b2a0864548494586ba561a48ec0190906104448e8b0d128a2ed42da952717261c24a46940102fe155c960883910b2511c545491d923a24ae1ae8b60923b120c00c891d162e11fc2088709291a50048dd817f0aae149c41c883b10b221a432e83611256319a5b0c4112a812c5e208952715ef0d84622491d88220df448e893f928a2c3248ec41106ba0df4aa048f9aaf6226247bd1e92581198e2c3873c89070064a938709080e2cbca46837d280202340bf81870e7e161ca4c891d162e2dcc47c88f715fa2dac37985b50e322d747ec8899009a08548f38663080a120a48ec65d06c22474611892da71e220442b886b12574c4c13d957e923b2474ac98c24924f3f5c38e4923906e21ac293957f0427155c32e874482830a8c9eb40198032548c10995390032050441184fb08fa248c49383611639249e48585b51a71248e0a082132a72006441184fb28be3134581890f99425652411c41109b72e7c1b08c50828300645b68361183900661099539291a062c26d814109fe0064411890f06c22e0a487c5b51bda11fc48583611631242e37993c8904713fca46818b02fe1bc48f58d2b08fa1bc42da93c906c22c6a00cc4ff2a7252340c5817f06fa536c00c8c33185616d423f92170cc720dc435888d0a4e0bec2ab83510e86041612c865d0c65006627f91eb18822f242da847d09fe0df449189271f9a2264410886b111a49b425282fb05fe04141e583c9079a0d4400c8259100e18cc31b843f0815050626d82132a7252340c5817f082206540a086630cdb0d845c2466388fa16362c685b514c916361b092a50b1a2c9a0a0cc37188a24b44958c6717a646f423e8559218a16d437e859f127e20e41e483cd0282208c43794bf24d9136e1099539291a062c0bf840709b6565ca9285b506c22dac58b8481218a1636a3d883889b7306c60c84810ab21bc427e90c5127e20e409f889b0cda47ea203c4110ec1084e5f0821306b62cbc109840709b613fc2c68f2502fe1c7444c8837205a4314a81458da7be536c26d835d16022bfc55784051215136e1ad84ff03163c941ae8af515fe3f3423e8899104212941e59454880f084c20889452a39084eacc8b2f2a8613fc109858d2b36101a204c89909b5101e5f394db17ba2f7c557840517b1084e109830528e10a0657b8be717ba2a44378821f84325652109c4ff04260d845988b3b0de22d841889594842713fc57b890f17ce2fa4a6d8bdd17be11f42ac8aaf2b2a1c5c203840904f6087c10982811132227c44b883710d61d7441485272afe1aac267866308c24ff2acccb2f2a86062c79284ff2b32566e1b08b3116762c44378847d0b6a4f22acccbe717ba11f4a9a9454aa871044aa1458d87161c2c792951b0e7e061c341858cab2f0d845b455958e2e3f5e7eb931296c313fc38d8899104249b4253847f16c1564e342959183c2036aac7c3cb1ab124fe49f8526a22b445442a558d972e0d846245335a66a21faac5cb9b2b130d846265573817a21142b6556d86c2313a650c21d1941508e16b94232625548e5be8361185953661b08c52a9431bdc2408565255a1cca813d2132a9616325f0d02717c143ae04890ea88230774208902708222f8293fc55324fd51ee17e86fd10dd316eab98c3c97532ea41b08c5aa8d71984397943da14a4c4a93fc9610db2560a857d56d161d40eea1e8a9a9be313e4a86441183ba104259fcc3324d6308a271d27f0c65104681d946b0822138c857890a89c740eca358411167e37c4271855b28f62f9c20281270c2e2982857d0af0ab60d6c1ae89c128f610140939522a8ef05fca50441188222a82a35d03b082251dca6c835d2b160d6ca3554d9a0761044a6c9477967e51dcac6958906c251aaac6cb2d26fe2ceaac5cf7716110e6644088af0d4e0e6439a558986c22f9a9c7c5b50d4e09dc140938f2afd561e1b08bdea15f0d748574b3f967e2fb2895c55b2255560e09b851709754af62ad92bcaaff16d43194411a076062c2a684110e06254c247857d0a8a541420c80232ab61444abec15d09e110462a6818b2af21b64370822106ae008480f955b082247cc4ea834302ba0ce2972d2e50441) (ReplayFast.packedGroup 6 0x2b942da8aa10dd2101c2c6810b05b6121c49f852916124d8c5d042db95ca16d40858aa1080e1ce42c68af724f654e412c901f25721bac3878b0916fa2e245d08b990aca19ac16d872e96130d842c64af78b6a517cac04ae58b1a042c20893668b931c3437185c928292a862c6810b1a7216d4093858d02162a843769580955f0d845414aa18032163408595688e73248c39c4a8d83160d4a487c6ed121d29de41e8a9c8cdb1594187458d82162fda203cbe102171634085866d09fa13fc2038361170640fc5b944078b1a19b427f810b0b6a101c376912106c2266c81f8a7c933713f45a244078b1a19b427e810b080e0d8481f8b448cdb042c336858d133629dc1b0855b0dda1c6c18786c722422a1a53bc99b021619b42c684070dd229dc2438f77127e341a53bcf7706c22edc4158b829337042c2c6899b03ba29da540c30f0e3529de2da86ed224229be1ad836114ed266e203903f021619b42c681dd0b6a0d844e094f71e4a05fc48e899a9383266c240890b06b62c424cdc35b166123de41e8a968a4f11fc187c899112e20dc7e8830f0a4d20ae378882a82170774085482b90564032455c6ed217120f62da9570905705fc8f5410b8b1a042c27e84ff10562bfc81f8afc90571634085882b207e13f4816482b8b1a042c27f951282172704085903f10790c0e140836706a605fc47b42818dda22aa085c66d0b1a29bc0858f25050205fc48e8afe82170c542da851d29ae53dc376902d133612040ca94a1216e05fc45788b10442223441581f10216133c18187a5254d0a061ae828094df19b42c6891b1259266e1b38353128705fc48e492d95fe2bd42ac90bd1f99246ea6d835d17ba2abc2029454907b19b4a8b902f28a919b6336903f0cda248c695858d0cda101c41e86ed124624b247dc71b113220841e5952b095920f64918c410b6a2c043769571153519b6336858d082220f439c88fb123634ac376892c923710442c6866d107a1ce447d891b1bfe37942da86f122422b9248dc4110b1a19b441e873911f654e448d8d2b125b16d48908361150123eea5a88fb29ae311c62085b516023024aba904726aa2284210908691f73104580837d2a720d445e482591f9a226442b886b2afe197439f8707207630fa41ec66d0b1a101c41e8bf511f649ec80f92b90e1e34ac4cd8361225651cc5c648fb9a56266c2da836116d62c6c5bd88b588fa242a41ec58d080e062c1a98357107a22d41b08942916b0064abc836708f60d8445a8b83283a42da45ac18b29721bb42da890b14e920f60c58259082220f427e91bd183120f61b3854d0dda2cfc38d8899112e21ac7e891e3209e100c2ab85428cdb19b44918aa08cdb163433688b50dda24b439c883d171e16d447d492d916a19b44969552933713f427f8dc0925b16340c5835306ce0d84496894389fa13fc5b4492d8dda0d6ca268b30916b22d433648fba2422a0241ec3610cdb19b441e95030b1a062c1a9836711f62bfc495c4fd24d123ee0c5835306ce0d74816926b17b522d620387392aa520f6203866d8e72540a2c6c127207e24ac28e841111de1634a9c927b2972407c0bf92b90e1e24b42ad866d116a20f4a8548b5916a0d845da9445175d19b62ad8c67186e31844a190c48b1b24ac208866d133605fc2c68c37294243141b3883b06a221a412c88fa9337156c1a9835706ce0964a8888af116221ac47d8361176a2c9c5c285b5090224a247dcc670b6a23ea336c8ef125610444cd817f14de05fc2c6c66d0a3a12042c64a6f98ce30dc63785b5218a0df441d835110d2096447dc8fb0c6d266e806892daad631ba495c411125a248c495493f86fa1c24a0b91ba9247062c4918220925b049c208873912572bdc5c94925a9ce311239cc18b06a61ba4244897d2af21ce4972491d89fa514a48dc6f10de632c2203c1270032101c69484ff123642bc493491b89fe0d844cd8926921b2e5423f8b0f12162ca2484caa706c22a32203c01916f209ee1b08c28824f09ec20884db0822101c00c88ef12362ef45868bb50b6a247437086db0dbe0c145938127172611fc494883914de10145b2412788222ed44868bbd03161534abc92150a8a155c8f9857d0806049c5d78909204a0d54161901f2a0a1842484c90d12120de4ac8491d88222ed45de891d172611fc2ad892502fe4be441c883b107a21a445a9285175e24a496d8b2692530bf437c886e924b52e41a98b2706ce0bf437c92f320812476208818b06a608841b3891d1247062c01b854d12a6123c2be84190a8924765de926b1709246e1b08411180123ee2028c1491df1044495893e91db15340c580190dc21b6cabc92150a8a15f420c95050046556c0b8957c890712442e48d3c85ff156c97c90bb20810b6e83586328033034400c958d05b6006406882ff291a05fc0c5848311f613fc4768b8b163e1bcc8f588ef2aaa2dfa47dd53905fd23b627f88ed0e1250042ab88ef0de60d845e648ef89fe23dc62d48ed91da32fca298cb491db1bcc62d91eb10470d84617448381a200641e4cb6f06c2307a17fc01901a240f4068801906ba0d845f142db803209ee20880d1174e0d8462c401980321c24a93827b05b60bfc1e4948d06fa50048dd808d02fe061c2ab85872932120c5cd8b0317122c742da847f0de6208a241c4832b11208e17e90288907)) (q (ReplayFast.packedGroup 6 0xb2c0bf82ff29d2478441d875d06b61a9c6a642ff97a62fac6138c5106d20bfa2c8ca6501b60d540aa8ff709e9071634e914b018a29941aa41098aa60d1c4928a8f02120a6c15e94291fc60bdc2f580c301ba16440e241098aa602840d2835706aa1b6c7fb84eb1ac604247db4aa18dce0f9254dc6e7127d2a3e6a88c6e8a57170432a82690c92193422986e7082e0f0453b892d0a552a26a6793b894ef00ac1348655060a3374a80928d06a20e1c8a592b70d66028414d452b8caa170413486490dce14ac53ac6b30e5206a414d452b8caa1704134864d0c92114c20b83b512461c541a383c1005613cc2018a75018a028414d94290a561a1c31148238e6e1b8a295c0a105360b2c06e80c3018a1c5432e86e711da1a742c8872906aa17ac2a9817f038a13dc53b852b15121a9c4118d4e8a5722044418837113648442954a89a08e4fdc2ad8899113e20dc3ae91e10d4e374a540c36920bd29de53b8d3106b6311a53bd04720be227c3ae86a7198a0da469641c5838a358c7d48fa51f6e31ec7784a759246170432a82690c92193422980910dce25143948a6514ea0d5a4a2c68f01b60e3c4a24a758dce1ca453283550592070493e4a65830e069406d82bd0535248e32a89c104d2170432a864d0c92114c4918091082e00ac1bd8355030e036c33f868b05c20a6c0d291510c45270637393a093371c54311437b86f20dea4a2c18706a924fe32a892d8aa21ca2491c0a105ce0a6a48dc6550dce4692487d2151272125420c490d8cc24072482c2b705e5240e81f8c3891f72d0c27d8b4481a72eac06948f98aca4eca47bc18b0a8923be141910491db0314061839491570ecc1fe483d8b6a18c2415d0c315bd208e1ad8c6c902311fc23e8d1a8e730f2c6af462f86b630a2314c37d2319163642b949c8a53079400c44e383be006226dc361182d10464018814880f0d8454443cd8dee159424092ad0e5d0f26063859487870e3c0c3835286070e34342873e85b711f4999421f88fe12046e34127871a518c1a8410b8aa612ea068d36d1fa90066085801901a2563200cc0d1021600645d2836118a90066093903f01a20c0c17d858d021600645d4821f0786316c1e4855b08fe136a10fc0d10b1a042c1e180d10216163400c8ba9024e254c2ab88aa824f034409383030db60bec370858d0216101c10f85290aa60b6c62d8ba9079a1bb4652871b0902226444b883710d622347e884111f8d087e08580d106061b8409384070b1a1b6c2948ba9194a087c62d82fb07920f3423e84db8dda1c6ca328899112e21ac4468fd1082318bc31484e286070c0c81f80d10606049c39c858d0216104427e83cc8823316c1e686f1105615642408a8117510f364118b7e86070f3449180190b1a042c0688ba90786316c2ad86ed06060f221e6c10b01a20f342c68019043e2ea46528c5b08221bb460f8c2f08fa2a02208c6ed06c21c6c5b78b7f08fa0c3a1e6c0d10216163410f801903160d4c1b38ba90dda0f341b0944d16fd0f3660f926b185d0f0e27f83c8843f379c27e8dc4824f5374085c21f2b16042c37081270aa60b6c1e1821f1a450f0e1e683c3043e2c0c4878c52879b0f34093810b0db623b410f8be0879b087c0c5948d17c10f0e208821f09b5049e1e181270032087c085830505f60f342da836116da2c745c48ba10de611fc4469278879b0f0c1b0854d02161b840c585450806006490a8557024e087c5d0890d20b50f0e093821f02160c145818bcb0de629da10fc10b0dc20f342a9821f05b713dc902421f8216087c1e68811107a0b6c18288ef07860d845c78bb70ab642e2477c10b043e0f3440882db0db63ddc476d03f0a510b6e370818b0aa6151490a845105b520f6408821f08222992408c21f17f90f3610f8127079a13fc9ce43cd82160c14093821f00320f0c0ca883d11da0d845c78bb7120a240c5b98b2308fe156c485871b0b6e16e444c8897104220dc7e890c3094e4be482783cd02462042476c10b043e049c00c86e1242a155c18283c3217120460d98810907b042c10f8c23024e00641828c1111f2467a10fc8ed207e087c2c685b5003220f427f836116f21bb48908a7c907b006410f891b0b1a16d4085830505f60d84477893f0b6a1bb4890890b14fa11fc5b588fb16b5087e476903f0b1a006410f84ff11ee2bf210fc01912361634085830505f6087c5808b0f15fa55dc2028afa843f16d441e86ed043e2a6c54b847f111a48fa41ecbd50de620f4553491b91da40fc08588ed12a6155ca93858d123624b427f9530925b0c141b0892d127f16d459486ed14e924b60c5854d0dc2151420182fb0de61c6c4868b7911f62d9a48dc18b0a9a042c3708545080623b44a985572a4e1634182891b161e2bf457a890d2955246e47695270b1a246c27f88f798521bb447b491b821623b4a93858d060a246c5ea86ed043e2a3a48dc10b0b1a062c2a688ed2a4e1b842a284030de620f4aba8aa6921b226444b886b1fa2478c8f7904e91df24345bc48ed83ba23b42c685b502160c14477955306c2266c4e048ef91da1634085830511de2c0457f84fd125923be476858d02160c1448d894491db042c47686e1031655e490a85830a9a151416dc13705b516360ee88ee8a530df4a46940125621cfa203c18b291a55e216dc5530c69042e085858d1a72) (q (ReplayFast.packedGroup 6 0x20dc2ab836b07f6035c4ea817f06b631a4614436b88b613d40aa877a826b09ac38c82730a462e241b3836906d60db41a9818721fe10c43f28135163e1cb47d88f931e6610843664135912e3f449fb8135061e11fc63347e59f0e3ca47d18aa70d9b01a4a45452391362f5c4088ceb19d21b342ad830f0a462284428859b18e22c5c21087e5121520465538d290fcb33e423f8cfc87371b7c36e8189025e2e4a015ca8100c615445f48657032a00ac28d8d630bce09cc14e829f25da46e43f2402b8bce00aa09accc1288a330a015c1dd0aa22bd40ee85510cae04d42e1806315022fa414e92ed114609ac38c889910420a7c13083b5005600c41e381090a9a09cc1cd8b7319ed0e6e97688a305960f1c1cd92ed114609ac38c889910d6208412c88110242348c6898cf91a1a3454202945a902346e49768810826b0f1c03181dd0aa21534540827317d2195c0ca83dd044e015414e92ed026a2bdc67b87e50a36228c1358b7f0e3504d60ee855115ea195c5408be907ba089c14e92ed04c20a7c02a813500360074084854d083a018c0ee855104e606543f2851b0bbe204645182cb0dce1af4359881091470c1456f47e59de21f947b64811878e0e6c40847e5951e094c7c7439ba08e228442888971fa22264410839b12ba1674615439b91461f9444c886b04b20e6c1ad83690e5a2f3c5e48fdb178520461e3819517ae20445328557126e271434b817c94cb411c450885127ee16745994937a08e155c49b8a6506923cfa532d3e11a5124de26e845b039d20467708f571e3a3da47b58f71220a108c59182351a05018e0ee9485150204240ee834700c6154418281a31a560d4a031ca81021207741a38305102215442a68be90cae1b9c53b8937208e22844288d3500c6170c47e8a6519d523f63888d6e80c70c1465488fd00c534d682388a110a20c140c4812f029e0d4c08f83670926417c5328b3280c70c14654829d0bd2099436e806300720624097911a80c704d40ba806296ff22644108b72902320440ee86e71a6a2dfc58d4d35868e0c141dc832703460d4a5b5c2eb16d52dfe54081091022404c2a683dd083a006c1138b7e9a6330748618c3a96ff2fa432b8a81053a4bb408481dd068e0c142a8854d0bbe2dfc24c93eb1a570d9c5c4c35b171120460ee855114ee24dc67b8811208d299695e859c9023225c7e881dd0aa229dc2a68cf7078e0d1c54086e7060a04246948d2b07721c444088d1314ca511468a4d2b88f62a04084854d17d2195c1ee841d044e0a7497685df16ff2a045f48657053e0bac14e826103ba0d1c1828ca90aa2153437386e321b21acca168b7e9a53226441084a51a1e34342ad830e9a47129c23f8ce89a3719fc3244d0999ca13ec6734d078cae14aa65fc3d7091612fa65ec6790c9132d63968f6499631c34a404ca9811a023c1ab4c558cae3152630c09118c132960e683529943112c2c94c7b891e4d8263cc0d918f5310615b82bd0c912a068fc85530aa22a0461bc1dd15e92a0654081dd2a412a062a88019034615340ee8c4104da40ac63c8c3711ea197481c94f71502417c1b38353060a234e1ad88d292c7030c9bc492f92ca24dc4b18fd306d224ba63dc0c705dd264e024899298f3195c33e8a3b11e92ca606280d9165131de359864898df00cc8ec4c67994e19ac6544c61876a00e262ec41d0b860ed42f44c55804200dc7cb4c4d82020512620c5c10cae1924326867d186f082420b4c3385d20a7a615cca3218632f2608c62d04b92fae1e0841697d3195c37390ca97cf33d45c7c35b18012e267e993d10aae09fc49c8b89171d255e33589568793030c1e44bdf82ae2b7c91982c504912ef6a488544976f0b2434f4baf88aa0fea5d2c33d068d2e7e26592d8973703bc5b54b95913220dc6c5852508fe35ca067cfff019e00e25c9c151023d27167cf8fb70e5a3ee210fc21f138a372a5c7cc5d18992e362f791c6971715346844b89a9f2156c3358c3e82672bf4099818902d2047a5c2cc81190a13fc6464b83957e54a45594b7f868e0c9c9f593950b16061c8fa4b7d8e1e2d143714b7386b62dca5bdc10320f92dce61490c3188d25164a28ee11ebe3d5a5b5cb090d7d2da6388948096cb2d2427f8b4296c3430c5c44b45860e2d12584c0c5018e1a7a4a2cb0912892d161848038967f112c2384b3b858e0922532d48914c92cce69b866b1a692ca623886be964731e43358c76963f3ed43968f9c96370d6c6014b17913220dc90d8ce89613095c1288ee495fb154c7e58039026612ea57bcdb129ea35ca57aca7715cb0d6c8be4adf8e22414a553cf2926823e82550c8991042362c8618d729537055c1994a8f9de2441479743358dc20cd253bccf514eb339427f8cea94cb370c2b28dc8928b3dfc7af8eea8ff301ac3fc49258fae22c2491c11102261b8a47fc65522a120ee0e18592839f076c0e745fb846a405a2c8c71f1f4514ae373892c8213170432a82690c92248c084818b0a9a23fc1aa82c90e7607348bd41098b82195413486490dce29d42e0865504d219243268453082e00ac0488109128a028407c829a85ff361c6ab41c586b633a2084ca9b0dce170432a82690c921934229841707820ed453b802b0a5613cc4918091080619745508553038a185434585fb124a042428d8a8f0b220284476829b06aa) (ReplayFast.packedGroup 6 0x1fa2991c12518294bce0db8c4ca5cb30b41ad8d1c9a37039c58f48cb9242232a391c6d10e46346a96fc6e917e14b6e2c3919492db1b3c3698155038613ba490c6cf0da601bc03984f091971ba44b688cb024a248296cc6e91a162f740928a06a57b1c3c19e52b1a87a496a956c6550b8e1922953c6fb2acd4a960e181bd290d24be1be954b242624bc818528d869e233ca0b527d81420a7a93cc2cb10d1469637491a4a4d7135c7fd43c1878214dc20f5269a5ce09c22c8c5911f79497691e9216a4a71c7c7b551538042454a91fc687287d0fce1f980389023116440852278d0e250290ec7090b121d02652c1c9194948462478beaa40b07541c0938303ce078a8ffc48723f71c440ab84f0a3eb1ba49da51f38ab64ee28f7c6f10ab240628f6c5490aa2064a3f6c3ab081a1fb41e840eb809e03aa8f5c4872439445623f85b5079617542029114a3d34c642a7850723cf017c25c51e189024c328ecc15702f946f6aa28356a3571954134835506a21b7c08d89670c992e2e2e38b8aa33f154c25f517b8cca1bd480e514d8cf247228a1c08f0586256a19ac6d90669234622188d0a257037c03b511d8d2a1a6422c8740a23711241ff5105870a1d02591c3a903ee110c59150d195da2a9410e8a8a98b3085c10c8c5892bf18b44af50c5a676036a81dc041207542ee0208078a1730934124832b20a942d601883dea15f00f404b5087820e051283ec54f235541de0838182a0d711449c2505f84024442829c51d0325413638a8624a07b17e4371503b84ae01da817c0fd08e540a62648500a04b0eb421d83eaa02f00f403c50038232056a7ebc44727cd3f5600f803507bd3f363f987789f63195492b4fa5945a28842ad8a1e9f3f080415f82469f3b0ae417b4f77889e0eec2004f718022005c1194f698cca503416b88849ecb237497585e89ebf0ed4aaf4f3f888a10e42cd4d2b8ca634aa797c4450ced0c7e0338069063d3bae32c82988cd319a42b0872e92230b1c12645738ae6244429f4ee18a9649723e2c0e50f8908c6030911d046137fe21984649bdb4bcc3994de78a9a45426f2c7090e7a15fc6e9c451082d37462b681830f3e21022c6c6610b1a4c4a5f4c66116ba20f421086a48ebf28ec33e86468c67219c45945f18cc21bb42dd905b1fa62a243af8899113e06ec43588670eba17c4035863290d316d442d886917d2175a6e5d49f0c6137260308c609b8f215c41085dd062212aa6e2c26d04c200626e1c06521093706302858e9b0f06e42638c4c9adf11048b74d51886a13248b74d4f811e0afc06d4d4d88760eb41f44d3d822a259a69cc4472866029401180591e2a10623c4c03f0f1134de0dc914c8d37191434d4d3581e2111c0528023082d34ae2e086489a5319ec3244d238a96506268ac0e500ed319e1298c669a27171c5e14d038db61b640c591ed242933e62a9920499874f3c00c43738fbe0dca660c20d24dd238e47186a6997b01cc0388c699f12132c7c84c6780824b7c8d74c55860a47f2615c85710d649bc5f4d57f041a096414c4be78cf623d25e7c52d0c8d2f265e18269136118ce33286ef269a16ec3199227248e10f42f981f717292f0e32a91fe972b03a40a04b3b8c1a2cea5c9c43521a12e2e3288cbc91ef153447b4b898aa6560a023c0e1008d2dfe2a5925296e71c141a189c4846f01a411b4b69856a400a3a9c0670ea52cce03393c4964717bc83b9390963f010c03c47b18f621dac03b800704752c5e04292d895bf014c8214aa7925a0062550c2e705c2036a547c6ff0e7a0b249094a8190ae1772532c7070d261cfa4ead04d0e31271628c872092cb017c1ee495b81f642d24abc26106a924de39f82c3024e0d5408d819283c71a0c0f1492f874a204615e92cc870b0e141c180da8fcb52946b646cd8ab64102305c0a128b9148e62082f282b305642788baf09dd0fce5a28b6887371b6436d811e804b023404780c9019645ec01240eb81d6029a135ccef0cd633c209ac60b0dc504ce2238470819f487c7e58133007100ae900861303ba00ac5f3409d82f2059c276402b805647e2031c5c518a900ae03185510a9a2a041398be9032a04240158523019e146c2c58d631e5e3ebc7d28fb70092109404e83ab087a1dc43f3840b0a42068c7a940cf8a9a2a0408485230056018c5f48657026a089c112826b05364bac45180cf0cae2a045f4829b044a089c08481dd0d9a25941f940cf8aa2153436f85c3073632a406746cd95022fa432b829b044a089c08481dd0bc20fcc497895712b50fce1f9803127790fce17183f3243e00e40c494268a472eac055426b83ba154457a81dd0aa2195c5408109026a0a2403192ed114609ac38c88a110a217845c58261044a089c01586cd12ca365429186bf08ba1682291c08f0f02115c06b83950a451b3609a86570aa22a0408482890bc22e2c03192ed114609840478225044e00ac0ee86cd0d7e258c1ca93a906da0fce24883c507e6073a366c08f0cba1e0422b905f125e0d9c291c36b06db00e40c494ba86d712441e2413580562a04084806303ba15442a68be90cae0a7414f85e918ba023c13292ed0dba16c436f86d70b861af4359839b019e006c01d8af5114609ac38c88a110a20bac047813519ee36545508d8b06d6323c5ca8c030b36242c210847f1b690dae13587191132)))) (q (q (ReplayFast.packedGroup 6 0x115c4088b3b23b63a3c73d8079035e10dc15590829ccf39f436886491d22541421c8e890756389a718c2eb0149116e359845a971b015c09e445ba77a0a3c1458e7d1d220abc32c86d10c92388c743843508ba37fc043808b05c61a8474280430752389c744845b00e22e3473d445b88b611449664e2788420ce431688151006103222dce8f1c4e3a0c4c5827f08b5389e03281bb20c9388e1478c238596308a6ffc28f0596039c6114d558dce1ba46a3496d80be04f24a6d3bd1d090ce62108dfe85031b4472686490872557c23284211c89053637382eb0cb243fc3bd808b25fd04be097816f029904be0a6833905d20bac37391c51d0201041408027005a43fc21886a1025e0f860f7859708d6373c75a428181ae0534086810f1cea1b9c8e28e810672009c016803305c6262c73486cf0daa0cdc75682471d26094c0f98f1a829b053471181690dce471419c8e2305c6009c01690ff1c4e38ac01a801f0d420a0474584310dce1b3c37286e90da60f847428b1f0ede207423284690842165c744851b08a2113c27a42818daa1b4c08f80ff0dce0ce471182e3004e00b487f8e271c5625b401a801f00661ba471883e108621b9c37282cb0d66188473382810eca42ea140c6e50dce18842f584310d9e1e443f388011cd639bc140844f08aa0fdc3028e99232a3a7c74a842112d635542b28d60850317ac36886cf0d42253418a8143016e06e40db867505021b9c3728d9b1582086c6004e6f8bd63b1c75091c70c0a3b2a735d07f0f22094c8da939321423afc1a68ea89ccf17ac7398e6b1cce2c7c30287651cca41fc12993929c630ce471182e3004e00b487f8e271c5600d400f8e6f1c621d9421880650dce1b9437483e11d861acc3108ed70bd6471c764844f08aa18147668ed51d3606e415992d69c6342ec19c4e2b81ce05e475a4e27804e00b436786e50dd21b4c44590e108d651f428d4e2392da0ce403a86e7238a03fc1748e8d0082319c18a814f02fa39c47018143200a1dac03c80e70d7a3b4a701c315016e02bc0db91911d7a0c9474e4c678dca462a4b6c027005a1b3c36984f718ce25b40a88eab21fd319e19c8027005a0bac17186a118ce380c06d814d8daa1b4c0a681bd023d380e37286e908d6358a633c4f70dce4714013802d0e4a4e342cb85af259a1154228843118ce059c7018e531cc201046e74e03807e247c6e78ec9099239ba6e7c0e7252d319e27b80750dce471407f803302fa053c08a82471cea3ad47408eb11d663a4c04280e7075a319a628ca09123d0ce600f82eb1fd20ce2504c6e50dd2282462884f909fa309a628ca090dca31446e74a098dce1b945048dcf09f6380c10d8aea94131b9c37286e909f213f4504433986721af47154e1d86b62fe219cc01f006a1b9c37483e105d20bac1398e270d6638c421c845d28c6053c710831501fe1b9c37286210bd60ce471483a907d61fdc3fd8773200a46c4840814727da387471184c91c5e06848e685a71c590ce60a78027005a1c9436786d50dca1ba4302833d0672262c0bc83f708aa38b42d78d62a8c71b941a38e2498a313ec628545fa1821192a2ec6e70dd20a7487e8d46a8b74bb4975829ca1fb00dc01190fca53b0abc94e4b33a1122ccca29c01507d1071e1ab81c706a151361068f14a64f33bc1ad8bfa92f714b483549738cb24c9a4b7c96f09f613fc4bd496f92de13f44b9544788be1682a1ec47d09f6129a8bbc08b011e45daa16c4052a761492a0ed325045145c632a9170a83345cc3254d3f811e02341c58d3ea2f3023c04691789127224c8848998a82b123c2a353fd8cb245426a5cd4b26b94f9e9f082652a1d4f8601c819129754f7e2e0803504d20c345e1916b06ae114c0c88416a7af023c048916a9e8b196c1ec8f44a79309a478a93c5853a03bc052539d8dce492a99dc34f0dc544de2bf9136a5bf4bb446e8648a5b30f2c9ae4eab89de11542784e7f820206e40a24e6d82d20cda733ce671cda39ac07391c6986f14ec7f8491f923e1ba4372917d186e4cec1b18a1a986f1ba43728c36974b1b3c36a86e513160e8c87d8ba49ccf39bc35e8e6698473a2c35e8e7e923f1b9c3728597123e059c0b28e25007e4f14251850110621dac03c80e701ca3ad49ce8eaa923f07ac0ef891f0dd24b12504cdd904362b6248fcc230d9e13dc36984ef0ae2155c2bb891f03be07ac24f81250daa1b941ad94bd29524f7c5044c23923e07ac0ef92d8923f07a40f584f702421b949e4891f068e05f47f480551d5e128c96f491fa79213dc0ef88cb03d2075c0f586cf0da64f5c27785770ae21b94a5e86cf09ee1b4c277855709e2115436a86e9123e128c61493d106ce0cf46a78350923f1b3c27b86d309de155c27884550dce1b5437493e1123e307c61480db0dda4f445ae8367184609b41a853e18d9e13dc36984ef0aae127c36a8c0317ea4f7e187905aa7af077c0f58bdd06be275a9e4c16703d6077c37493c509464b129e2ceaf277b1b9c37483daa5b30d6c96c53b984aa23429c6c6e50dd2358a99dc6e50dd245f4092938d26754ea63fa882ea73b1af43124dcf8dce1ba46e78ad3043630729c7c18b29714de618e8018a6db19745e15367a21635329b1c0f126c3111c23953558622553a9a0c26924f541c683885d4a677359c0928a2088eb165c23a53338fea) (q (ReplayFast.packedGroup 6 0x3c242af86371e1d1efe157825d0f7e19c21e0c2b705ee0bbc134827f08a20f0263bc3251e01319e1a68c51a1023bda5d2c3490e56031c1608289284e0bd4313868d0d4219bc7884ab1851231e2504c08727a5262677e894d869a3bda4a5c25104aa3be476c8921923e03dc785491f9172238676c88cb82ea3c020bdcf0d02f63c0245cc0e905664ee243bc1651de9088629d900a80d30a9403482330f06419c0f881f710f209cc77e8671069a189c1a48220901306ec0d98f0f0a763bda3d9c003001e4682392c7b31de91b4e71987288c6f10d4369887521320fac1d486371e091b4e228809100e206bc15486a301d210d433886750c4e1cac36983eb2132205c234859712d23bdc0d981b11e063bd4162833101b6079c34b46d3874e557a31bd06b0a763bdc0d8842d9dea0ec60b38f00802f0ea47828011074e0aa435180e9086a01ac3c2878321da1f8c3de80170ce217ac2f78efb22623be49458277a5da3bf200bc3ad07520ec400b80e9086a01ac216880910c218dc13b81408d6b0ad421c83f907f6130c27384df0bd63c3c786872d037619d42b7884510ed116e2f783a908860fc212dc27504b50f8632d93c08503137426986e283af1384272905482ab05540be414d890250b2097c12f1e8e1094785412f884e108478440ab81ce424c19c401b803604bc0a6816f02f2059c70f8e2d1c42247c26484c71c5238bc03980aa829b006c712812f85d204bc0a6817718cd053617486e5025e0d1c0b28e6902da3964036891f0992131c7588eb90157070c055412f82ea04bc0bb8eb6825f05b472c806d123e059436786d51cd20cdc26484c703823ac475c80ab88aa0532028c4571676183401b8400805301447f4401b85d21b94055834700360a2c0458029025e1b54175827302de05e40b3828103ae077c1f0845b06ad15ce2bc919488b71c9436a86e90da6064c1a88573064a2e9403988b91196094c7328e9709923a721f0c7250daa1b4c7318e571c9e0f84728819306a215cc1928ba51caa01cc49082531cbe132447043e183ea0c5484087930f32428c837898308b50a0605586e505d2059c0bc816f068e0c5400d828b005209cc1408e631cae393c50481f507c206540d089891ca1116e72d8325234e39521f0cf17035e07040a48e5b0f26428c4c1428181561b94174816702f20d1c18a801b051600a41398c511d4e39c40fa81011c06050c3c990a305023c5c0e089831d790a0614586d5050102ae00d828b0daa02ac140c1a106ad02ae00d808b0052010417582e305d21a84055911f037e10c41f040ab8dd204bc00d828105163a8c045802905d60ba435e8e591cd201d40be81f5010e01941398eb51c5602ac0f781af0386070475c8ead086e0ab48588982815701942d38eb9086e116c3b280aa88b73ae40dc8101010e1e444298c4d27da0ab415582af197a3ac47568ebb08ae262a140c1a7171902ae37386e9163e0f6c757401b80520104106812f05d60ba432c829d0036039c03c87650f2202ac71f817902de38cc724891f1412077c3728347062a059c1408e35210238da055c01b01ce00a402080790ece1dcc32c820d053a09cc97b91b1084602ac17482eb04e6224400d80e70052010403c87670ee646c432c820d053a04bc22d816f04e6006c0738029008201e43b3877323621b9c37483db1cb9116e0ca81970dce1ba414083db1ced0a06047834d037a4734140819281571ba47578eb3076a09a4055401b8cb200a4106829d025e0bac174827308b605c40b7815d1296006c0ca88911c45006e374813d0036017c35a494b8d9e1b5419b8f9f1cd238fc7568e9301be0c5c55846b58e4a070494d81ef08d6391c2d780df25ee1144718445b88b61af4730445b8cb200a4106829d025e0bac17482730d7a023c7238891032a065c73c834d037a064c8e68eb505031c9436786d50dca1b4c1a3817902ce0cf42b990fa80531ad4073845b129a0a2487e86e725fa0b8c32c86a112960a0463b8e41163e1dbc40e8465086210dc21a8e4b00524b3263bc65908b6253414490fd0d6a252c14080e70dce1ba43508061045e07e471d86b31c9a10e486e84651c86205c2f790990ed2308e873888685031b9c3748d4701ce01943508e4108422c7c72287650ede207435987f51c7a021c36886491c9a0a04a828439055e392c721846910a60ea42af83e892971ad422d894d051243f436886e90cb209cc6aa894b0846109c7608c770155252e07392f68d6b116c4a682890cb2517435a48a581be4bda35ac6e7129a4bf422d82e3114a252c72386b51c9a11142218e4b0052433a4a5c8a501620ba44a6845b051243f41398c2325ee22440ca8dff1c621ad44a58e391da211147674e39887e10947634e319d86109476648a588b6388c13980df25ee116c4528e238d7a391a452c45b129a0a2487e82e904e61a846118dff1c4610947618ea50d6a3b1c31682af007a020c032807911221d940ca87b70fce2004429894b04ba4a7476280170ace2292711c6bd1d9937fe37480aa98470a24368865918ed02aeaaf80aa929b308c22d8e3901be09cc97b84271299116e22d8e231bfe0a3c14586e70dd219643508e3101461acc86e8e671d0938c622d80731c4637fc147828b1cfa021c0458065025e1ba417186590d422e34729803f1c62008402d8e851cce) (ReplayFast.packedGroup 6 0x2ec78882b516d102ee05982a10066444205ac607026902ce77d82b11e060a9477f802d0166009c4c540b39df60acc78884531e12115c78383ad08b23c3c01381d71e160aac77e82a51dfe0ac478180bb016a02cc07f8035003e00b490f834d1dee14844cc87a10f4e201c207896b0c4e3c14a138ef903e61d3402091b91db1075e1598f11035e113471c40219d0a38cc0eb8f0f040608141408f0d040200dc01083fb1e223bf415780871cf2031c2278f090c9e18b42b38fe91db1159e2cc843900ca364484a91b3285636ac6c284690ace1d5a742c03707f939363168efc8c1b0acc26585ef1c9909de21c8443087e3c2c7838f090122222a0a4c2bd03c6036c17b845926b501460db80671cf2183472b87650ed21fd43c881490286130c00680151c6a3c440288f07086a221c71d85eb04ed395e73c80788c1b06dc0338e7900060024002804102863be43cd908b25d61ffc2f588871e0e18347888e3588720ad484f4d159e0606dc0b38ef49647095468a487b869a3bf223bc87b1df611dc4a58efe90f7010c1d484430bd60fac3ff876f10f64a8c77f487b85724f5223bc8cb1db203f47198efb0d7a21ec1298f011df23f9c967829101b216ac23b487b8cba1af477d85eb1e023f9c96782b704e64ab477e887b164618b47828fd71e11308e2218c23037606e47818ef50576388471a85eb1cad38d615d84431c6a395e07c8e7905ee05a43508f0d098a16647f283ee9c6b17bc77d83312875308e73c844300d60abc04380bd10a61e1480287650ffe395c61185ef1df64baca1d8ef9062a010403b8e351dea132ca298d369847021c157844300d639e43c287ff10a61d946114e5780d639e43c287ff10a61d942f58c2298230abc60847dd8bd61f7477d82b928760bdc179945b0cb618741a08f008fbb17ac21a8e7900d606bc2f78f1108b20af434c8fe322ce189c3958f030fba1dec06d8efd011a07dc88c8ef68fbb0ac40378ef5036e0c5c9e5839706ea1f743ef908b1cae02f2741d2ed1df539de3028efa9ce3503c7884c51a0de4dd24c3c439086631420d7c9871e1606bc21b8e7686b3130c1fc41c189be3bd20d7c9871e1639e41ac8efb035e06fc0de81c11ce23bd273cc0e711c139c67818ef725320ac418b8e70930f23844c381c11e0531467888c511e11261e4c38e7898a30eeca07498786b23bec18b8c5106b23bec06a879920de261c12a8eff27aa3c024c3c3591df60c5c0d780d5277e508483480e51df23bf477f8289130d3a063b2807e9cfb03944704e7581ca40ea628c1bf037a314477a4359837e232c1ac4b6998ee3c0a3bfc60504910d6677a8ed903823c0c0e18f0f037a3bdc06a83590492091c73a85eb062a3c448408445056a1e643bf87e110f203945b44359838206f4101820106b139ee3cd87ff07dd39e60df8ef49cef070c7874e7581aa4442739c3ed1e092da65b48efe9ce302143a94e6f80223bf41f885eb25d939ae7cf80871df939a614482f28eff041c04281af01aa1dfa733c315048d39964298007235d398e0738dc29cc303e477f41cb8396056a72fc4c91cbb05e47864e3585724bac1268e351df1396e07c911e9cb310cc1d5840c9caf00340a14e518bd6394478582bf1dfa0ae477f82c71e22019c15080d9018a4b8c43c8e570cea1a842394e5781b20354395872d1e1e16a42c94e51857e3bf404382b91dfe0b1c78880670542036406a80e908721a8c3c2877d0fc61e7c33886750c5a1cac3968f091e1e165428e853b1dee4a640c246b59e221a8c21c80e90bd60a8406c84c30d6a3bd403381b7047e3bec15f8efd25c621e433886750c5a1cb47848f0f1ca213ca11fc1b700ce0c5c72b909f21521ebc009823e9caf0034007915e9cab0b1448f8efa8d6b0fd435a4e53a11e3b62728c3f504b2392478884c30bd6021c15080c509ce15c429d8ef51dee019c0d88e4f1dfe2cfcaaf8f0b0c4e1a8c07493149c9f0a8415c82bb1df63c0c0fb83171c9b08fc83c937c9c971a8ca344e499e22036406284390886111421f8f0b1e0e3c3c78483f52a0a171c5c586c50ae211da723c29704ea095c53c4e45873a256212dc2a304b5390e26184cb1c3d39060dc8ef502ca38a67148ed89c7f139c7874e3d9e021e8c77c4e2d898a38b271dc087055a427a71cc2a505563bfc8818efc9c6f41d403f4e3584a63c041948efa9c630ee49484e2f836e3c041948ef490ef0a8415182a505523bf477d905f1e2105ee15280e908b2114c7878f09011210d4035817b2132427c0dc88769c5301ac77f80e904ae010403b87650fea41fc7148efb054a07cc45c82391e220c5422c84531e1e3c2496b8d4d037206d42618ef5250e3bda714ceff01d2095c02080770ede20743b687c70eca1fd471485eb1c563c4422c84531e1e3c246a684cb098a3bd4716c1691e1938ae77f825701d20aa435192ed05ba09d477e4e29886203a48788f0908a63c443518017802e11a2712c0f306423b6412b8e2380823552710c39d1e01387e0ad8ef49c070e8c7804dff8e5a15ba0bdcd4d10ee13240bd4d5581ce01da138c2c308a619149d88419083600dc29a93cf04e1351e13a825105b932f648f8efb03f203a4400881310ea426443c844300d611a400b85eb25da4b8477e82c525c63c0c0db8ef504960ca478040178886221c87883ef002e))) (q (ReplayFast.packedGroup 6 0x39ba0ebc2331dee04747198e7d1dfe0ae485c85eb061104d60568efb0eae3bfc73e831507623bd40dc80690aae08cc77b811d0066092c12393e51ca102b60348f07026a3c442f783b11dea132c1198ef70166075c04380ad1dfa08fc1a68f0283af0b4477f80691e0e04d478885ef03ae01a478383b11dea03fc15b82bb1dfa3c0c18b89211a6d075e1d88ef506b239e41848f0b062e075c781413585a23bfc1d88ef5037201a478384cb016603fc15e813521120e6e1198ef7006a0e6a168c8e11cfa0ec477a81b900d23c1c26582331dee02cc01a825505a217bc78883590737021c0448efd1e12114c3228191083d0d661d88ef5016606e40348f07099603fc84442d1a3ba3dc41f8423380d23c1c1d88ef5016602143008eff1cfa08cc787828188822e7a119c2331e0600b43008eff004e39f42d282811e2205fc0348f07006a007c39d82d1087610d47848f0b0d621a6c1cd42d185023c441198f030e7600b43008eff05a2009c0d78e7d0b4a036c1d88ef5036202140bf8067016603fc01a801f0efa1e7c90f8185023e147424983c88467180477f82331df60ec477a831706b118061408f1104663bec1d88ef5036202140348f07016603fc013802d035e0af409a85a501b603f478584351e022e7c3a98f0f062a0c5c7228f028b4b0a0478883b11dea06c404280691e0e019c059843108a611643c28f091e1e1ffc1d684cb07d10e6e90f835686b30b4473e835900d23c1c013802d035e10c421a832101b50b4673e82811e2208cc77d83b102fe0e6c77a81b100d23c1c05980ff006a06bc06c82c905863c0c77e831705a20d640c28441087610d428e8f0f1e123c2c20f868f0b2a42cc24990ac850308cc77d83b11dea06c404280691e0e02cc2f784430c0e169477f8e7d0502180476c83171d123c0a2d2c60701b201a478382331df617bc1d88ef5036203fc0d782b705763bf478181f71c9e0c5c30684c3099222543008f0f1e1a1eb473c879f1e1616940c2460780d23c1c1198efb0bde0ec477a80ff004e00b40d7860701ba39e406d8f0b0896111c78788931e11181e0348f07088608cc77d83b11dea06c4042806701661e0c83786071dfe252c14093911cca3b62303c3b11dea08cc77d86011e020c5c78180691e0e110c0d880b3010a019c3c287ff0f0621e43be879f0c0e17bc07f8035035e0e741ca872b0cea19dc0c286a10c4e1474a148ed905ee28440638f0b083e43c4784460180d21804783460780d23c1c22182331df617bc1d88ef50362021405980ff062a1d4c184c0691e0e0ec477a80ff004e00b40d780dd1cf2036c785844b088e3c3c7908f08846700cc11983091cfa4ffc77f430984660c24019860706b10c260348f07004e00b40d78443086a3c4478582c712b508ce0198233058a31dc1234233876205fc1cd8033046639e473e8f0b1dfe42fc15c90d906120e8c19b42338bd617e42ff823300d23c1c788860188860d661d88ef5010a06c407f80b30ea508ce0348f071e22110c1d88ef50362021403380b301fe00d401981af062a1d5c77f8e7d048e3e7c3be87830f0a036477e879f10f21ffc0c2851d0d8a107c78483ad0c5a26641f886771e1e130c8d6414788923c2a034c3b11dea00d47198069037206c47878ef708aa1e92034c3b11dea051c7438efb1e020c5c78188cb1db239dc3d385eb062a019c0598035003e009c01681af1c663a240348eff11160e7478583951cf21cac383921f0466094c77c85f70bfa1b8c788811d1dee02143c188790cee189ca134233806a00b4013801f07623bd40a383171e0602cc3d385eb1cee232c76c8e89062a06bc78080691dfe0e7490f888b1e1639e41ca806714123bf41a68ef7023e021424982330f0607cc43c8ef9174a0fe2034c3b11dea232c76c87a70bd602cc07f80351cfa095403484570f6240141ac4069816639f473b87a70bd6232c76c825514123bf41d88ef5028e0c5c7818f110c0201a4042894c8c031e9c30085f71e2200d400f8027005a00cc71986a31e16520c7ee4e8985760b0477f8efd1cfa09545044e878c0a1e9a73bc8e11cee1e9c0a383b11dea18142fe8efb1e220c5c12a84391e063bfc0eb8f0a9cef02c405c84310f4e17ac1d88ef5016603fc01a83f90986051480287b11ced3a162fe8f1086b30d640a24e3987623bd4013802d035e38e23d3c0350f4e0fea71cd17501fa3c0c87d83171df52da635086a322ce3c42591c04301564ddc78447a787623bd405980ff0862115422784491e1e3c2478581b9011239e4844803509860ff20a3c14708aa3c3c1d88ef5086206e42248f0b1cf203fc059844f1e1202243a9414791963b640a387a71dfd051e01a83f90166051c3cc900520de1dac5b48b231df52da673e8b1f1b823c124c1c98300ed2c8e12a8b231307001c11c414787623bd407f84c3028d1e9e1d88ef501fe00d43d382b905760adc77d8f031dfa0fe41fd84c30bd64dcc490d07926e91e9e013802d035e03e406d47a5823604744564757857200cc733460f88aa113c78785211e1118268548607862a092a168c7a50fc21ef43d087af03ee0c5c4c1823905a244d2140ce7d0bde4e5c4908ef8840b232c4688ed88407114478441d7a33a3c0209ac027005a06bc06e8e7901b6113478540bb8c12183c37140b381660a8401982470166) (q (ReplayFast.packedGroup 6 0xff45d780d918f23c3ca0382730c9630442b387bd1e1a4dec0e042238c5a117421f8043025e0eac3f68e270ba2458a0a4c1471df617ac11186b30d7a0b947888f0b056617bc7838e79035e09dc1cb88cb1db201940a4924d08aa3c2478780891c423c0c39681bb06e602f2111c1471df617ac111912305e63c4406c82bb056e17bc77e8f070b1e3c14311861f07f64934818916b074e3c241ba85a5931e3c2a1bac43f1cf250ac7134223828e3bec17085a51e1609cc2f588cb1db2188c30f85d106ea3c1c2f787dd1e22088c77c82891c42484c7f1869508a645aa111c25303e601046aa82230f521db21bac5eb0c3e188c0a38efb0b4a3c2c0d7924d029211541ba84571e210dd67878f090866022473c839711963b64032865d056623d44a08e211e061cb40dd87830fc20dd411a910f15e10526039814901b516962f581af01663c442f78f070892222c0a4c03107f5051e2f582b925d64bb40a38f0b0d7a0bcc14e865b0c3d051e2f592ed1dfa06bc0a48f1105724dac0a38f0711963b646118f0f0fba1ae42d2945b18f11696a1d92ed24f5052615c936b019a50ec03886b322460524a2d86550d29051e15c88cb1db2107c0a344939c7e3bd2102c435227105ee7838efb040a3be40bd891f1e210816152806b1cf210c40638011035e247c788845308b23c247878089075a08143c18853213e41bc3b2909907d2390c18a89831ca508160dc8ef5119638b476c82051a9905ee165817b1c51116e1658f1108b23c3c0f8806b1cf210c40fc82011df23bf413a8e410281107e20f8457004300843bf441f883e06bc9b5441fa87603f478580519e020c5419483251dea014478143f184ae39821f5c2551cfa43d21e4c3b31cfa11a43518e7087373c14021825516d202ac1acd24d1e110c2677a81b70e49075e22182a91cfa075c77e808705a23bec4a588d085a33c343d194351e060ca477a84c9036e2cca0ebc2a91cfa075c976894b1df5093e2e085e8847f01041548e7d11a201dc77d876500e21edc0d782a92516234477e8d4f1df5075e4688e8281673c040598eff089a06bc46580fb1db2075c12a8efb04670b1c2ff936a83af03ec73e86b1089a08cc03f8efd0eca1edc11f8efb058e075a03fc8cb00fe3b6211fd07f214241a42f581671dea0c5c78182c90d32189c89d423391963b6407d86b1089a06bc04782c32286447c0398ef51e0e05e478684c900fe442c6a68f09276219142f58fd71ce5075e0d780710bfe353c97086991dfa3be4313928a82970ecca0740b38d62113481740ad8f6e19740d782c501663bf431680ad1e0e18149c38ef925163bfc124802f0042222c78540b38f223e7c18a833118ce3bd2056c43f075a1fd405685eb07d502b631682c50f6e09240f8825e80d30044017801d00620244784843b1e0e17f49c5402786463c02008c03500d23c1c1198ef7002210c4220843b03ae3c3a008c0270296004478780ad11963b6405982058ffe1dbc03f40b380d23c1c0598f1100223c3c127845904663bdc01a8d4d03af3c2429d8416804f02cc78881d71df600447878027005a232c4088ed904aa3bfa059c20502960044787802705a23bfc12783b11dea075c77d80ad016601a478385ef047e3c0c01688cb259a0e8407c8ed908a231e417b899504a63c2435087fd1df221e41448e4d0ce108160a580111e1e01a478381d71df602b4059820485a301a478381d71df60044787814b004e00b446590cf1db222e4785414b849e075c77d80691e0e0ec477a80b305a2052c1848f110bde08fc78182bb05823bfc77e894b1caa428478587b50ffe4b7422d8f091fbe3c120a5c0d9049e075c77d80111e1e01a478383b11dea03fc0578e791cfa3c2c77f8e39057a0adc0a58f111dfa1e642f78c508613093c0eb8efb07623bd405980ff05920b0c7818efd036e0c5c88642d1849e075c77d80111e1e08cc77b83b11dea02cc07f853b1e12022416883091e220b2478181b721f10c2616882331dee0044787853b1e12147412781d71df601a478383b11dea02cc2f7823f22023c0c31682c11df90b4606c824f00223c3c1d88ef501fe02bc73c8e7d1e163bfc71c82bd056e052c7888efd0f26200c168424f80d23c1c1d88ef51cbe3c020ebc24f07623bd40eb82b91dfe39f41628f03036e08cc77b811d023638cc728870d20790b461198ef700d23c1c28e853b113a3c22127c1d7057e3bf404380b305723bfc73e83b11dea019c1628f03036e1e1440382c71e2203640088f0f04663bdc0348f07049e130c2648f0d0b4e04d47f88f090a3a2272127c1d705723bfc73e83b11dea0b1478181b7057e3bf404380b301fe00cc30441d784663bdc08e8035003e009c01680331c66091c12485f916f904d62288c36815b009c01681af01ba39e406d844b1e15004601980ad1df600441628e67015a3bec00882c507623bd40dc80691e0e132c1198ef7016603fc09a90a9010e21ea09ac03303ad00460568efb00663c0c09a80111cfa3bfc15c81d7861217ac12440119e06075c0348f0701fe0ec477a81351a6e1e6c3ff908b015a3bec0dc84cb04663bdc08d8067016600cc8548e3b00223bf41f882bf0bd60e6c1278f11066e48cc385872d1301075e0348f0701fe0ec477a81351a6e1e6c3ff908b015a3bec0dc84cb00ce02cc0eb90a91c76) (ReplayFast.packedGroup 6 0x3c2c00482bf1dfa0b1c78880d9004e39f44658ed91b821814782924d04463c2201dc04104ae09d40fa90f300ed008600482bf1dfa0b1c78880271c660084783860521d2466492683bf1e12193c316803b286a23f44bc8f0080773bf416588cb1db23be414b82570075008600482bf1dfa021c1628f03058e3c4415080271cfa232c76c8065088600840388f091fae0ed47ef86271a560f7c40480610f063be43de928a80e3002415f8efd058e3c44316802101b2009c4658ed9015601c411f8ef88157232c76c82571df201c60fc92928043232c76c802100120afc77e8027059601c4a1a8e471df101c64658ed91e0a010c0108009058e3c4422182bf1dfa021c1628f030542009c03882571df23c040bc81d680e339f44658ed91c5e370a010c009058e3c4422182bf01b2009c73e88cb1db217ac2fc824300e23c240558f0500860ea401091ce815711cc5c58fd680e33c4477e84030c5a193c0108abe807709d4543402191963b6412b8ef91e024a4c23b8f04801301c40138e7d11963b6403281af00123c2c8468f09011200ec783802108760eb412b80b31df23c0478892e10f46254419482a90bd63c0c77a81b7213500ee0048f0b00e206bc22480db006218148cc402180123c2c03881af00423c3c22588db01b5008621d808900123c2c0138e7d11963b640598f11055200843a78dc30bd601049708ef88043232c76c81bb1e0602b4740401784063c02004c02711963b640d78e3300423c1c21a80ab0bd617fc30185f91e220aa435180170012095c77c8f01197a1e8c4a883290cea19c478183231dea189c39686e3036e3c3c3ad8f0908a214dc87540099cfa232c76c8d55007600240218041110e3c1477c87fd0bce07e43e3822d04e60b7200bc6a3086a232c76c8e7d0eca1dbc3fa881d002d02ae0108f07004e0b2c4658ed9035e4b8477c804104ae35543b687c71c56092422d936a804318140108605035e115c9b5402791963b6477f802702923c2c0558efb0572181420f40ab82923c2c77f802700e606bc0e080ab087210cc7888f09057a024406d40ab83823c0477f802700e606bc0558f11057a1e5406d839d294d02ae77f814701563bf415581491e1639e44658ed900ca02e4043909f0f5e4dd418a8785108e0704780802700e600440d782331e12024406d82bb1e060c5c77a815b02d6130c2738f0d1bfe3c3a119c0ab1dfa0aac0a48f0b1cf2232c76c80650172021c3c187bd254102e60e080ab1dfa07dc7808eff004e01cc0a381af0172345415d839d01b61e5417b82ef01223c4435082731e1218b43df41c181563bf40fb82ab11963b6478081491e1639e477f8027028e019406c843108aa113c22b8f0f1e123c440e0820382ce06e477a41c18c5a021c3c287830fc61ef43388c110d4209cc17940ab91963b640558f0104a63be477f83a3038102ae0a48f0b1cf23bfc0138073028e06bc78082030ef602ac2188455089e115c77c8f0f1e123c440449393056641bc1b942039e0205247858e791dfe009c0398147035e3bf404382ab21421ebc83782330406036c21884551e1e0dce0b3937b1de9080e77e809111d2080c78442339dfa021c73c88cb1db2019415e82bb1e223c0c68a8e34840717dc2fe864f1e2218b447540ab82923c2c77f802700e6232c76c81af0ef609dc4ba844f0d423c1478480430155052677f898f004f009c8c180271e0e051c4658ed9035e3c2c73c843504063c248789099102e08cc77e808f0ef643ec77d814907821a8435984651e224ad4159837512ea094c77c414980de3bd44658ed906e61d6c158814886e706dc0a442339e0e051c78582330ace3bec1b9842c8acf08cc12c8027035e01c415c927b218908ce12c82031e123c1c7858027035e159c77d88dd046643ec327895f1e21159e0a388cb1db243c43fb90a303ee0aac3ad87951e023c4468a8c110576434a101cf071e1610d44658ed91cf2009c0a38065002206bc04890fb1df6080c70183c11dfa0bdc3ca8f0105763c447818d151c7642643d783ef112a130c18a83171c3d0f060d793cb0ef50dce21a88cb1db239e40328f01073a3c0c68a83171c761ebc9ba4277856e39a2101c027035e024487d8efb1e163c1c4658ed90d663c44159837504a63be410182e9227e408a101c6b31e223c2c35c8e330e52232c76c82b306ea094c77c81c11dfa308c78784351cf2051c4bd91c71e09070615b93a2804f3c1c0a388cb1db238cc06c843104061c9c13b8e030f2a436417b8f111e161a840e08efb11ba516c1b986030c26159c78484511e1e308c77e83c1004e1b8a2b3c8cb1db239e40d790f12132205c23483390b2e3c141ed855303dd0706139843111963b64159837504a63be41448efd184607dc0e0437591963b6473c88d086e73e7c830829c84ef380c63c420381b21b4c35c8fe71e0107063df8f0f0c5a080a097c45d025e02ac1d58d550cbe1d943f3840c82930e847814147828e3bec0a487951e2217bc78385a502921e5478881471df617bc78385eb249a3c2421f808900e60acc4658ed900ca06bc73c81c1056e1dec17782f708aa0a243508f0f1df2094c02082771e1a42140dc81691de909de2cc91871aa9070673c81490f2a3c440a38efb0bde3c1c2f5924d1e1210fc04482b311963b6477e81f70c5a088c78283b30b1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1841d9803903e23ff411d84e50bd6450201dc027000e0374465803b1db1009e00388cb1db20954730400d810e02144c4400387623bd400380dd11963b640328f03036e000c77f80271df60c5c8c8800d1df1009e0018eff004e3c0c4658ed920c23be4020800707623bd407e8f0b036e03740328f9f1dfa38ec3b48e568007009c4658ed90006095c12a80731df207e477d4003800e03744658ed907623bd478181b700064efc77d4003804e232c76c800300823be4007c1f9000e0314123400387623bd478181b711963b64032800701ba42140138f0307623bd400380c5010e000c0078efd00a23be40fd807300e21d9483f807b12a23bea03dc317047101ce00380c511963b6412a82471df501c600380dd119601dc76c4051804e0ec477a8f0311963b6412b80511df60c5c46c40519cd6009e781802700a23bea034c5a70269014602880851dee022478480871dfa001c0638e3325da3c042fc870f06461b8c29e8bea80a30ec477a81b7000e037406288cb1db20194429909f0eca4264037805100d23bfc782807b04ae3be49c392e11e0e17ac102406f8642001a034c3b11dea06dc4658ed900ca001c06e88530eca030405f80111c66014477f8f0106460cac0348e251df101a60fc8e3080a3232c0288ed8804f0c541d88ef51e0606dc00380dd11963b6403293bf2322095477c8eff001b003442987530eca001403c400d800e0ec477a80dd11963b64043800d1dfa050c4ba90051e0a1dac58f4021800e037403f40178bce187a009c4fd09fe342a004c0f9000f00847838013000e115400b8f0e800f008478388cb1db2009c0048efb04aa004c0038ef5036e3c0c0d781b11dee023403981b91e1e3fdc78880711e161a8c94d8efd00de0a9473e80ab0eca1db483f87c721420b746a385eb04e63be482e8400800f01bc0388f0b00d200847838073004e002477d82a511963b6412a8011035e056c18a80ab0eca41fc8348239047a3bf400385eb011e3ddc8a080db1e123c14161812f1e2102ae03780711e16008478388cb1db2009c0048efb04aa01ec8eb8f0480df0084783807311963b6401380091df6095473e81af00de3c0c94d8efd015617ac71b90a0815701bc781801300e23c2c0108f0711963b6401380091df602ac77a81b91e1e163c1cd40ab80e23c2c03480211e0e002477d80271cfa232c76c84df09ce3c347878599249a0fac784881708c60f2495a406f8026008478381b70376124a009c06900423c1c01380091df60a944658ed904aa39f40098f050086370c3d980890bd60d62009c0ab1dfa023c0388f0b00d200847838073004e002477d82a511963b6473e8065035e0ecc009909f01123c24227929b01b63c0c161806f0d6a3fea037c0211e0e0224784844f0b1d004e0558efd011e01c478580211e0e01cc01381af00260fec94d80db07f23c0c16186b480271ebc0108f07089e3c24044801307fa17ac037401391963b6403280271cfa01a40048efb054a0084783844f1e1202243be879f04aa115478792d70f8201c478584571e221a8c16f839701b202ac77e81af098602b478180b30e560e5418a834d04723bdc009860f030902ce261802700123bec1528e7d11963b64032806900423c1c2278f0901121e143f1884704aa01c478584571e221a8c833827308aa3c3c06c80ab1dfa38cc2b786731e1a189c26984dd24d102b601380091df60a9473e88cb1db2019403480211e0e113c78480890f0a211c22a8f0f00e23c2c22b8f110e5a15bc72e8f00815701c4785806900423c1c01380091df60a944658ed904aa39f4032808703ee2824971909f0bd61ef43b4807b1e0a0ecc92693891e124a7c788407b80863552038c0211e0e1124719847322b61adc2d5406f80d2009c0048efb054a232c76c82551cfa01ea034c0211e0e01bc785806900e23c4421f835880df01bc787802700123bec1528e7d11963b6412a83b106123c0c0108f0700e610e42198f111e1202447fb4071835e0084783807300d23c4421f8f09211a10c401380091df60a9473e88cb1db209541d883091e064a6c7248ffa80d301bc787802700123bec1528e7d11963b6412a83b106123c0c0108f0700e601a47fb406f804e002477d82a51cfa232c76c825507620c2478180211e0e01cc0d78437088a10f47858f111e120b24846402180423c2c03780b31e2101be4658ed9004e002477d82a504aa39f4468402187ce009c0048efb054a232c76c82551cfa06bc45c817b086a3c443a485eb00423bf404782c301b601bc77a8071116e00ea038c1b701563c0a010c0091df6232c76c802704aa0a9421a8e7d0e9217ac45c8f1107ce05ec0fb80211e060b2403880ab1dea463c0468ef7036a3c3c39d8bb707d6189c3dd825e815700440d78e33036206e477b8f0f22ce1ab439481a30a5e064a038c0091df6021c21a88cb1db2009c15282551cfa00ee03290908043002477d8087086a232c76c8027054a095473e8065212206dc2164009804e39f44658ed900ca002415082c7057e0b147888efd1e06021c0108f0b08721a8c0388f0700763be40fc8cbd015617ac33a86710e5a18b47878f09252618dc84e8f048157232c76c80271cfa002415082c71e220afc77e80211e1601c4783803b1df20b2c21c80871e020b4438f86210c46195c35f40718042) (ReplayFast.packedGroup 6 0x1a5c913878513be512c37d899d046a0b5c18d86a70eba1f6234bc35f06b627644e6840329521a5ca7188af106e25d44ed93511f8e4b144eb850909dd25d61af835b13b2100c8a8854f09e64b1427a847f298e275a4afc35f06b6276418686db0dc2100c0bf834b12ce532490994a929c60f3445789d7106e13bc90d850d13b5256e29886e517860034134865524520d440e382c90e520e5429a86ff1f9e1b8a298c6e5001a09a42988705060a54048de8fcf24511f86927835b0fc1254640680d7082d11b623686be929b19542e782670c910646134912e823f064424b811e92971ea48e891b091e3023c4784937810a42aa490c4c70d5917662d9821b0bb1247e6298565185923ae2ad85591afd18c6210863091d30df41a848e7a0a247c4a704847908e3fd2470c48f09dd23767fd861091b70d8c4de44938872392a23bc49308ed23661348d2a91a31c2c2ba874091970afc30847338dea156c39948b98e06058245bc45f0d55227624380730a161e6409883b309712256079908e9127007485a488b9eda3e6c1288f8e8fdb038c3f64887878e01c243dc5bb254d21e616b899c90ef00d4011813c908f2ebc9e1480980c2179c86e4807a02625b23f6c4230fd91ff6243925e8fdb10cc242429785ee0a5a3f1cfd125a91f861b18a0285633f5425f42ad85620ab47be41cb8cf644da08bc11703951f76a178a2a8f831bcc3768cba8f7f0d845fb47bd8b6a41c23dac35b17f901fe2ac845f00fd04c609881390071159e07d856688b71bd422d42018aa608023d9c6f72ab91ec60788d388ebf19443af474981aa1d223d7c43b276d1eb62108e588baf153c2eb47a9886a45ba3d3c0df202d1e961748eea8f4700f489547998a1647fa3cac4c51add1e163288d28804b00c401247838cb230ca111c54b2419069e0d382228467067c119477f8e124b6a3bdc65122991d6e24391e88eaf0e3449b406d80da2b7a3a9c3bb1a851d3e32b8f968e930e0c9824025803a009239acd751b1615746c047258c8e193422b88e68da708ac11781fb263d1b1607691d28d6b03b49fd46af80ba410a356c1b1210d1aa613c90ae8d37016c1da83de8cef0b0c32291f68ceb06ec39693168ce7153c28985ae8ce30b14126466d879613fc92e464fa8de1c7231bcdf129aa05220b0c50902c2415a316c54d1985183e32c91a48c1b19740eb46098d0250fa303d0bd27b1180e2c191948c03156c9d345f9860a0d4497693ea8bef00ac31045f3848a082a2ebc51309751696a6483528af31cc480d86a88adf16cc9534567889a001a287c50f09d914e61e5950d29aa17521d8cbff17f62f5c5e083b11525124e2498e130cd6385a249c6610cca383a23bce151c36197c70c445b8b7619ac2f9442d8c9a191c161869c88534cd4352441f8b5a0cea200cc6f28610ff612682c506a10fc6137820a87d72be49b88b2b06c607744db40d1880a034431843c98b6605221e0c6ff12c10efe106954e82c3121c91684b900be0f7c1d9816109e10ec61b48f68873b0cfc163c377058d0b461689400849f194c127439b8afe50021bac88310ca4a9a1b9c049079e3f3404c43598b621b04995864886570d0c9774329a14e45a2191c73520364d2a190c6af0e510c5e1c2921d03c50c262ff891085bf1c1c2bc86910e790b461d288110e7d0b1e182922a857f468c1fc42ab97f20a965f783cb17e109d655d94251569097eab190a526b9096e330957e848f018486642438e0e1d02058c7f70ece0fa40588078847f111c20b423d82061e2211dc43d255106b602e8059035908e613493df021253fa11bc10f032508ce08781bd0325088e076820380ae0292100c2010a2e36c2100cdab145a08041118405040508062a78a2d0402152c27b8d8b0a16510c6bf422d86c6300a111c363182d080e2a58363188d08061b18c5283f319ec8dd41f788a64e120f9c65504d20a720ebc45f0d49070642b87cb26be175a0d7c67b0e7d061633c8d1282f719fc8b64149879617520a3c05d00a605f20a1c5bf1bd504be80f92bc81fb024422892ca818337842ae8df681730cdc15f82010e1e0922059c6d90dc20cda056c2e9074902ae32c847280ff101421491e080f712243769241097e13dc1e38d4a80e7142c91640718cb617a2037c4810cd901463c5812a808313dc67c403b89f65432013c655255a0a6432e934a80432c741b08bca8023485447b8ca52921003e0e68592801b1954134864c801310dc0dd8852800f0b2496840058d2a1a74229864c8007000c00380f910ee3bfa001c003000a3c1c4c3806e800b001c21a83208007000c0088efb000a31dc00388cb1db2418c1f88ef8800b001401087650f6e0ec477a81b11dee000c0088efb00123bfc1a68efd1c7a07d412d40058006004477d800d07623bd400380dd11963b640329085000a01043a98ef9062a003a008c8cb1db2004477c81f3000e0374001802700a21d9483f82390f6e002477f825b1dfa08ec1d88ef5001a0d3411b81b11ded0046001803b00210146013802080770e7c780401180123bfc013800307623bd400388cb1db2003401d81b103723bdc787832100421d9483f80111e0e22e47888959062a41a443d4011800e0ec477a832103723c3c0d88ef7004e000c06380c1017e232c76c80111c6614e40288f0516461a8c7428b6880a3)) (q (ReplayFast.packedGroup 6 0x78a360cb3711ca385c4728e2119d618946718bd72a5e33cc67686c10c3e4aec69b95271c4b33c46db8ce89c4323945eb81df1e3d260e16b88b691cb38544c193710c4a387447295270c3e34dc705ce0b06b6386e5fa8db717f9239631288e51c3a382c70d835b25022fda70fc18b1e49386e360893986b62fda487d113157d239647286248c7b0e2c66e863d206123961ad8e1d17de4dc47d88bfd1b6e2fd42ba893911ca243a303c5590c0d386670a8e17a99a280270ac35b1c270d7c4e84e0f99c6382e1ad8bee9c072fec1b18a249bff0f2c50c4df999c600ec6734df7a18e1a9250ad34503ad1b1e2ea8cea8d871b1c0a446c1879648f44268881119a4ca40eb45d5879619b436086c3142a17526f8d57b242d37ae10d93ac9bc31dec3104dd786b62fc26e0c75d24f21a9a138d18504e21e126dfc405249131966328d669b6f0f2c2029115265249226c5c55726c935d601995329adf117c2c84d558e0e4f324d8c2691362003231fc6e903164c1c9d0863f06a923de37088f68e7335c439c8d9a9a9f152433d8651240e34a26a3c8c5214d350e462857526220efc6944d3986c6287269bc6871a2534a62ba873c9a2b04d432342718b9a374a121d4010d9e1b641be82430e864f6ca43854904e214fa444c88903ad32f62bf84ee920f2314483921504ca1ec265dc68726c931de07c930298cf24a445849138bde3ee2462c91306c623140ee939e8a4b10842924c5389fa47ba628d1f904551b2611a86c8988f494400c4c378caa1922619cf3b1dbe094c79c4c239eb63e0412b8ee6982315543944beb8a9249425e5c54b24752ee621a83e8974b147420b4b9f8cb646922d5c6e70cb616aa5b4c65f17f92cce27e860696470f1c23d9070963f196c92b4b1d815e01e2585c7010e412c161b4927295e354b42d9943895bf1a1ca694adb84ae3ba255dc05f17712a1e32a9221245126d64da95571609284695c9286938f271c1b18b0a9413160c69149e588063f1a254d56f09521a9a260c5530981277632f89bd8c621a924cec6e7274a520a1c2c39324390c5e18b8385237526561c581ae931f108c43e4989811a502a48fd4d7123e30ea47eca2306c62fe2233c8fd08cd012621380490752081499983d0930f33cc4c1c35b17fd14de29b845117d5260673d814492eb110c1f7495f9c1637e46eb95591b6d256e3308dbe8f831bc43e049518866108c23188fda182026a45fc54f09810fce47e83f28503021414048bd826212f21e9c4a300960f4a43cc6e30f63125c24a80388d2f13ec27f8ada8c8301140cb92aa8bf710e4351846885eb03e41d082f48a63123c99c87030ae2059c27743bf8e82159c2d74321a86225b42f4410587163374082873e813f22fc6cb88bd04d2027c19086df0dae17042e39229038e1a5ca2591850cf60efc39e88e512ce43fc8e28f148643027c6cb826917861e1434387b0813f365c4e78269295214c44e683690df219045e1865d0e6222c43eb809f038e0bec190818513be17ec4ce43219b2e09a43208bc312a21954a2588790009027e4e78d970c822f0c4a894a90a62273437c83690cba1cc445887d70b9e003413488bf117a0e5406d835106aa0bec36a830d0616064c20a93e10a6a267404f81910bf60c84a68887928952546345867f0f631a5ca2546418a62365c13486550dbe171c1a881c70d2e0e54a2582c905c6192c0c887b10d7d14c66cb82690caa22fc45e83052a020d441c385311e2a07cc07780db0b9e17342e38697289605ec4a8864a8b9f00342298bc28a63365c134830506a20d9ca5485cf178614c432e89748b9f365c13495010caa22fc45e85cf0b82171c34b944b0c82192c33e90ff03221b4602c822e8c83171c2e08d9704d20c141a883872452540432a8641077e454429a89e4877f277ca5e86972896365c1348655117e22f43258d2b1786277436f86d70b9a0d440e386d1139a33741c383bf12a309a432a8f1521fe104c9e4801f12a11b4618a954f041a3c5487f82e308a246541ca469793be365c1348655117e22f435086970dbe17049148351038e277436894bd12b61974332864b29520e34aa7820d1e2a07cc07780db08264f2400f819292b752f46cb86ef11c6553c3ecc2cb28991b464e78d9704d21a844ef86970dbe0d441b385cd0da216c44ce82d70fb21a9c441887f10ca3f4495392d5139a3374a5447d99b2e09a432a865d0cca192ca5488e512821ca429684168d2f273c6cb800d1786114c32e89df04d21954a2588bf117a1f644ee86970d4e22044418857113649bc1068f1503e631047f180ef19ba036c4e6838f038e54b41aa94bd031e257a34bcd97001a22f416581911e2a0164106954f297a256c34b8415243d21e64e78d971a261a1ca54865d13020c144e694e311661d744e788790d4d26066cb8d130d0e52a432e85c704d20d444ad836712eb3f4ca5e47d99b2e273c134944b0dce170446c865d133a0b5c353887f0fb23f4434394a929c6273418295010e1e48a43dc91bd1f9d1f664e7944b1b2e208c4ce82d711b2114c32e85c1012222f44ef87d9082a1a5ca5e86ef11c5208e78a81f3049e03bc8e947d991b217043738269044e089490f950f007248a48a5811d10451a5e6cb895b0db60bec370835f06b614c44e68bc30cba0034134865512be0d541b389590592) (q (ReplayFast.packedGroup 6 0xe4e385839307bd350e1ad8a609a771ec42a34d2f82ba0cca097c30506ee52e493d94c9025d345637484890dc533e63748e2516f92b4e56784fd15a50e1e1c3838901b531966328d2e8da30a64368829a98cb479c25d46938806088a0f4c30506ee532ca5c400783d2001a2d2c5491a850cf62d2833c8d231a4c34880da85a30e041684c4786be0d8c5f14b8f968a1b8a5aecc7116a70d6c5e045c9892217224bec55b12fa2d1a59bcc651aa52c8e513836317f9287603f948491bb0d845e048ad8e6a156c2b28d76911f490c6c6468b8cc237021e0c6890d16036a18bc8dd2391078618b89a080ff18d403f83c103c10c5e1b18a928563468c456407f80fe078431a8317143a2d4c158888f06ca28aa465c37d0e164d6c465943e954319ec32881f9035e44b436d86d71a2a0d4a50ec31700fe07843078b7291974a3493d43178c6a01fc0f083170562282424f42b18dd2153c1219251291a4a940f28fcf032608dc158431780fe0784639831717ea0d8c550431783c201fc31a837d254a196483e860f05d24164a538b23062e287430383630cb2232c5f9820d0e121dfc14f83031c5928766c78bf72a9e086c55c431785d219645128a210c0e553c50e820d062e03b414f4b2380fe0df40f0865920fa529c6c686071af2079c18b4aa198e6183c50f4a098c1e223e3748553188d181e27e86068c6b18d4a66835f0c691bf6384857f0e8118d631a81e100fe183ca2c46359c2a280203fc1e10c6a0f0403f453193d60d8c5e0407f8dfa18d403f8b731412223c1b18531122e0df41688bc10de61c6444c889f10d6219c3ae8a9315422fec3838d370e7e2ff432e85b516ba1a943188bee954316ccab792a717fa19748d5874285a31c2c19f82d0911f231c4e8836106fa26dc4478a250e0e34dc1688a27067e16d44d089eb0de64482504ca29125f0d8c5ff48f1a23a1cfa430c85510c255fa447c5b30dde44844d046fd80fe23f231ac07f1c2e01fc70a4187830e2a82082c70b0209161e2c380da80ff077403f4217842e08645fc44c1898218d421184211e5118d67d084271e5513067968fad084a3e8a1efc57b0e81076e4978a9282c31d04a51873e80ff01fc0ef81db20721bfc0f0855302c2339c1ef8c710dfa33b48d2865519e22f5c2da82fd17122c8c7bd43df860a0e2c1e18a8d204d076e9b881df03c201fc37f855302c2145c2608b891ef61b84245915325260f0c09383df11e2409c0ed805b069a0a5a260cd45260d01fe03f903926e201fe4c381e103be40fc09b807f19d6223c67a8ce719c618d469d91ef19d101fe0f081df0aa604dc8d4903f0dd218d450484f719f2130436c86e1091a122c1e3915307be38c402d81f3166e357c6c98d891afa01fc6d44b3786b6233a504cb8f03be2cda31ac55303164c1c5048a870c692cde1ad8bf71273541c23c492f843a29e21dfc6ff077e2502478cabb07bd233ea768bf681df0a6414e80ef05ed232e600954f17f5209636e86e1119509c61be882483c309c41be81e1104b529c1a2892e8e7b0d8c4f546c7aa3e2fe2360ca1b06c62fc20f0c2710c4a0df482c862083a30df4a5381e103a20c5e3bf831683a30df4a5381e10d82074468181e30e7d1b061be94a703c207440f1862d24ea1d0c36b844b0ebe4de2316c37d288250022ecc3631431127e24f853186c60d9457c449f93a20d844db449d919e064c1869416848715d41214271966e1b0439e8ced0d8e09c427b8fed0c2e0d0c6778c7115522f5c6f5821b093a127ca7893210bb109c636385310e7a33b43608bd71e3e2aa4372862d19c60f2c6748db7218633c4412827110b64cfc59546c78e7a14c46768cf514ee1b1c671473d91e21b0439e8e152a4e38741ad9371127209c633d826904e2250239ece1511e21b9429886c10e7a18b66f386510c591cf6360853111e238749b8873d1c1524e670d8bee91e314c45728938918b23144784989918a262243cc8c510f11ec646287b0877f23141df43f3918a0fca45ec8c511792676462899c913b231444e46af918a1aba098c8c502611c964628724925f23144974567918a159a168c8c505a10ca6462832881fb231407e45c9918a17220bdc8c502f50c5e46283169c9b23148464e31918a38c26e4c8c51b91001e46280069c9723149f34b7d918a2df2724c8c5241d391e46292049c8b23148824e43918a543a550c8c51541078e46281e290232314408436d918a0db20e7c8c5039d033e46280ce98c32314630437b918a0dea57ec8c515f92d164628b449c83231490f4e3f918a52ea518c8c5146134be4628d2e9c7b23149ac4e39918a4b3271bc8c5253538ce46292b6931723144c54e2f918a43fa716c8c523b5074e46281d29c5723148674e29918a3fda713c8c52045036e46280da8073231401c4e25918a3f2a49ccb8f0a62387449c835b0baa2fba684c67b04d2389a5b9ca2b06c6300239ec67b178609a436f86d7230a0d5c09a873c91cb108480c45318d8223946848ced16e6143484a85310cf638946714b739a1233b447286c119ce11f45b9861718e22aa45eb8deb19dd342636088e51a123852710c863254d37e643588629a131b9471048e58d8238a4676893b19ea23946738d09243237e2714c1df1c29239646288e49c4f09c439e4e218aa2501492884e291cb463484a838f03d2) (ReplayFast.packedGroup 6 0x370c06f8f2c800b0014324452381f2148a56dcadb1dda3b8c12a8f6295b73e0c56d8f5c84fb3d5c793827d1ef914ce29986e2915b418483183a4857f468c7ff82be8e6b22b439a88eb1b292ab69a79312800700fc01e8002927b50ac49e44298cc210a253ac4cb1f55277636f83c492932b342028ae2927b36846d7493ba4aa1aaa49ccd9f1b550dd61ba81d6920739245a2899691a30e2c46848958de21bb4481482980fe300a361ccff0796343a2cec45709d9004e0098b5c8b13123c3848cbc855717a436e84bc80270aac00987b489a31b0c6e3430389f637c2155c01319e1073e047808b053905262dd866b254d004e70c81df1c320524009903f039e1c5457241cf8292004c81f8a74829338640a4835b039e0aac605893918250aae0e7814906b62fdc1058bfe839f05241ad82ab00261c540158917039d0aae0a4835b002640fc18182ab06b61bcc6f88bf885570aac60644cf8e2a1882181d03f1bad052670c8013029233ac37987171142214438a8b29005624ec0e7c77f0e120c0c0e74479a2ee38bc93e80da840b196c4e0414982921bcc672858919d90526009903f1c31033e5f984fb17e1004e49e80cf0292004c467859d040a0d7c96284fb13ad081646786e717e213ec6e0902c819f004c4a4801326e2052406780d38cb614aa067c0d30026033c1ad8478819f0634069846f0e2a033c28d819502921bcc38c889710522264410893d155a2c4480a847d287a0f1c09089dd0bd616fc0388347112a3ecc09f928709a2133c7a98205036a040c71949dd8de62ab438c889910422c4480a8bef17fe27742dd8bdc93bb1c6444f875d113221ac4ee8bdd8416312a588cc2d180e082c61a4aad983a30141058c2481a7034c0098949927a384a069c0cf02921c5449e956117de146c5fa8405068e034c7d7490ba29e46e414f40cf8292033c2cec1df0b39033e49e81490026242c0678479a8962c443f0820b88be11e2067c1370aa632fc38a818d263a196c31185bf1e8a033c720822504ca0a7414c820b01423e72485c1490cae24f4009890b06be1bcc38c8899106e276c4eb89d323ea4cbc4ec490ba4020526009890b12920d6c0a48c2f09f6307a0a4c6f30e32226442b85b517e213ec0a48c06955737a460c84fd1839239e12c88e6929324f44a48bf885571bcc155494992161bcc009835b05570aac6a5490b9216413249ec35b0025242e485893d03be365a49ec18d1217183c70c459d9b2e196c2a792388027004c70c44e38a9647e203dc357038e08da009c1df19d601ec00984e319ca339c23e86f30e2e22844288b2917ae184c17e93c719dd138e03d84e30de6004c6878d331be233fa271caab00f6004c37987171142214444c883709c6242c4a48d1f1a0216745ee490b8de61c5c45088511132208442b85b526262ab4188890b17ca342c49e84810b3a3432555c1210de601ec00987171132208442b8ca315564c4a5f2c717113220846f8943d19f501ee7e1807a97bb4cbc693407b99d61c545f2807b00562f7203dcbe50de61c5c44c88370aa604dc6738ced19c633dc2ae807b23c233a25f2c55300fe47e45eec6f30e2e22844288b2999e6511c6714b1186be5422469c8d316222efa488d43b049a24445944bdb846a2f92555caab155b2f745ec803b17b52aae10d8311155650f455645899be2338a2c3c5890b0d39be03f8d72831b00646cb402d805a06326a2c5bf1a89241e99e89068bab13fc2ea464181c619022fdc0e90bf51aa606f86a885eb153491b42bb85760bd26cec07f1b39045e197811687c3184c1f044938552124a3abc0d50ead37460da8dd09cd719549e447538e061d4a725d4a71c95390ea538e4296230d845884a41a5862ff251fca4109fe13f451f48258db22092719d1090301350e02f83e2967335fc27d8d72871b0e3c1c68e3294df29bca584a619a862ce45304e69985e0d6c68f4d11a9d6307a2cec54d246e028c2ce8557120d32ce699835b1891328e68f943d1a210be614782f8993f327c6598ca2993f13fc27e8c9e9ccf333c27f8caa9cb30d8c4d249bb86c626ea583c365160d37a627f84fb185926ce1b18e59136534861b189fa979b37a469049f5979a0d8c4fa4e65a9a20d8ca014c47988e54fc5064de986b630d269dcc4909fe307a659c4fb1965063e0c78d3a9aef19646bb87a4831b00d400f8e431c7e09840c680da818303042ad8de89cc311fc986411f861a047a72fc36514e5397666884ff195d19d622286749cb30d84ab24e5785d2074272acd77053135f66be8db6933b03b414d4693a76648942ab86928ffb10145fa475b8032127a283c5bf0e1a121c283875b0ffa0f5c4ce449d83921272705c0f10c5501ce098807293c7430c62149c7938e382c1b289e295eb1c5457a4e5387be288254fcd1d15252a165428361153d39461d281d51c4d0ae697682b89c9f03c414d450f82ae143a342c3910d0a4e0a526c3d71499386e2bf91be9c170d844e34dc18cb624b26dbcb0706ca00644ef4d7d86c20d8c00c89c29a3b0d8453c4ad38e36226441087cb298a0c4a15cc2b904911a5e34b8ad2949b16fc1ec8cf88cfb19f49c242b985720a620a9c33f06fe054c19940138026347427d8d0e9483293452041598e2205626bcc963209535de315829a912b22540be4d458b86211a1efc36317ed)))) (q (q (ReplayFast.packedGroup 6 0x194c03191a50e2a1704031802b0cf6093c3298647076a3794309874f019e01546d081df0a35092e12783c70ca61bcc03186e70e2a24b412581d7234a30946028c1d04821c62125c65300c61b9c4968715093645f438a80630936075c32986e7125a093c1e386f30e2e226441090c32742310c4ec8c3b0483227c3ae8899101609020ebc5c1049e194c373802b274219ec6cf8647063a08242554063855612b421785a1128e12b41558e591bae075c4ea878323820ba448085a1128e12b430982ab00c6092c32b86e70e2a25142c4897720b6227c1b18867148a0524521497792ee36d22c4c4f70e5207ac0b38d630b1215524bbc6130cae1b9c6ed8ddd15ee08d45288dcd0f9210146114947895a075c30982ab0cae375c3738715184230144ea87a522fa033c5288c1b04d22ff43148405128e30a22d0c1d7055612b40318dd713aa1e0c8e085a10c26375c4bb89a48b430d8c2d0497785d225da4eac2ab095a21c22d0c1d7055612b40318dd7152e16844384901855612b41278dc710e112b6256873d120126de1b189f6920312b45e045a18f0647044db44ad960212b44e88dd70556075c3098063095a168443d865712021e0c8e08a93136f0ba4309897784963882480ce5f17fa2c1c48086f30e2e225c3ea889f10ce226441082350b764a9c32e89b70cba1294365831b06ce46ec4bb490197fa1bcc38b889f10ce0d946db8149161d21ee38a917c8b4312b44e88b01095a2a4c6eb81d7095a168437987171132208444f886717fa184c4808bfb0cae21ec32e909512ee26de1e385e90dae47924bbd01517e524066eb81d7095a0aac03185a10c26092c48082e90f06470471049018de61c5c44f886717fa300c0a48b068b432ff430984fb15262fec5f982350c52300c82d955108b512b61558b0303ae184c031824b1bae12b41b189a10b420d841b189b68b430ba43c1914f1c4112b627f88f289570df44bb41d789560d8c0eb8bfe895728a40ebc1d70a6110be7248bc483af2c0c0eb83631432075c3798363093e1c6444c880b0cb6275422f8a2083af1bcc38c889f0eba2c045fe8e7109562404615842f13a6276c4ef845f03ae552427f90190cba362c4f3442f96022ff437987191ce212ac4808c2b0e320aac1b2871522fa2fec2df842f078e01c457c442f9142214444c8821101612b40ce842f1816541c2d0442f9bf210ba480c8a110a2240454a84ff288d12ae25589d106ca1c549e0865b15f112ae73886f313a20f1c5808bef0e320d9444c8bfd106e20843738af90cb629445fa847f2ab206642554e7185562fc2724c36313dd2c061278dc7093d276660290c3181126a6580836513b124064d48a9c8557127c32d8dd712021e0c72484f70d8a069c1554e499bae127c48087a51f3e1e0c8a781e105d23882719c36314692406480873d1202176437987191132202c24f865b12022c0c47983631452382e22f89d58e2a2752480cbc11606375c24f86f30e322264405886b17de382c30987830f4a31cc5fd825917ea38cc5fe8405120138ce362824e9c172fbc32d871517fe37e44eac9d50596382a710cadb02f22512705c29f01263c4c2174e07878e0f824d4c363135137fe33d8d2a9bf70df45504df9aa0e2fda6f4cf6d1de2095c7cd4b0383d6375a4ddc6e7240521c64dd887093730d941b18b02929b274c1b089b88d1b0d941b18afa87371c241cd468983aa079c346446781c6119a133c267129a45ac34484169baf004c1278d971b8f39ac02d81f29b670c2c6d94daf82ee2512563c67b1b5d2b1656290c3158d36ee0be81bf02b521ce07991b6848321cc0eb84031b7503be976824101dd37062fe84f311e936ee32e88f49b670c241f84daf91ea194c6cf86bf18f24e126d6c5e90cae188a6d0cef11eda094c12b8f8f1f361acc96f4d9f8d623f7c47a44f589ea1b743084d4b9b6602545bb4b6f89fe2dba699ce4910f10a5e047808b017e032c14b468da7ae1a32687ce0b263d3436061948e9a1349349c4864a95ab3f3ca6484ee95a311342258742935f26bc566809515150c5e2e3831690c32184989464984d21924684468d8d1e1a3406d42f980b20be223cc65908f12b3e5678ad5158a47845684a658ca24bc21c1c38314c926ae4d589a9134a17544d14cf3880a33ca685c659018a0b8c1608e5499e74d346fc956e98574c6caa8956e95d716d46158e2094bb1a5c5758add09f22b62529ca5d148e13e452948899112511a03dc26900f532fe1ff8c06985b30b401c46498dae1e122e6c6490c96173420b4cbd9cd6015c0f943b987724fc24bbc41720d625da658c17b0c9130b63d88c2c8ac33cfc2b093f6994751143358c2b115d2d6e8618b5a94370d440e3839492b7256c6dd4545943637fc51144958316153424a84150a8930d606c9124980f1b6436b83c493bb1b844ee469d818a031c34e40c18182301a616c415078926469e2829892ff12541e249778d1a1d0a331c7090d1a198a4b7c96f12ee264427c897e983306e47aa4bbd977a1502060c0c11bf615646fa4c078182381a5f2c6570bd113c68d184f08e4b170432987248b93171c65885c900712f76926938911e910b69c2842c84a33b6c1288edc965312e439385e8962336b46af845f1b2524f632b85c50bd10c267cf83091a5515e63308578927324f449c4ae59cc6) (q (ReplayFast.packedGroup 6 0xf06385830507730e2c9c193f511e10dfe243850b11790dc62e086530c9a19f4695433782a63862199c38b0bf10c8632385370e890bc693d94b925da0cca133c33f0159056624383d702b20f641eb890283af365427e8d7e83a30914526415383ba14cc03181530b7e0744173807123a6075c32d829d011e16fc0388f4504cd075e0e8865b02a616fc03880630e1e1b9c80982f10e5214a42aa41d182a616fc0e880630dce075a183c9230641054e299871506e214cc0e88063066e018c0e88533060e07ac1bf833f060a0ddc93d94b9245651e480f8033006e054c0c9947f0b261064111437f80c60744183833f0cae0ddc93d94b923ea407c199d4c906650c1e2998715060e0dc61748622866f0e04385943f057a1acc88e43078a660744031871524f651e4a9e85c51b59099e1eb824b84ca33e2122c3070be5075e387830506ee49eca5c812f203e31ec50892bc83a3018c373865327ae093c2e081d107ae0f6412293b503ae184c67c82670a45075e38a81d70e2a188c12282e9093d0916031824f03a217041eb93d707b22d141258cf9048a0fc2125c7150496075e0eb86228497093c32983e1093d07460ee824b049e1c5403181eb03a246e427b8d63100e0cfc8ec424b866e07ac125433780c607ac19b899b067e162219bc5c127ae194c3af81d5085d092e2aa89ba83a30774031871504960dc4329824f121607440f585c127ae1b9c19b82e723a60a7460882e7100e1c54311837f0772146c2478a9b0c0a17fc3948bcf24690ee638a83c10c450dfe1bf83b91c6d0f06620817d03aa396c1dcc3c10826191a19bc24f0ca60f82125c1d1049e170432980630dce1c5412581d70c461c3c19b947f0a7a4e141bb94490bfe23d219bc0630e2a092c0eb86230e1e0744127901303d6170437385a1060a0ddc371919b07720cdc02a84d5049e0f1c6f484070e39168603187150496075c31181d10b131b9c32985c10a7b1c3c18283772972512437185ff0a7a191a125c5890c26074412545898ca61b9c2c48728885f0cec0f3842e8b131c5431181eb0b82194c03185550a661acc3238535297114ce03181d106ee0e921b8c1d706e114a61828533297110be0bd86be87c31b1414f4371849e1b143c142f18e5252e4155c1d923d9092e32985c100c60ddc29183a483a30cfc03140cfa07e233a031c063019e2e7c0e8806305e200620e8c063019e194c8d240cf819e018c12582ab03a214a41b88013040a1b9c32d87290c161c541be86ab294e0b2c170852b28021cfc47885870cba0f8464f83c70e3a4acc217452b8e0e188a1b8c0cf05561c545c280cf04960aac0e88063002614a4102852b0cb60e5c38e8899113e225c450886b0eba3f4442885890b422eec9d9944f0cc20b2c15381bb24121a9414c837101d210dc12c87df244a02f449884051265168666894471939162664b9447199914ae6558cdb1932333c66f95291989074615580630496004c38a81d10a53092c031801905570aac125c0630212092a217ccab1cce235c662424b8a5610bc031871504960c2431184ab8b82370456f442f819e093c1e3842f0e2a018c12585890a52033c12783c7085e14ac38a80630496162482d871509560d842d0458997a20d8459245299cba334464e82410e39033e03185290cb6469403180cf05e214a438b80130b12196c37986e70e9e202c394837d0d560b2c471865d0e7e1b5c44386968d5706a414f46978e32227c3ae8899106e208435588e310f6197432f874323761cfc2ab86970e0e20ac567480b819e0bc438b8589101521ee573845f1591202e55a8ac315722e0c55b474f8de6018c06782f10a521c5c00985890e32226441b874f1cae2b5c5778acb15c211fc6bd474f80c6033c17887170b121c540158ad715de2bcc5658ae12a522ba22c4c5890a511c5e03181090a530bc40318529003112ae8be84aa8a531c5c29444ab9132208469889d9048212aa38bc52b0de61c5403181d705e21c6412783c70b824f5c0678db30e2e101c5b2836115462a541208a9c8e2f154c1ec83d715fa00e425a818929dd101e44c8821158a1c5c203836104822a0a38bc899104234c41208aa28a57018c3738653274114a60678a6e885f194c2958062819f14a403180cf05e22e7c00c40cf8a52033c3798063049e0f1c256842f0e320d8448d85a1969209045a0442f80c610bc29480cf06c2246c5a8452980c614a40ee80128a5314a408480628b130814031452980c6162429480128b13018c21784ad049e0f1c32980cf0dce16849d085888b430d845b245898de61c5c1b08899104216242d0824116b62d5a2d0cb7521862e422c4cb6116d912b6329852a885f018c38a842f1a0e042400981d185d20744015442f8dce018c38a824b0cae2a9a125c6570dce093c0eb802b27422b1a067c063019e154c373924b085d033e0678bfd0496018c379842f01a6081443d8717113220842568715182630146048c2b2186381c60744ad80c610bc10286f30496034c38b88991042202c32d871527822fdc1e38e0b0957278c612442f819e018c00c80cf0557018c0f280128497195c03180cf00261b9c12590cb0f05092e06780630cae1b9c55340cf80c6194c8d280cf0e2a092c178917d00c6042438a82aa85e3077c03142ab868e0c241788daf1115033e38a824b068e) (ReplayFast.packedGroup 6 0x8340e886ed06c629020e8c6ed00761814106836320b6553c7ec8899113e225c2d888570eba3f442ee83cb03a2136c287904c8c171974689450f8c0a19448fa850f0b4319e4689822a8a1f312c61f8c7d26da47ca26dd05b113e1d744388c21183a06145e1860d18490746302860b0b6221c46108655030a2f0c1348c250cba1a9c165819101da395201dc66d0c0a083401d8013142e553c5078d371b2d00ee33686750076181410681d109b61bccaa786350e323f6444f85b50eba29c45338a5b0e0e0df482c873f0c1a29b226dc605041a27fc4f9954f13ee26cc383837d1a6e416439f89f913f6197450a931283a3181410681d10de61934305860483a308344ff933713e21bc40e892c313f107460a089b28077181410684db0026074401d862883a31bcc38c8fd9113216d40e844db8c0a083433e850f13d2285c37985a12a9e136c732467d8c0a083431486f32a9e1c6444c82c5148621c469b8a488c5327bc2ea89f28a1f00ec379954f0a1e1c6444c82c50a7a290a287c50f149100ee4ff89ef0796177442e8629104e00ec4f846758cda279c4e789cd0de618141068a410c0a0834aa7853d13bd19b63768605041a18d4326cfd90b6a289a31ac605041a553c24f8a25030a4132305c141045505362b2814c86071bc41814605804e38622f9c63519ed172e03f8d608b4328141818a068b270d9c5e4458984b65394aa442c18ca203541608cb0853b0a745d14577a936131486a456195fe0d944eb453d86fa3552209c5d1082514ce9eb8724848b172c12240418082358a05dc6e901750ad615a86748a530ba46bb418f8192063a291c8cb2971009e031807f004d136e2bb8cba89a309a48d593da86f72b4418e402783ba009a0a9c8a110a2511a013c153292e009a0c3c6551e2a07cc305808b0146061c1bd85cf0dbe351c0c4922882a707740a9433784d239ac6e38cbd003e008c5e5816b0dbe53f4914415382a6148a0b5c00d0b9e105a0a9c1530f4a096417481eb20b6226442b80271e2a1344639833706c605ac51b9495134505ae82d889910d61bb451385b523c644840b54337866e009a268d05b1132215c031833706c626ac10d93130bba28dc1e58a44866f0d8c0318a22858b215c26841d1948a26b41e5821b150105ae20289a6804f009c60141418dd20cda026cca50b25009e162815304e6416c44c889f10ae21ac3ae814102d6009c5fe935d262601340e8849b09b6302c60987630cc2156c6fb883c89b7416c44c885726ba21ac2da889f0eba14f20e8d05b1132215c98988971fa2227c3ae886b0dda074454a89191816304c10886690ec6096c330925b177606ec5ca86a4804f054c32a816b02820b1401391a50a65061e13489b106aa2f24229818682d7054c16281e5004d05060a982c520b6226442b814117fa14a45f792d917e1050626d8152804f416c44b8fd1113e1d7444c886b10ae1bb413981eb02d6009c5fe93130a52158454a89191816304c108876304b62eec33481408ac3215c5fe935d0b6a21ac29ec53d17fd14a682d889910d61e94639825923c613d63fe8bee804f05ac0f584db09ea4d0401344f5a0b6227c3ae86ed18263c5413482cb0a51009e82d88971fa2227c3ae8f151b8e32f41658bcb004e22dc5e88c430d9a47cc1b382758cba2f22013cf15059609a482d889f0eba1bb462788e3004e16820b5c1eb20b62284428889f0eba2264435885704e605ac27a8bfd262609d4133c37704cd13d69a0816b83d6416c4508851113e1d7444c886b10ae09cc03187150be62ff49ae931302d609d60e88a95123230146058c13042213fc2b0876304b62eec0a0c56305b205020e8d2d90b12552460e416b8cb20ba43d2878310d23e7c8e0865d0cd61afc0e880f122b645f459f827515b6251428d816b0e1a13d22f9c4db0a67416c44f875d0dda3c5413482cb0a663c54165826920b6227c3ae86ed0b12238c01388b70b4319946254589989e1754612453d8cc226f2299cc130a53009c4718665181d148e031904c89b70ba478a43e184b21a4a19bc65524c10b160318bf8853b0d841b189ca84f7079424f41d1981e0f2c610415380c607ac0a9849f141241320a9c1eb00c6054c484905b150a22642918361152a2a742ea8a9682a707ac03181531752074413d84db0baa53620e8cba116ce17545bc415380c607ac0e8815300c6077482d889910ae1bb419b8871058a26e4336868c82a714a482d88a110a22d2c1f0815306c200646248c1f288e315c3bd865108060a74a328c5a8a530cdc81a452390ae29ec5398a7d09a30f2c268450f87964afa209c3cb1cdd0f861b08c0c866f416c44c8857136a0d8499f836510e20f2c4e942c5a812507c2ee429d831651449d085570daa51d2126c24d058a0e9214bc41304fd092e713837b0749074638a80630c41054e69d836116de2e5a031c06302a60cdc1f08613052e0a742df807107ae3d1412581d0853b0cdc2df83e100e2196c031870f0c26054c37383052336016c14e8c77053d10be985848916f90fc681f8d9687c3054ca2c43c38aee42542fe850e866f018c1f083f1066e10bc102830507163374a8d83c3270617e426acd0d118910be21783f102a60632217c06307c21c5431182b98e162652077c0ef0571101e071895087e3266c683833687c30cdc38a802b0c45))) (q (ReplayFast.packedGroup 6 0x32a49a094b906ee0e9417681bd034605ec12592c701fa0a5c0f4442b88564342478d27b04da4d0419f8377121110ae4788c5908562c32484c3a503ce0bca481c669045618143ee490186ee0cfc0f448f195da31645d340cf8e2a033a46bc4030cba23d45fe40cf819e45f2465c987125e077451448bd8e421c0430f48b98aa622e2334c705068219a482448238212208a18dc6f90636249482046d18d6623c2259c4b317e514b629680ac8d67042426844b386b6339c0ee8d3886e318640154329860a048a0ffc65104d20ba43d281910da2471401b805903fe404419485cf273505ae30c816b00c622f4600416b81ee186401586130122179c1b88c0118062a4c5fd905b113e219c24f8227044a05ac39c86b3060a39042598bc1082a05245fe48c9844e392a1b8c61906e222f607b802b101b0d8c515437181ee1864015880d093e05ae2f380f70c3200ac30986570dce089439c8a5102d64e541b8480d81ee184c1ec889f10ce179c30c802b01220d8c51289a1145a127c11382250d661ce41828e41096627ac20a8149144d1ace1a991fd12d209fa259c37101ee1864015816b27290f6638c905b0dde36921b8c0f70c3200ac24f861906e20d1c29683d886e312cc1b880f70c3200ac05680130d6618ac20e46b3896602b4009861901ee00ac06280c3018e105c01a85ab84d22032259c0f70c3212cc0638417041214b430c80ad005652f2296c1e7068d12ce07b861900561f7407b86130c320f641a38c8d1b622b0467a8b051b450f6607b86190056195c3e4852905d2191451d86bf0b560cea1b8c0f70c3200ac32b8c5d049e371c32b8c5d049e03dc30c802b270a031c06c83b506e238fc1ec8a3b05de47e40f5855486e318640158613249a195c37394c902d631742e0824f270a41ac1b880d703263f3c809933b0e2612cc276416b8bc214b40b580350326030c315841d12ce09fa20ec65711b209a4359829a82d705ac20e452da0ba31bc68c841683f3089c11280388007000c03c41af947e294a0a3c6e31ffa046c6e440f78a5a37fc07b81af0dfe44b4228870b0db607e40a38a65225a16a419d414783f60a24637905d045208fc6e98b3d12ce16142ba851b201a056c1a3814681ef14b42e0912d0cae1b9c2f4897b24a1020632b80810bd23f848dc86be810303dc04086be8a5b09fc5d5852d23f1222e076862a8de701ac044843b213d19e637485530cf2077c66142198b42004a0edc21903b519e6374855324a117de1ad8fc285eb3f44399423f911622f400c86510bee0bd401585e123f219ec1be86470a9a417411f841718f2299217ac5f7117a0064445941b0046017402c82f50cf208fc6f046798ca219e48c986be8cf319e431045f7917a006444586f30cf619e42fb46f38de6153462846f3911622f400c822b005623d43798742917b1544628488b8c3208aa443c36313f91936326949a8b2b32942ca4885a4521b7c00645a5a416169243dc55d09f2499c3d944e5964e0d845e944e189ca13847fe441190d210444b548718bfa4b22434c4330842229a42ec7e712d520ae3c887f509961104a2993ec901735d47fe43178d0e0c5a3fec0d921ed1f8e5f58418882701fc6ce84131ac11f7e9a9841685ef03e417b47db818a45fa3bece2509791dee2a68bbc863f0d8c18f47639f1211047c8474f8c8a1a7a3a2c58b0d2a24e439a8fba829b16ec0a6424584ca091239cc65b25da09247b280c51ca90c7e2ad831e8e4b19846ae45c58cb6171411285e88e2f1b747a28e248bbf267472a42f18e161b9c2ef82f08e1b117c6ad46f38412374a355c5c100091a5e24486e9167a41b2349c59b24ca526a257c55b05fd0f5e6ce855b1b050bc61ec84af07ae2e3a0f4c2f10e1e07a2346cb77024a272210cc21b04322be2091c66b02464a0c430467d910a4b5233ad353083904ee2a9813b1576467a336c513209119a618283771cd918d623783db0a3618d21dcc3050c520ee2326d0a521ad18d639c8d6316223ef2314c305071647f21c0c387005902ce0ab943f07021f6c54d80b3167647ea306c87302f9035606a80d70d3d15de43188af0aed177622a84570e8516e62dc8c191e9116e60d881b51e9900de01b94668b6f0834a7845a183ba00ea287c2691435136e1b189fe88c30df4268436f84c2036a1afc9a906c626fc4d4403b8ba200ea18fc55d1495074601a8192824749bc3f1885480770d7c0e8803b0c0a083426d850f0de6553c71987191fb222642db85b915020d8c4a68a3914661834302820d0de61c6444c87cb05fa0d8c46483130096225c7e8889f0eba4bec18f86551a2634dc134865d147a0d6454486a50cd2158c1b78461001241ec3f48123079d136e0e8803b0c0a083426d86f32a9e38cc2d085dc89b7074401d850e86bf00ec3f081d10076183426d81d100760d7c28786f305fa181410692fb063e171c7ec871906c616dc2dc8899113e23244a68a3903822a043ae8141178634dc0258a2f0cba28f40918fd31512491c352874b03760dbc21b80e90ef9136e26d81d10076183628786f30bbb18141068fd906c616d451b450f86c627b226dc6050ca20d7c5c5877b0cf208ac174831d04c611b40ec8e4c86bf074401d8605041a553c71941d197de00ee01d835b00760e5c0098397013f0d7c04f403b80760d8c414803b0c0a) (q (ReplayFast.packedGroup 6 0x248ad8b3f1f123e44062850b0966132c0b140c59f223e247c784c529f612ca05fd3a90a0502f68ab846e816f132404dd3670f4d02661618f7c812f0af4229911e810f038ca2f809880eb05a47a5403d887210dc7c988111f21005e21383728013081c7c880c70186031471680f91e4e3dfc00b8f3d007a1e8400482b11ea206d40cb81030301002601e8775018603140638e2d1e4e03cc772800901f63e348d8898f1f0e4e147c5403d818603140638e2d13523c9a00bc0c3018a031c7168f2701e63b9401e8009040e3e440cd86db0dc203ec7c680bf1d2604441198f51036a005c03a81fd0d5e0e9c11782290ba2179c1398f87084e46c47e683d080eb030c06280c71c5a3c9c04180f31dca00f407c8f7f01f63e341038f91086e03744a28f570f462b94141876705520a8c3b98f931efa263c04d89b31f15005e07c8f7f018603140638e2d1e4e03cc77280fb1f1a017402f89451eae3e1c3d18283219246c2004c20703361b8407d8f8d0a3a002400b8f510a821c9c0768f27032e3cf407980f91efe01d402e805f128a3d5c14f8f870506109c53d40758336147400480171ea203b479381971e7a04441038d23228d005e4d2819b06963e141a78f7d040e3e440dd80fb1f1a10dc06e80171efe03d47728065135638ea00bc19b069e3df4043834b1f0a0ab41038f9103760b2c13c801701e63b9200bc0fb1f1a081c7c8843703361b7c36d86e101ba3a4c03a8065007a398c3f68485128a3e2c21381471f0d002607d8f8d040e3e4421b80dd01da3c9c07980f91dca3dfc00485991f1e005c0b48f4b012e41dc05b8f50812f00f403280830f421e5c3b48777017a1e8c1668096816f03e47bf80f31dca0ac44484017840e005c7c48f9101f63e342cc8f8f033606d40dc81bb1ea23d2c7c2832f2511002607c80f301da3c9c1038f91022e02dc00485fb1f15045e06e80fb1f1a081c7c8843701da3c9c0798ee501f23dfc1ff82471f0e066c2b684c306023d2c08b8f85054e0a121ffc03d1086210442287690ee620643d1809705a611a2180c2071f22031c26184cb23ae3e22123c4270602264a103c3ff1f0e02fc06380c51c723dfc0618e2d1e4e03cc772819b0db61b8407d8f8d1d261e9c3b287b7048e108c7c583b51206557c7a88627080e22440cb8f3d0222017c01c86af040e3d5c9458f7c880f066c05f82831eae018472043ff817e031c0628e391efe030c7168f2701e63b940cd86db0dc203ec7c680dd1d26109c1ff8f51130a22940cb827305063cf47ab811100ba1abc89e83a70ba24eba1ffc0c3018a031c7168f2701f63e3421380bf1c723dfc0798ee5114a0ac60cd86df0db61b84749827926763df2142cee5007a020c0cd80dd1b8625140fe9292833726941428f87033602fc06382b1018a38e47bf80f31dca03ec7c687a7114a1d943b78273050609e43f3881d1eae3df484b91f71f26189c32287ad1f150a160cd80bf018e0ac40628e391efe03cc7728247848e22920cdc0bf018e0ac40628e391efe03cc77280fb1f1a108c2138f8b1f0e0ed44818f51050a066c44843ef8992057c7a542cf89863532158c0fb1f1a031c7498f91080e16647c780171f120ac443883ff104a4002158c4dd09a60ac200bc0c3018a031c07d8f8d1f2238b479380f31dca00f407c8f7f0ee23e2c00b845f084e26d47c38f93076a0aa416787c522622512167cf8d084e3e1c7bf824784e60a0c13c8f57048e3df200bc7711f16030c06280c701f63e347168f27010603cc772806501f23dfc21b801704e60a0c13c8f571efa19dc8fb8f930c4e0aa435184931152158c8a2881a802f030c06280c701f63e347168f2701e63b9401e806501f23dfc21b80dd10fa1dd43bc90990ed220743d189a708ca1a8416784850abe1ea41f78f870bd6005a3b8c0fb1f1a03e47bf80c3018a031c7168f2701e63b9421b83ad084620144c787750ee242643f38d4d0ab2102a402c0fb1f1a108c06e80c504e60a0c13c8f571efa47dc313840d100a1f9c3b488130f460b4c232440781f63e347c8843701da3c9c07980f91dca3dfc01e85fb1f16108c0048407059a45822fdc0f31dca00f407c8f7f0bf603ec7c6843701ba26d42319161102a25143b9887d04e609e44c349b581f23dfc0798ee501f63e34063842713663e1c7be83b50832189c4da89ab0f7526d61da928b22623d5a4d9c427222e0ed47c349ad9f16108c4d684628bf73e4c2fd80f91efd26b640b89ab8ed21e9a2fdc0fb1f1a17ec40b89a98ed203cc4ab49a79dca25147118f56934b03b479340099dca00f40328f7f010603ec7c6843701ba108c203846304f2204c7be893700123d441a68f8493473fec7c5499da8363df24cac9671ea1011e452804704e609e47ab89878cee3df24bbc5d100fd058e0b18f4a92af1e9c772495183162a1a4a6c225044e34ca4a3cc411ca91e1636f8aa106921e12499c261053500b601680db0326255a460c65504d22f244d891ab1182114c34e8fe31ca9001632a91fd04d21b7c0024931a73a1872497c6f70cc24392492cfbb14ea3d3a491c363143d246e37d86f519c124662a8890b83d63862484c9fd024a32b2481c53b1ba523c65d281828d1b1bbc57842ed810e4602137c24b003109b63468b0c849707749a0890303d30cfc47891f90b8249ec136826f060a) (ReplayFast.packedGroup 6 0xf72086c05507b903ce01e8f3d032e040c3b2876722521dcc0798182820f111c20f40f3807a3cf40cb8009036a06cc7c88f8508a238f44c5828481db00248ad8b3f18d1037601e92951e7903161da80552395026628e8fde810700f479e8103088213146e8851d1fbe3e1c03bc79517664522021c009008646dc7c6804307663fec7c5807307f211547c8808924463e4c21888ab0bd63b94073803d1e7a00fc03285971012026415a8fef1f0a205c3b48077128a03140418f26818b119c13991928133010c4048f8d07663fec7c5807324463e4c45583f905be035c00483db0a66018c30a895a81070ecc02d83dc80e7108c1ee805b1e4d01761d983f908623fec7c58f8d1dca039c01e8f3d007e165c00480790ede2074231842303be474c793404380863e1c2cb8f8d00ba017e0bb8ee480bb011c4d140578c561812023cd1b21be21a2021cf871f1a3e3c01e8f3d09463fec7c584211aa500f6076803d00be3e2400481fd006a01cc021403d808e3e1c0fe80290012015c7c885a91f1a04440b68ee5007a010a02bc0571ea203147c780290b2e131c490879b200a20cc3b585010936066c0fe87a7171a3c9a02bc067008e3e1c0628f8f01ba3e4426381b902da3b9402b8f8d086e0a9a02bc1fd008e03141198b7f02da3b9428e805f1f1200242248989027a0a84014859700ae01747938f5701061e9c06f87652ae61edc222928f01323e4a06ec1fd0392259c11b8f8b0a3a011c7c380290b2e16a40b68f8d08223b9202fc047018a3e3c0fe80290b2e017c24d854f0972044c0ae8f4b099240a441787f50f2220ac6a686ad1f2226547c5405f801207f41018f2700be3e341f3802902ba3d2c06e85a90ec503760fe80c51f1e011c7c380290b2e13248b787fb200a20c435685051ea21814087943080bf03147c780471f0e07f40148597086a044407182a708c63b9440b815f213235447a54047818a3e3c0fe80290b2e002402391d30a923c9c06e8f8900be3e2c7ef897b03ee3e347c887631f26038c262823302ba3d442dc8f4b0502041c0b889811026199c23440dd808e12dc0fe814512d9017e0cd843b03fa002402391d31e4e03147c780290f4e026c3b784c5103a3e440b185a31f19011e06280dd1f1a3f8477281fd23aa3c9c0238f8900be3e3c3d387650ed61e4441880f3093604f4086810f1e963d4426486ac81e703147c780290b2e40a407640dd808e3e2406e8117018a3e3c02f81fd0052165c0b68ee505623c9c3d383e30ed620c42f3860501e6141208bc43500120ed47c58117102e0a8c0b1c0290b2e039c158819f08c5045e0628f8f03fa42643b48d4d07de3b943d381171e4d03767c4843503fa00a42cb800901ba0ed47c591d31e4e038c211803d08c63b9440b817321320b3a06ec49b1f12058c0b98ee5018a3e3c15880dd1e4d05ce7c480c51f1e0fbc259416389363e240628f8f0052165c2618501105e1fd46a68f8b29f615c46e940478336011c7c6844900be0024141404785623c9c0a283b300be07f4014803d08463e2c048844f18c2163c4b691530a0e0fe201ec7a70ede20743b3877301be00a42cb8463087210cc7c98f8b0122011c01e8f7e828b058c1d98073821a3d2c0878f51036203fc0628f8f00e60514802876b02da255a062c2ad02e63e1c25a80c482e700a411482ad02e63b94153843708663e449358f8a856300240fe8202855b05cc7728f89055a3e3421a82a71f0e12d41538f8701ce07f401485970012474c4b28f27076a26b2156c5ad00510a9e0fe80290b2e044468d90df114d0a8e8db8ee4850b3df43548f7e850743bc8fc8472848f3e4c1548f7e845316b47c6420789e613aa0fec1df005106de3d380df2311069e35086bd0d623dfc7c982a90f55067e2118f2682e31fd43c883e9002a051208bc0090405044600484270087080c793402982e23e3c021802922fa0d6c1b18a7703ba1b04aa38a2a805304447c380091fda045c97a81811f1a00a42c5851d1dca346c3b287e712d63e2c228883a822f3e4497a8f8f02ba045a0a3d15b1f19045e7a584c7096504460b881471f1e045c0888f8883033fb4225883a828f130c0a38ee5022e3e240218965076a3e2c04d8163834e3c9a0a3c05f00123fa208bc043018b017c8aa4043808604dc72940738986131c1fc84551f21010e08b8f8902c60ecc25b84b1018a3e340a38ee501ce010c7c7815d1e963a4c2cc8f9108aa2ebc1fc9009098606047a886ad200a1dac3d390bb1e4e3d5c04584e100e5060602f808d021e28c20b1c1471dca03147c680431f1e045c7c4815d1e96126c7c38b7f1a361d943c8818101ea130c0b141819a361dbc40e876b1062140443484c31345051e0048028822f05740a38117098603147c68f4b0302066e0b68ee483032e4c80281638d5a08cc7a84147822e130c02180c51f1a10d41f38009261605747a584ed0b0215f406d82a102da3b9407387f9162e06dc7a88f85033e0de48e6411780863e3c088c0f3096503d62cc8f9108aa3fc206ec0dd01e71324076c15d1e9503765c9809b200a20c47c585010b323e444818f5102ba1ab47a540438a1612d47c380c51f1a126c0768f8902e63fec7728f8b0086346c21083ab01b903b625a8f87018a3e3424d8009075204dc0b982031dca3c9c0218d1b084e03769d58766818b))))) (q (q (q (ReplayFast.packedGroup 6 0x3e22021d3ed09961e6c3ff916e800700cc01e8f3d00863c9c0878ffb1f1201147c6800b01c6065c7a881771dca000c3b281691e9620ac0348f90808b041c019404380b6002405292e9076a0f745cf869a806700f40198f270086013c028804500aa3e1a022c077032a01441dd844f008a3d440498f91036a00f479e81031f1e45243c3912911e101de0198f270086013c00480a480a300cc7938043009e002405280931f223e3c7c484c5007a3cf40228f51020600cc793819500ee3e1c08884b28087024c7c880451ea200cc7938f8f080600247498ee50086021c0728f8d1efe111c02882f91f12025c0ca81a901061aec23a4097898a00f479e91d50c0a3e1c25180bf0f29024e228803d1e7a01147a8810300663c9c7c7800901263e1c04b80a9014e03ac0ca80231dca452411e84170f0e02bc28e9164812f00f479e80931f0e012c0228f51020602140198f27001209cc04b8023009e0164aaf8ee51eae189c03280fd0542098c7be81f504ba1eec3b4874d1a360ea47c680511f11025e0498f8708a200f479e80451ea2040c0198f271f1e0024052819522921e1c89481a9012e106c28e8183015e06c43c48f4b0133059477240979d260f92049c0331e4e002474992e912f60f947af404580663c9c00480931f2201140ca91c312cd01160228f8d1f1e024c7c884510a764e147c3803d1e7a025c7a5810122921e1c3fa8d5109e63e2204bc0331e4e024c7c881a11a79024e0198f27034200cc7938403008a3e348e080879dca039c021404580663c9c0048e93088e011429a8087032a0294a19802307ca1062043c0450a6a00f4920800900663c9c2238f8f1e7a021c052943323aa18ac0118f870c0a106425188ff148d021e019806183423c9a022c0331e4e068469a40339f1e024401e8f3d00663b9406f87a7008a3d440cb823d01e6002c04c8f86808b00cc7728f8f008a3e243d3876b10621d9c3f587650fea100c0308f91007a3cf429d80871fbe3fcc7c384c309460ea48b783ed0a060f4c221868c808b100c01980611f223b941dd8144806700247498093008a024c01e8f3d1d26002c0ca81971ea206f40b283bb089e3fec804803312ce23840c940338776113c804924d1ff60244019801f023a046c27785c90441024e01e80931f0e031404340939f123e3c0b28f4b099200f479e81010126025c0438f9122de3fac22186b11f25025e3fb9073033a4522049cd87200e1e52043c03d1e7a067400540619dca037c02140458776113c279804508e501460048e9309e60eec2279363008b1f8c23840439f1e3e2c048803d1e7a3b9401f8065001201147c68599086e01e46e787650ed61fd43c888011062361c7a5806100a23e1c25187950a023e24261950509e63ddc31392410bd617f40df8f9301b60a847978569008625c44294061907e1fd421b85991f16113c2298f891f2613144ba85ed0cca2ee428286670e3215ac1d789371bbd01467c780451f1a16647728437007a3cf401f80790ede207423187650f22361c7a5876b1062373c350809100ca00249c29241037e036c15089371ea204541ed953d021a37247c48063098a1412022c009088e11c47728009008a00549b040458b2e3e3c01e8f3d007e3e1c25180790eca1dac3fa88310f2a14047c484c31ff5005677280151eae002435086bd0d623dfc4a28f9301ca0aa473a876d0f8e1eac16e8f2704e64ba200ac0091d26179c022846b0d6e005439440458bce018401e83db1126454c71285d70c490056238854f07b5002e0058f7f010e3b9400a809300c2179c448827304f22672005c087027a09cc77280150126018401e8f3d0226040c7a8808d02023d2c00580ff00a23e340718045001206dc3d384230ed23e2c1da8c61120607ec7c88f7d086e025c15d8f931f0a06ec1764093810e0144049813d91223b92089c01500a200f479e8045010e3b943d388910ece09cc839812b0936024c2f38230812709cc04980090226241413e410d919601541ed8ffb08be018426180630a09021e0af801480ab0ed441684f2802b3e347c389851dca00f479e8015002f05dc7c7401593261dd43c580e30946452400a801680a33e34071803d1e7a011409e8f8f00aa3e1c2518993002e1dd400a805080ab1a847c6803d1e7a011402a8f8b084610cc0434055821a0ecc09e8f8f0d423e3401e8f3d008a05b47c88599086e373c77284f300aa20b20b6c10d07660024151814581221e9c27989030289043609e86a11f1a038c01e8f3d008a024c7c48435010e108c7c58091076a05b44bd89030a6e41ac7a884bb0a3a043477280f3000505b67c68f89086a3e3c3508f910b32373c2348ee5102620ac0b1c1651e9504f60bb813c82bf00248db413d8d423e34071803d1e7a011477289851f0e1e9c0db87650ede108c40e8f8b0122043c7fd8f89086a11a42cb813d1f2204d483581459ea21474079413d905601d208bc03d1e7a130c26f8e7f1e95044e7728f571efe251447741118226002401e81108227142c922410f876a130c01e8f3d022649ac26f8f911e9606e462690050ed61e9c0878ee48227044c0838f8c8227044c772850b0219044e26183b51f12038c01e8f3d008a01e421a87650fea0fa400a80751726401435693ed1ea2240c7c84111a3a64fa4922410d876a0432087c0550a16) (q (ReplayFast.packedGroup 6 0x3e141a689991ea1010600b8ee501ce037200ac03d1e7a005c77280650002000c7c580890012052c7c9843f002a3e3407384b3008222ec26f8f911e96045c08081b90f26422c63a8e3505da1dcc15082a91f0a3df47bf83a105de09cc145898f1e4d01062598041002a3e340018f8b0002052c7c9843f0766005c7728f8f00863e442cc8d5900a240fc0394043802e12cc000803d09ce05f2020c0171dca00547c680031f1600040a58f93087e00f479e803f0b2e01043508dce8083010400a800102963e4c01e804302960ecc98c9339212a0fdc40483db17ba018c23b4043802e01740004041802a3e34000814b1f260ecc0018f8b007a0fe42c791b326324ce484a807310120f6c0318dc10c26256c6de4015802e0004004844922b60054239401782be00f479e8f8700063e2c00b8f8d084205dc7c784a31aa63e1c0018f8b002e3e340bb8f8f007a3cf402584a3218e14742108001246222fc07a8d58802f05dc7f081631f1e3e1c004908f1eae013c01e8f3d0202019c25180031f160eac0258089084a01041ea80430eaa1d2c3a887c70f261e346c3812d1f22086c00b404380063e2c1d58425007a3cf4251804b00820f540808215042204b43c3878f0f221f1c6c381a71fd63e42020c03d1e7a040403384a300063e2c1d5804b01121fc43f487ef0f8e1e443a3878d1b0e04b47c8820f002f069c7f5400180020594772803d1e7a00fc0218041032a005c0018f8b1f120eb403580891d26026c6a680b11e4e1ffc83981a10ede3d4403e9295020603943a581291efe083c8658f5700b20a4a021cf8d0002010c07380988087000c7c580171f1235343ff876f000200f479e92950131010600b80011f12000c7c5803d1e7a01047c681651dca00fc07392ae8083005c00080031f163e2401e8f3d0012059477281691f1e026c7938d4d23aa1fec7c388310946015c2814017800206fc7c4803d0012130c00b80411f1e13147c8806103de010c7c68ff3194249047f6896f035e0b440df803d1e7a00240ad9287003e3d440cb80a51e4d010e7c480411f1e000400b81651dca00f479e803f037e130c0018f8b0876039c028807909f21d9c839804302b64a1c07f8f51033204aa021cf8900823e3c000801700c20594772803d1e7a00fc07380790eca1d9c3b987e7098a3e4426180751f0e053c0218001037e3e240018f8b007a3cf432084231ea2414c3d740619f1201047c784c51f22005c00080031f1610ec2cb85a91f1a0264028c0031f1600f479e803f01ce011c03c8f870ede2074231842300871b14793404182d2000200bc00102d2005c7728195098600040df8f89007a3e3c2628f910082007c6dd81df00860cd40054043803a00040df8f89008601447938f8d00b601d47c340419f123e3c2628f91002e3b9426181df000206fc00590030002046401e8f3d007e06540df80031f163e241d6806b01120cd40218f27011606840288f511f1a040c073807500f23e1c3b283b70e8e07c401c400b9f1e06540208fed0302162c00580610ef5014665083911c55010e00081bf00063e2c7c483ad0876002400587a708963fcc65087651c7a147439d87e72692103a00bc16500033e247a580430002132400b400180023d2c0018f8b1f1201446a6406988b21cec5db4051807a3cf408080031f160eb421d80090fee1fec4019005081a4fb435692f31f223d447c2808d1c520d349a440439e963e240018f8b007a3cf4772803f008601a46a640439dca00047a58f890986132c2648f911f1e169c0e1803d1e7a00fc0018f8b1f120eb421d80431f1a039c03c87650ede1fd43f3881d204a1ebc206805108c901d60e180031f1610ec68d80e70eca1dbc8e387e7103a1eb44b5833900a3197c28e92771f25010e0048076800300f479e8f4b0202000c7c58f89087600240008f8d00a23e1c02180771f2101a63fd87ff200a1dbc58e8c4c80a33d2c0008f8d1f1200240348f2700ea3b9403b8f910372014407091b91efd01de2d48b3e80a301d477281771f1e132401e8f3d0202000c7c5843b00d602240048c4d2112422c8dc80511efe11cc810844d1f2501d60018f8b00ea02dc7c7407581be00f479e810100063e2c21d8089001216b42378b3f01da3e440dc8051211101a67a580011f1a000c7c58f89087600f479e8e9323aa06840d48f51036201a47bf8fe11dca00fc07280751f1e16b405e4075899201e40b8876480d3475402d82932195000601e8f3d0202000c7c58f89075a01ac0448009084610847938f8700b61b1497486b5032a3d440d8806901ce03a47728f7f02ee0a2c1478f8f1efa3d5c264800103ea4572034c1b1007a3cf40808f8900063e2c034879321161e7c3798183054214847c881c31c5a11647c982a9055e3dfc1458f7c80d306c401e8f3d1f1231342648f8f02ee3b9401f879d00f1017e224805f22b624b4052405f8156438a028c6bd0d62091a027d14f1e4d01163f58803084225ac1e8851d0ba201fc2c5403388aa237a001c033020e3e340278045006601d421a8033009e01540018f8700a23b9468d87650f221da4073806500124fb47c885a7026a03f47a882a1010a06c484f4055807a3cf4080807480a305dc019404f80063e1c019804f0eca346c02f404f8986000c7c380330fea1e443d48f8909ae045c7c840459ff6) (ReplayFast.packedGroup 6 0x2b0406e80b10dce2a4c55980df1586011454f865b06c626848d2892d040a2ad455c8ab7121e11fc27f859f09b1011606f8ac301ba02c454980451a39037e560872b01ba02c43738a931566416c44f875d06c20d8c53c89a10cb60424015892d157e232caa48ab881bb2b04013820d0ba2168403f8ac30dda3f6412585b5157d02fe1ad8aa8817b36c46d48da31abe05346c440b7991e02c405b88cb18fe0d8c4f580bd191a416c44f875d017d02f605e88ca817f1b9c46e8b130cb604244968c8b2a92321205ec8dd06c62c4c4f58109040a2c7c6458c8326fe321205bc0b10c3200ac39e40b18d8e38746768bf9016e366ca5980b112aa19648a881ff1b321b948d2925701be35a46c68837017a213405f40b78162387467686591b3a03746cc905b113220dc47e91a51ad2037c36a80e1016e07946c640e1912e3f446ce904f0a4e0d9c5468d8281bf02c432c91a51ad24e8406f8d831cc2356a06fc92d016e363206ec185099d036606294050a1e342c8fe40c584d21b54391850e817f02c46ce8659274207944478d828163387467680bf190e02c43348d9a816303146b480bf190e38746768d9d00fe1bb438c80d91b0611fc19f830501620c3c163873481b302fc6438e1d19da2fe49c794b2818b02fc6438e1d19da367446580d9018a03846cd86ed0e32226444b886b1fa2092c93d83e11b3103166ce88cb09661bdc0628d9b0e32228442880dd0162363206ecd9d0aba13f44668d5a81b302fc6438e1d19da01fc6c180df01b203742c5866d1b35036606f8557017e321c70e8ced01c203646cd40e18682415a06cc0bf190e38746768d9d11962a2433080d881bf02fc64380c51b3647ac06ecd9d0dda232c05f8c870e32225c7e88e1d19da12cc47c80d984963662062c0bf190e38743348cec817f02fc5fc83631446031405bc0b71b3902fe5fc94b3017e03166c68e1d03ca33b205fce1d19da41346cd88cb0e1a02fc05e927f1ad102fe6ce86f917f2232c9d3859b06c20d9c4258b4b1fa2558c39782751b3102f627c80b991aa12ca05bc55d0966155c4a983d6816338746768bf906c6079451140af8bce474c3c140ab87be029e0ee8a20813716ec9874099815a19c40004097973a538c04ac60b17f9024e37f83b8811b0b8c499408b8086208a044c2350002021ea1d824c802b258428b83450c1a1b6425e40078aea001c65d8243002a546c0094015802a021c12194bc802b001c383931105be0052043c5490aea4c4428c83be800f234404380890116021c9888683000d02266a785750a920224694408b810e353c2ba85490e82022636c827f0a7d021e0448575010e484c30e408781124c442ba85490116159c04385ae811702242ba89410c35022612185750a9202242d285430a7e1b643a0834d031645ac009851916e5022602f857501122504311408980be1b9c2a484530c7615249ce8575151e1a3c12180132a41021e28c861a810b2da4635408393ca191a03ec68303c6161472240798b6608d42fa84c9063101d61e585b321ae14e442b8576805f352c04a9322803b00bc00e941c80e719ac0a4863329c501ae0d282948007368c001800080cf179c4ee81f880cb0c1419e406192122f4a02fc91923f1017665a8f6e80af08b4516405598f21d7a028d4450c66116a00dc659031615349e78f251a061b5400d860328a22a341c6895901f61afa027c18b0cc2096c41e82590806012e47b8356808f07b40ec838305be036a022c37d0d65010e2e0800d044a089c9ef8415007101062da8104807f092c2d0403d8cc24dba01ac235000100ce9088206806334bc0ae80b8804715344a840178cbe0b5c254401583a615d469482c90e81002e545836115490026377891a800713045668235193500060118f91001600547c3803d1e7a005c77280010012000c08b90050ed6346c94a8f8d01ca11242d690db1efd000e00580151f0e005c00080031f1600f479e80091f1e48c4251817d09d200c42128f27006610840a34033938a077c6b8888b0c0900c6005803d002a3cf47c38f8f0946005c0be815102aa000c7c580231f2210f41d58ee5007e0f3c3f487f30fce1dbc205823b0f4e14747a893f91e4d008e0058017000200f427384d702f9002e00b8001007a002402083f9006200d41de80431f1a008c7c881c30b523fac0198ca1001607bc7238dba8047010c7c6800100820fe401180171dca3a4c02287a71e4e24548ac404580063e2c21e8045000201041fc8035002a3e1c1d5803d1e7a005c772803f0eca1d9c3f387eb07a2102c11d85d10a3a3d4403f81bd0326077c39a404580863e34000804107f2008c00a8f8700063e2c0048e93084a017c793404380063e2c00a8f87075600f479e80171dca00fc0738d1b008e10849d787650ece165c2e887e7008a01fc4b588eb1f21010600a8f87002e3b9400080031f16112422a8f8d1f22346c02384b30eca156442e4015807a3cf400b8ee5007e00041d980150986504c1fc92231f1a036421884551f263e440208f8f0b3201446e786a10d46077417b8f7e808300041d9801509860fe4911805502d2000422a8f910986504c7c684311e9601040dc80171dca039c7c98065007a3cf47be82ed0ed24a52020c00108aa3e447a581b9002e3b940738f9300ca000c7c5808900821d943b491291c6a))) (q (ReplayFast.packedGroup 6 0x3902066c0cd022a25dc1b282730ba2045c1b089e720b6226442b824b01fb502407e4117822a09cc13780cc822b1684066c27306c22f8459785d528a9032e35282130b3502fe1398d9681670cfc059409185d2196435f88c50a51023e047809101960334a0c4033817e195401991a508c100ce05f8655234a142c3748709090e02fc19b8ffd0066152c7708c651c3500ce05f805b04d21954384866309a217341c7895915aa00cc44240bf822a02fc08a8509022d0466a8388ca822f005470c4115822a016c81f810b0025045681f94bd02171c24a9b837d0afe529c3ab81e70b0d040e72181d106a90396a5e803b188d000e1a380028177196417485de80b7016c081830501761e641fa8711090e1ba47fe92fd238a38c41bf40bba3d61e6422a86e927320fea02dc05b0a1640fc0ab83050e22121c3749231097204e439381cf13220394973813080b747ac3cc845502060c1424391531faa224c1d9889d00722ebc39380bb00b64fac4c5829e82070c144cb81570a16351201ec71d11321f2c1898bf717fa232ca83803c813302642bf951a8133026469f8613070a1a143bf85e702064e7423c855505e20562081cd3f1c8e02640c6877f03964e145f340998d0a184c0448305013103062e1836a81330e2c9f5408984924b8449e407b86b633ba038d0d91c9d01767cf943b053100561a2801480a73f244bc83fc80530a7c02986d2802b412497a8b0b0052005402e8071178d0176044805d0c32005401487210dae1b6c5858fed03d607745fb849f0aba0ba432c897300f62ff465180b080bb00548248bc11196022401487210db62c2c824805c811300547f68c0280e3022454c405d81be1b2401a83671f920d4200ac05d0c3202c439086190dae1b6c5858fed002a4cb403d836107d500563908029002a1b6c5858fed2092037c0388c8b046a0d8404c8b4e80e3086c989885f0fa653c40918c8e80bb232c02e8fed209201c42e880b680e31a8445e405da0922c2c08a80299616042c6c7904925ea3fb45858015020600a402e86191b4a1c8436b86db0db232242598071216e498c4578d6b0f9616dc594407186ce0d441d282b701f20bcc13b807080bb040c1b080df0216040c39086eb0dae1b6c5858fed25ea412402e8935196e33646698ccb1642157410d807b19aa4c4ca35885519ae3f4492c80ac80bb042c08180150e421b5c36d8b0b1fda046c10d94f10f9e216c989805d131a2e64702807b91fe07fc2e78bc3229647f202ec1030236086c00a94f10f9e216c98987d1104e070445780290e421b6c36c8b0b1fda0304936805d176238446ed8b89097a2dfc03d405d8206046c10d8015038222bca7887d1104e1f3c42d9313018249b4014810b16161c8485b87b306ce045c1158b710232017208bc10304364c4c00a81c111021c8458580ad074a0b2c08b8e0d116e36e208bc6db23f9030608581030e421b6c5858fed25ea37d45c08df311fe04a482080c10a9a045a094c36723f9046e08180290216005439086d916163fb497a8e011bde38242ae811b1f6e3fe45bf884f1ba9046ea8a8dd51712297a08ccb7f1ff100a6014810316163dd2014c1190052046c6a181dd10ed046e014811910e64bd482491271b7500a608c887320922c2c043810b1fda4bd42f38abd0052404c6dd40298236162c06080288237081440341199616042c00a8fed25ea046408d939c805300a47b782531de5046e2a584b70b1603047a1411990e62c2c30f92f520924ff47ea84b71b75042e0f28b0b1c05040e5858bfa802b040c5858bfb002a042c585810303ba4d0a085c103161604940ee8a24802b048400a810316163fb409087210db2175c92084bb0e4e12f408586d70232318c5fb8c3f181e317c9bf8bfd085a173c63e41198e421b6409084bb0e4e12f492085d70216040c36b8b0b1fda0d8c5358a59146a295c534937f14ce0d8421685cf1385045e1b18a4e8207040c5859049022b021c000823501bd040e08c811b2092077408b8103024a27ec97a89f1022a3fb405b807513d9040e0ee8103022e412472441158206045c5859049194e04940ee89f68207045c09087210db22c2c824810b136e1c8436c8121209249042eb84bd0216126c08b811b02321bac97a8103078e3fb40908d210252324c08a864d016d04a6332845f063e407208dd0491782048408d80158c321c8436c84bd1faa4bd4824801502ca36ea08dd04919024bd42598b0b1fda4124644812513d602dc63f81e50b6618dc64241199fda41245ea81dd09b5045e8248bc0822b15742ac8caf24823322018c03103d600c4089c1df1c31029e02f88ca806300c438a8d62806312cc27e8bf70062004c1b180a6822315841b088da821f123424581f900c500c627b810f0062077492089008063043c1bb810f067e49ec1828030821f17dc467410d8e163c941c58cdd2a36072426a873e820f30cc128825704aa3cda082c71f1289040e1ef89f28203170461b86ab0d3a251a07fc7271a81012e0c5804a81fb4c4c5fe40f59bf60062079c4810aca45eca4d88af10ae20dc29290d681174f5c04540ed81960b02075c451052d03a61258a0a80ef03ec03b40e78db20c82072c49109e1038e374842e81c3092c09740df952607841ad81dd1551037608480b0817f154c91791a50bc622e2022ca93017e) (q (ReplayFast.packedGroup 6 0x4f5c37385bf0e1e0c14371810f003a07a4a97405b86c2007201ecbf72a0e166a00ec05b007a00742a780630dce1794394403d81660074031870f002222844288bf7119e541c01e869729ae166a01ecbf72a0e233c00888a110a2166c2df801d00c608947a286a1119e2fdc059820d0e1e155ca6b930b0a9612240718d150a7e293425f82fb082a048401e8c028167004444f875d016650fc304865d11961a946fc801d0a9e001c9ce81e501c102ce02d870f01662fdc467811081674fcc373870f016602d40698af8816b1a8405a401d8c260072023c6870ca616fc182838b01ce1ee200ec8cb008e00745fb8aab0e1e044600888a110a2227c3ae838b2a0e032a023c01d17ee2aac00880471805016e30988ca808f228442894570965007600e804700b60a740f294f680b7011c031805b0dce1794528405b80be232c00888971fa2226441b814100b604440f2902c8283540c0f2835e808f004444c801d008e300c02f88cb112e3f4441b84b317ea016e2b29271125e235c7e240478a924e7200ec05f1196004444f875d00b60e2c883865d0d4e0b2ca8c855717fa001c3738899106e018c0a080b5003a011a05ac0070169050606981e5165e540c730945480b70b7c003870f00b63552059cd5505be001c02dc6870dce23d4255832d0fbd00460a087190de2004438e803100b61bbc618923f0165050602d871d002200c438c86f106c2050c91f835b0281050e1b0805b0e3a004401887190dde1bc43148b80828318a459840b38c5240b202dc71d20b6004459c801120b61c643788c3906c22e1c38e80310282075a008c14500224cdc02d905b207e0a72008c0b3028a016c82d80110292050c0a2414987b202ce0a4871d09ee02ca0a4c14500b60fc20a2c71d0292051457a414982960f0c0a4414b866605260a2905b2909051e1138062828b07ac38e84f720b61c540598af6802302c40088b54827b1b9c183413b8436037a095c05f23f204ac086405da86a0172016c2670a5a4a940f1837b0059003e61a800e820f145c00a4029a29e00a207cc2350e3e000207bc05f031902a65fa80a9038902d6009870b07260e2c1828f25270601947e780b5078102a65fa81dd124501864928fa71e663ed44a58faa80171c24005819280a71a840a2402f8dfe1f72005c707004200bc0ee88c100a6160c3a1802100161bfc01380070cba232c6af88891b25014e0298727005e00840ee8707294e01842ef81e703aa0dba030c2e105ce1a6406d85850e85002e00386ff001613dc6b1816f2481009e01780530042018401387070dae1b6c36c835323fa0d4446485350a5e09843a186990bba179c1e24061804204f2029c02f00421bfc3838930805f008401786db151a271a017c02f00a600c402980070e0e1b6c6be8d0306a2239c6484053804e08ac36786530e521b6c1a985350d1223d2017c6ff1a061f72010c6db06a61c2c37f800b03ce075438394a703c61d0c0b78179248207741d18175000e1b3c29791f9279e08ac05480271b4610ac029813b020e018411a826d1eba3c6401781ae8017529c36c83a501f2002c010814505ca03dc0a387430a8e1a0c4c440218e0e1c2c0438001074a03e437f802103ba0524056813c829302a411580271b4610ac11a89af1e39051e2c18e388043002c36d8a8d0e161bfc010870b028d002e0f5800a828f16844fa4021910e2f4a005c14700160e942ab8743057a03e4a5382f30d063942005c6ff028e008400587070e161bfc04380010042051c0a4814b046a1392010c7070e16051c0a48b330e0e1c2c04381470292052c0a68001046a00820a6c70b0e0e051c0a48b3317ee1c1c385814702922ccc557414b8dfe1c1c6d1814b17ee181c61f414b8e0e1bfc6d18d490c0e3d620a4c08702922e041b08c30829300040a48a7f06c22a620a4c23516320d845e34147815a051637f852a827b1bfca30413b94ba26bc79141398e7e01f43488622826f5004652862c805b529c01641358292218c433886b11664a12098c9131f5104be045823881eb017c07a802a820309a4080412d86560432095cf250a5e546a094c2690caa48a48fe853506ce4cac32541238a32005208dd301011d03f601d8219019a1ba42a983e500222d2400885a1019a234c2d085d101fa01fc5958b5506d24f4207ec557007625dc4be8b54819b03346b3958f043200442e89369169241340c28d8e819b03f42ea80fd023600442e885cb019a2d0205fc0bf15f503f66a9811b043200442e8807f209a2d0c07e81851ad5046e2d0811b19ca16842ea8ce28237168438a8a770d86193c6b34117804633f448e8fc702fe100c44241158baa2fda07ed369079618bc6b385a12a5a225c7e8821900760d6c5e2835b06d21b3459780231835033610c803b09fe411c4508851019a008c9218c94819b13fc82388971fa200ec10c83690d9a0d6c05fc02318110046008897706ca349406689770cf202fc1b088950e3102fe44f875d0f7e00444bb827306c2305c63688b705aa006401f8bec802302fc0088365007e416c44c885706c209cc2e880fc817f00442d0827304dd004605f80cd207e25dc066802504e60064008855306c2247c9e88367022a0d4c370813b026e556a08ac273019a0d845fb8977004a0064008817f205a2474a814011891212540c580110276) (ReplayFast.packedGroup 6 0x37ac10f8d0327de11f49f140278dfe1c1c6d185b300421c2c3848cad197214e464d40218e121bfc6b1401f83d6002e015800b0012007c383899a803f007c1be802702c1007e0ee810a801700ac00f800b003214f438a80f50c45002e015801f00160df439f94010dce009c38a849d201a52343c2853d0c45007e005837d009a5004a53802703ca15ec3ab81ed01b5002e01586db00c600841be900d00d206f400f800a804307940104069a19a23a2010c02b00d2194c02a870b0e121c5401040698056018c01386db11d21d248fb404da86e1d02015c4cf209a0df482c402787361c541be94a7004e1d042c281e70271008618486230e0e0c5a001c61900ee000c04c802b0c2650d40048347002601a2001c0770056179c2f08225044e184c02f865b0dce00840019179060a0fcc43c804d00fa0c9c7258351180e0a2488d88710d7d01f602f802b00ee008400183050bc245e411386e7044a0fcc026865b0c260dc400485e700fa383a026c0eb009a09fa03ecd7916d618ac2604003805601dc00486130bce08941b887390042089c32d888b011a000c1ca81cd04fe063a001c6190c26017c6bc816b0005008603e80c700be0cec03e82eb004101f6309802b0bce08941b8873900ee178411386190012017c373862b00fa032406b89630836000c1c48305070201941f98cbf03f101f61b8800900be07ba010c65b0d7e184c03b8b09004101de01580090212022c46c841d27be192433f862b018616aa016c0e3152100ae30c8077005a026401540778c3200241a3865b00be184c48880630c32184c034c0df0002368c11a8c8c805b181430c80092979008600483710c26017c06a81ee8013099c03b831d0012089c04085c500420dc402f802d2602196c373872900d202b40bc816f00f901a6034826900d200b401083710cb61b9c3948077063a00242f080810b8a184c30c805f26020d243e485550e2e1b8c38980fb22b602cc1bf400980ee0c74040845d00420dc430c861300be02ac016865b0dce1e0c12785e901e21b7436f8729035602942aa860512c6007c25e8da3032613dc100800906a60d9c3008cc715c604d46fe408180420dc42f391d50f0501f63be855480ef0084309865d0c32017c055802d260201dc259873500fa14b40ea8b3302f602f203ec0210c32184c03b871300d219741b8802d26021b9c03e834904ca02042f086e30e2e03a2040c4b300c602f203bc65b05d20084034861300ee0dc4016930100be1b9c03e87811612115c3948265015e03041bf855480fb09a40344077858628ec3a7406980420ba432d83710bbd019e05b8bc0805b081432d86e70e520084174802d263e14a407b861301162e6a016c2050cb6019c3098069005a1e0c36e86c50bd101a60339301044e08943d88613005b0084016834d0cb60ba40348547147619145db4069811601a2033c05f063a1864309802d0cb608146398021073e03ec03b8133069a0ddca0a85470e26146c36e8497010204f46dd402d840a017c05d802d05861f6c18e402d805a081405d80ad00420ba402f865b0c26019c35f807d01aa16040de8645282901f602f8205015a00b4033807d03ce024203ec65b05d2017c056802d00ce1afc0bc861300424c0403e808b161101f60b3859d01b5019e07d807722b60272016c0ad067e081405d80ad05d24c041a2852d005a07542e0875f04c6036a016c20501763e7c0568c7300420ba4980805f1ac6146c29680af02ce05d40b786130e2600b418e911b0266047c07086e700ce2532016c613040a02ec01082e905861a7c964808901d623242f0897e80434c0405a802d06fa1bf4010873f00fa1864296402d80be395c980861906fa00b207bc2e91a1e1e92074c05f0aaa47e205ac26701690266095805f0131016e6028bfd2612306a024c05b0b7e0c148bc86e704e601240a383f281cf004c08492c481c72f6c5df40898112038656d80de816b017c02a86e70032148c05a40038026000a05ac05501ed02ce245913280ab017c6fd80b300aa138c563405581662f9c1048dff0b822f9402a90cd167a105a059cdff0b8203845f2823f080202cc05a40e197ce082433d8de517ce08244b280b581c2017c6fd80b481c3186402f851a816b017c15c867b0c320d1c6ff86131f9200045f38f77016a368c6b18130816b186402f8d631bfe184c15c8fc917ce3ddc33d85c10c4e1c5432b86a10e560d1c7a080011f523ee42f782b30cde21d43b480b5188240aa05ac67b0b823e6c04087c31de102ce5f382090cf6379200ec01d06c20182035d05d18de1262030c6e70b7e1c3c18286e300d601848bc805b0e2d01ae0248061803a1c3c321833f01d10126309804880b7089412240498e1e16fc1829179028e196c02d86e70dc611ec00e85d10bd61c54031919b044a21e4030828d096601ac28d846f06b6012409b8f250152250c675404989661cd42c58fbf1f823cd402484cc80d701ac08940718aa23862035d4b90e52047415540618e1e16fc182917901661b9c0a38063044a21e433a919b0cb61b8c93d8357038e04747e782bf00c21ff4035829a80c3345c182835119ba49ec8bc870f22e616541c38611014201c4192833100c2130446587251ac102ce37380b480b70c142df86e70e1e00c402d80b311f602d613485cf001a46f43ef40b38062)))) (q (q (ReplayFast.packedGroup 6 0x2c4010875b000e36445fe835b06c633c4513801f001236ac4658d5d20b6117c44f88a10eba214435280130e5a166c28a87e4802724ac9e884b30aae156c4a98d84800f006c0038e19003e015c058801b00421d6c0038e190012232c82d889f0eba4cc40098363004d004e00488cb1442552450c4007803600843ad80b1000600b40098011113e1d74003802b0039001e1398006805b006c00f802b003a220c44d80112636019a00ec01b00421d6c0588003119636546b0845f00c6089c3528939005a12cc018801d0f82314c80c80a90aae241a016d03f15ee082a015c01b00421d6c05880031196018c1138225041a037c0ca86e720b62eec33085f11132227c16582d91fa62a243e5883710d61d7499283670aae4cc41b68907086e1cd481f8b37004e12bc4a78d591b1e36042418fdb2ab20bec5bd8312804f04645fb40218162008413d945880431b9c32d892d1215001e003803300c2188a00dcc0127020d8c0ee8a2a8033086c022400b816203f4496803a800f006401380070ba200ac008889910d6007c01740078042001c00f8027031a002c013802d0056006c1c58305024e1b42016c0990055008600c8020804f006400f8715005a1c5401386230037006400f801b006a1a1c46c8d96806b006c003801f005601240c6402d805a039200dc019003e006c0158011113221ac017c8c30082311a00dc019003e006c016c6291b2d006e38a801f01ca006600c802b003600b438a862527ae018c82e8c6f005e15340c59011035a00e2017c01f0032006c01687150c4a0d1c0158309000212ac4698a61046a29ba016c02b0e2a042469b861c80370064015801b003e001c066802b004e295200dc0230c91006600d82b90031006e38a8625003233740038dc51c3e18a479283050716002c37385c12676018c02392e127d601aa00cc01b005a006402483c0805b00444508851113e1d7444c8837000e007c005801b19ba0e2c7928e1f04b205fc016895f1966344427f80cb08be34041ad8c0c805b004444c886b000e007c0168ce506b62ff42da805a805b00b4008889910d620dc5fb8bfd022a3024abf92c10cba155c8ef94c0805b004444c8821003e0d6c1628cff0152341427f90370622249a00dc019003e001c00d838b021a41642fc4019803e0634003c1df003e365c00c8629005a0064003800b07161d5c39f911d0bfe0192016c05f12e6196400c8685001615cc1c980071c5e036c23686810c0a4b841c580648033006401d8021803e311a00cc01f005634dc1848019003e00ac69b83090e2a0d1c000809f005900661ad8715068e51b41b18e65006a267a005c021009a00bc00f800b00421b3c00c8653125a365a00cc02f003e014c00c870914aa5154181902c80a700bc00c870900a613ec259405380420134029802f003e006438587070e121bac02a801f14aa08746f8864f16b22c542e988b480ab2b4c52a935514c1014e010800b0d9e194c496802f003e008436d812f1b2d00be005802100fe194c36786db125a04bc01740218e1600ac01087070dfe1882015c01f0025008601080a700150086010800b0dfe00ac5fe8bb501a652da015c6ff0016001c0108709043e1c1c6d1870b0dd600ac5e98c45182a33cc552402b8b76001c0158b2701a6221a010c00b000e1bfc384821f0e0e368c02f86db04e60d84622808517fa16ec60a80d102fe4034a9040198dfe00643b08019003e2cba00cc0190e16008400f80e68043002c00c80d30dfe504200cc00b000e1bfc38587070e1200646d1821f184e32b46ec8deb15b1006600c800b0e16007c009803b0aa21b3c1f28b2e8033007c688400b8032002c0298ce506b6008400c800b00a61bac38d870b19ca359c0668013183e009c4658c05113e1d744c18a9680a71c2c00c80cd00421bac029871b1142214402a806917ee511c60640698032002c38580cd00aa32cc00c870b019a015402986eb00421c6c0a9800b06b6340202ac6eb0042006400580530e361c2c38486db00aa01dc034801306c20d6c303807c80ef1bac005871b17ee054c04040558dd6008400c800b00a61c6c385805500ee2fda040c70b00262f641ae804d15f501de009815317b21f841ae80be80ab006437580210016014c38d8899106e208438580130e121b6c02a84a7024a01a41ad836100ee054c03ec12f166901de67f8a03022e2cb2034d2e506b6054c67d405580c6083423e8ad309424b941ad824119f5014e3858019019a002c00980210e12014c034805508fa01dc0138bcc80ef002c384847d1cd101a6385800b0026232c0138c3d17c6340c96940558042006438580cd00a60d6c385800b0e1210240058821094e049402a8d271a06283202ac70b0016004c0138d2d1a06284a029c70b0016004c02980271195014e23f870b0016004c38486eb0e3622644108837094a014c02a80690ca2232a034c7090dae0d6c4658c2f0cf6020a02acd011a3e15644728fc680a7002c659404d8dae1b6c026401980321bfc600404da3fa1cdc5e1402b85fa21bc446886d10c64d34ab789488033014c00c88ca804f000c02a4019804e000c02a80190dfe2032013c6ff004e1c2431a86ff00560d8c5318e5729e500ae37f9584804f009c01586ff15b21c2456e82fd00422b3437f87071b4616cc37582da80571bfc3838da30e12) (q (ReplayFast.packedGroup 6 0x1864058800f004a17ac00586e50052524c70c885522a23ec49d082691fa233ac67480ff1bc61cca014c0030c32002c00a915105d21e9401492ed0209003e1ad80030c3202c4012800b0dca00bc5fb8bef1c2a46949d08bf117ea0f242ad88551fa2003c4ae8bc0805f000c01286e5127e3852007c91703e6007c709400181be000c30c80b1004a005c2f5802f062a08d4a1a800106b600c425980330e3e003a019c0030dca15742b28bf717d62fd2007c369046a0c541cb86f512ba0c6c45882fb0fae21948fe80d900f2003c7ca403181be000c30c8037005e0e5c18a85eb046a0d6c1b48025002e002c28880310066257418d88b105f61f5c18c91fd0a1e04fc476884701d900ce0018703062a009400b855709d61b842478bf50ab603645fb4031a332503c1fd8d0915621afa017c20d000618640588397004a002c5a9835b1c3249bc7d88de718aa21545fb8bf506ce0bd2016c47f1bd900ae001870506560d0c4e2858b0e6a3dba012c0df005a02c4012945900562fc457c8003002a13dc00586e5042e0d944e893a117ea0a1c5f7402d804a2be400b8c030006002c37286191196199406f900f093e21fc9d0892d1fa22fd44f08bf68057000c0839458804b51640018107004a0d845a180030c32232c00b8b550cca005446a8519096621ec5a440258006005427b80b10b660d845a188d5096614e45a04017800601fc00b8619004217ac0499458802f0084a2c8021000601fc30c88cb01be009410280a902122d7400b8ce319e633c200bc00300fe186446580170f69009670c802184e2000a00dcbd70cca3da416b836718aa0c145d68bfc80230da436480de8017004400d88cb00162f5c32c8b5e80371a84008800b00062f5c00d802528b2195432d8bfd01621984010886d10d62164440839926ba4cc42ab82a508ba19cc013402180360094008800b28b219545fe86610cb60084058402580221c9c0018c03105218f49ce880e8037002c008801b17fa1954a2c401b80161c9c012801b016100960088bc100162f5c2e888290cc22e74457886b004320f470c804f09e90076671845f19d5004639380110162002c00dd39d28b1004600594590ba2002c009865500163de4001872727fa232c33080110016037c10d886128462ab412c8e19080610140258ce88023002c67180030e4e4ff446586551aba19840088881208a037a008c857292a037a005c003002a1464001872700224ff4465865b0162002c32a800701be2ff410d8d5d08de364422f8345002a3dac14888ad1f3205dc77740118022037a004c003002a14342898009096500460058011003602c432988348037174411580110436002c001801500362d3c5a08651003a11bc5a48b4d24a5007628c800280370d84008c00b000600545fe8af90ca2194c10b88cb016208ac414836505a62744008836700360f6c152871f1ecd006e001801509ee144c284863f17ee37e49ee893a802302c4001810707b60a947b085bd1ee5002e001800b1196185c001800b1196186439393fd000e08ac06f8015068a021c35c8dae8017000c005801104e21c9c9ce86388023002c03f882906c60774516400b801602c4393939d002100661e684b28023189c00180150a321d6a005c661000e037c0058bc1043621845568259080631fc20283631906012c4f5400b81be16d433086f900160d9c39892b1085222bc10d885710d62fbc318935c8017037c001801509ee002c36582fb05fa2fbc1a8953504b22fc42c4851317ed002e37c87270006002c5f780190022155c486842104bd00662da8661002a49246e582a50a2637e2008cbef080610145fa853f044611ec15287bc80171be42da86610d421c9c10d94950b1a2ab4a35885506c6100c2ab875908f6147c29f8a1f05fe07946c040098006005427b8bef0a722fc2003c6690007006c00380030ca2194c8264003803600740058011112e3f4444c8857003200243958003000e009413481090162002c62a801f06ce07cc1ac93468017000c003801902120024395801b209a0314005401f8142028c62a8305070e48a42e781891a8d007600c8003000e0374003803f0035006600d80090dda000c0039459007e02c407a84ad119600641b08b49003a2d1c2ad801f2032117c5a0401f8006001ca2c801b007e02c42568b4909fa2d9481f84b2803b000c0039459003600fc4e080b08033000ca2c8007003600fc05886e7274200240019459000e006c01f80b101ea12b40679047114221445fb88cb17ea156c01e40098006001c004945902122872009c35b0be5002600180070036007c6018361007e03745aa400380363864001801f00ad000e004801b0dda001c70c849f122e1954134803f0162000c46c88231196051c32e80431fa6238c1b382cb0206030c72a400980361bb4395800706c6386424f88c70caa09a401f80b10006236441188cb0cba010c54488e31f4a0b2c0f68e54800f004c0048b230036004c004849f000e086470c927b04b2004444c886b04b6099c46540138036001c10c80111132215c2e8807f105236ac00c93128013007400d80070432004444c886b0012215c9ae86ed113e1d745f782a517d2004a00ec007003600242da86ed22420112009c6791195002600d8007043200445fe835b19e24e3c1828d8500de0e7425940078036) (ReplayFast.packedGroup 5 0x241ad832919e1005e001800b1bce2ff45fa80030c3202c400586e5125a28245f782a51b7d004600785eb002e009400080090006232c34a893901be00441a0801b06b6003c00185eb0002002400b86951272232c00883410016495c37293a1005d0046001800b24ae232c2378fb5004e0d6c334801c801f000c00592570032000400788cb001200a4008802f234a00c46ae8d571ab22fbc6a985bb0ab611fc633949a8063000c00a84f7002e00042f58939119600240188d851b22156c6d386928063232c2dd80311b020dd406f40318b764dfc04d8bf71ace21b423f8928805f33c46748ceb26fe338a008c011001100a60058de700050066000800f1196002400580030dca322c63f9257190a4dfc9d08c82801f002400580031bce0064641800f0ab6077c642400f8006002c6f3801919060024007866b0c3202c42d986f526ae101463f40198012003c3358003004a037c30c80b10016379c11a8aeb00e601441748ce924ae156c675400f8006009400080df0c3202c40058de7191636143078d6d08fe37ac5fe4009802e52140048017000236ac2dd800b00061b949d08c03015219a48d29257191e35cc6b08d950df60bf423f8405232e23544754009802e015a000c0170002300c00080172776000400b8c030006005427b8009016216cc00586e5001e28b49d091a5015235cc209847f2186207c334954d191d003e00080170459002601280170bd6002c0018619000b04240804001804a0014001800b22a200042f5800906ce09a446081a306a9002600280011196503445788570cca009400b85eb0016003c0808008801f04240c38cc10161001600088cb0cca0094002940d115e386442b8109001302c493787d90cf9001600780090002232c3328025002e17ac1b385970016023c0018269000a47f45e489b106aa0af436f830d061649344b4817f1e2a06446e4805906b630b47218ce90ea60062007c0df0002232c01285eb0051002600088cb004a17ac004800f01be00a600d83b0801f002401280030dca0d6c675893f1c31002601280090162003c5fb810911e5003e0008003004a02c400b800b0bd62c7c080400980060054012800b22a2000446586e50b66003c83e893f0a1a152400484b30bb203cc03a8d64801f000c00586e517ee35640078d81274223ca007c8cb000603cc05c4001804a005c00580030c3200048a8811b03fd0006001800b0dca009439486190162037c0078001041a1bd493788551fa200a462a830500e20d9c0948ceb0e6633a2014c8490faa000c30c80b1004a31c42b78bd70cba164c819400f81be003c01285eb005e00a45eb402f8006))) (q (ReplayFast.packedGroup 4 0x1d12007c00f032a386400ac0070019003e00580030dca003c9d089d0801f0034003835b00522802006c00b00061b94008800d002a13dc08386170c2a232c00b8363001e4e8451083db143215142378d6e801f005c0018011001a0d1430a80b1001e037c083836306c2086c46a87010dca1cd42c58f6f25fa471401b880b093201b41178ef300b2224479840178006004400686150162185c083801509ee0f6c152846f004e1642006c0171c2e005c0068ce50aa6002c8a88002801b005c5eb8c7119d6003c67b8011003a02c4a9782fd0df200343e68020801b003441c886d005233a400c935125f20d9c201817f06aa26c412c8cf12612338a010c6f92a5e003442c89290276176ca78400d8b6216d467880231a260034674865d0806537a00ec0110037185400140198ab600b200bc017001e2c6a00bc0df06b62d4c37c8369072e0044005800328b2386400b80b10032185c465401986b6025c459875d0d16025482240178006186408488cb004e2ff416b85788023004400081dd1c0500460009326801f000c03f861500022fec010807a8013000c3348c848003037c0008009000619a42988025002a17ac005805d01f1002670c8001801200042f581dd001e19ac3da826a801f000400880170006004430c80b1001e037c10d800103ba) (q (ReplayFast.packedGroup 3 0x1600680030cd2001400588cb002e003c1ad802e8017004430b8002800b00440018617001a000c00286691c3100162ad80050022182c0089171001a232c005826918aa007c00d829a802f0014008800f001a000c48b8bf50ab6005c70a80190c2e171c5e18269003e315489788cb0cba006e1b3832280330044001861717fa003c5b18bf4802f0034001866917ad0016000800f001a02c403f822b03b600aa000c00100362fec7ba8003001a0d0c007801b0c32002c00b80190cd2001407788a30e890066001812d0019005e001800d001e04b41128003001a0d0c00d8017060a2f7a00bc01b00061864007800b000a) (ReplayFast.packedGroup 1 0x10006048c0898001801a0c540008bf706b600246754001800201fc0028c03002a004a002c00f001a005c00280070389)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38576 : (runProg 6 (evenMask 217) (s38576,get4 s38576 0) p38576).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h76 h80 h84 h90 h93 h100 h102 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s38576 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),(R (R Z4979 u36 36) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,(R (R (R Z5361 u36 36) u90 90) u100 100),Z1817,Z1817⟩,⟨(R u116 Z2647 116),Z5838,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3827,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u30 Z1087 30),(R Z5065 u84 84),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u57 Z2095 57),(R (R Z5444 u36 36) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2856,(R Z6362 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u1 Z389 1),Z4231,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1251 57),(R Z5200 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5602 u102 102),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u121 Z3046 121),(R Z6891 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z620 u29 29),Z4619,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1586,Z5280,Z1586,Z1586⟩,⟨Z2440,(R (R Z5680 u36 36) u100 100),Z2440,Z2440⟩,⟨Z3386,Z7582,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,(R (R Z4995 u36 36) u100 100),Z884,Z884⟩,⟨Z1925,(R Z5377 u90 90),Z1925,Z1925⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z5962,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨Z287,Z3863,Z287,Z287⟩,⟨Z1129,(R (R Z5084 u84 84) u90 90),Z1129,Z1129⟩,⟨Z2145,Z5465,Z2145,Z2145⟩,⟨Z2878,Z6446,Z2878,Z2878⟩⟩,⟨⟨Z440,(R Z4278 u90 90),Z440,Z440⟩,⟨(R Z1366 u28 28),Z5217,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2310,Z5622,Z2310,Z2310⟩,⟨(R Z3120 u128 128),Z6953,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u80 Z680 80),(R (R (R Z4909 u36 36) u84 84) u100 100),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u80 Z1640 80),Z5297,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z5699 u36 36) u100 100),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3445,(R Z7742 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3752,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z954,Z5014,Z954,Z954⟩,⟨(R u7 Z1995 7),(R Z5393 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2757,Z6070,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z319 71),Z4063,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5136 u36 36) u84 84) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2188,Z5483,Z2188,Z2188⟩,⟨(R u57 Z2939 57),Z6606,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z509,Z4439,Z509,Z509⟩,⟨Z1427,(R (R (R Z5247 u36 36) u100 100) u102 102),Z1427,Z1427⟩,⟨(R Z2344 u125 125),Z5641,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7133 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4931,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1703 65),(R (R (R Z5315 u36 36) u90 90) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2538 121),Z5753,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3545,Z7843,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3784,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1051 93),Z5043,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2050,(R Z5410 u90 90),Z2050,Z2050⟩,⟨Z2827,Z6150,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z337 7),(R Z4154 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1210,(R Z5169 u84 84),Z1210,Z1210⟩,⟨Z2226,Z5508,Z2226,Z2226⟩,⟨(R u121 Z2963 121),(R Z6796 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4503 u36 36) u100 100),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5264 u102 102),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2409,(R (R (R Z5662 u36 36) u100 100) u102 102),Z2409,Z2409⟩,⟨Z3339,Z7514,Z3339,Z3339⟩⟩,⟨⟨(R u80 Z798 80),(R Z4948 u90 90),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1762 u100 100),(R Z5345 u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2590 116),Z5791,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3671,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),Z4983,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1888,(R (R Z5365 u90 90) u102 102),Z1888,Z1888⟩,⟨Z2655,Z5856,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3831,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R Z5070 u84 84),Z1103,Z1103⟩,⟨(R u121 Z2115 121),(R (R Z5449 u36 36) u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2863,Z6378,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z402 1),Z4246,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1277 121),(R Z5204 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2271,(R Z5607 u102 102),Z2271,Z2271⟩,⟨(R u121 Z3056 121),Z6895,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u93 Z631 93),Z4643,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1591 93),Z5285,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2446,(R (R Z5685 u36 36) u100 100),Z2446,Z2446⟩,⟨Z3413,(R Z7590 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4999 u36 36) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5381 u90 90),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2731,Z6002,Z2731,Z2731⟩⟩,⟨⟨(R Z297 u102 102),Z3875,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1139 7),(R (R (R Z5115 u36 36) u84 84) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2160 u58 58),Z5469,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6490,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4286 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1375,Z5221,Z1375,Z1375⟩,⟨(R (R Z2319 u46 46) u61 61),Z5627,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z6993 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u80 Z693 80),(R Z4914 u84 84),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u1 Z1663 1),Z5302,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u80 Z2489 80),(R (R Z5703 u36 36) u100 100),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3495,(R Z7750 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3757,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),Z5020,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2010 71),(R Z5397 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2767 u125 125),Z6086,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4079 u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R (R Z5144 u84 84) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2198,Z5487,Z2198,Z2198⟩,⟨(R u57 Z2946 57),Z6634,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4448,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u93 Z1484 93),(R (R Z5251 u36 36) u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 Z2377 126),Z5648,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3318,(R Z7178 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z746 71),Z4935,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1720,(R Z5319 u90 90),Z1720,Z1720⟩,⟨(R u121 Z2547 121),Z5761,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3560⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3801,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u93 Z1058 93),Z5048,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2055 u36 36),(R Z5414 u90 90),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2833,(R Z6194 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u7 Z344 7),(R Z4172 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1223,(R Z5175 u84 84),Z1223,Z1223⟩,⟨Z2235,(R (R Z5590 u36 36) u100 100),Z2235,Z2235⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6814,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4531 u102 102),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1560,Z5268,Z1560,Z1560⟩,⟨Z2420,(R (R Z5666 u36 36) u100 100),Z2420,Z2420⟩,⟨Z3353,(R Z7525 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z4953,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R Z1787 u36 36),(R Z5349 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2611,Z5797,Z2611,Z2611⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3677,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z868,Z4987,Z868,Z868⟩,⟨Z1908,(R (R Z5369 u90 90) u102 102),Z1908,Z1908⟩,⟨Z2665,Z5865,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3840,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1115,(R (R Z5075 u84 84) u90 90),Z1115,Z1115⟩,⟨(R u121 Z2123 121),(R Z5454 u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2868,Z6398,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z421 65),(R Z4262 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u30 Z1305 30),Z5209,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u76 Z2278 76),Z5611,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u121 Z3060 121),Z6900,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u93 Z644 93),Z4668,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1597,Z5289,Z1597,Z1597⟩,⟨Z2451,(R (R Z5689 u36 36) u100 100),Z2451,Z2451⟩,⟨Z3422,(R Z7594 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z915 u90 90),(R Z5003 u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1977,(R Z5385 u90 90),Z1977,Z1977⟩,⟨(R (R Z2740 u54 54) u61 61),Z6026,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),Z3883,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),(R Z5126 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,Z5473,Z2171,Z2171⟩,⟨(R u116 Z2910 116),(R Z6542 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4325 u102 102),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1384,Z5238,Z1384,Z1384⟩,⟨Z2326,Z5631,Z2326,Z2326⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6998 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4921 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1675 1),Z5306,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2507,(R (R Z5707 u36 36) u100 100),Z2507,Z2507⟩,⟨Z3503,(R Z7758 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z971,Z5025,Z971,Z971⟩,⟨(R u71 Z2018 71),(R Z5401 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2800 126),Z6106,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4111,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1193,(R Z5149 u84 84),Z1193,Z1193⟩,⟨Z2213,Z5493,Z2213,Z2213⟩,⟨(R u121 Z2951 121),Z6670,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4487 u36 36) u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5255 u36 36) u100 100),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u126 Z2390 126),Z5652,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3323,(R Z7322 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u80 Z787 80),(R (R (R Z4940 u36 36) u90 90) u100 100),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R Z1735 u36 36),(R Z5324 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2560,Z5770,Z2560,Z2560⟩,Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3808,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1072,Z5053,Z1072,Z1072⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5431 u36 36) u100 100),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2848,Z6218,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z364 71),Z4203,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1230 u84 84),(R Z5189 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2239,(R (R Z5594 u36 36) u100 100),Z2239,Z2239⟩,⟨(R u57 Z3021 57),(R Z6844 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4563,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R Z1574 u29 29),Z5272,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2428,(R (R Z5670 u36 36) u100 100),Z2428,Z2428⟩,⟨Z3372,(R Z7530 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z811,Z4957,Z811,Z811⟩,⟨Z1791,(R (R (R Z5353 u36 36) u90 90) u100 100),Z1791,Z1791⟩,⟨(R Z2634 u52 52),Z5805,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3692,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z877,(R (R (R Z4991 u36 36) u100 100) u102 102),Z877,Z877⟩,⟨(R Z1920 u102 102),(R Z5373 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u116 Z2703 116),Z5871,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z269,Z3859,Z269,Z269⟩,⟨(R Z1124 u94 94),(R (R Z5079 u84 84) u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2131,(R Z5461 u102 102),Z2131,Z2131⟩,⟨Z2874,Z6426,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4269 u90 90) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1362 u28 28),Z5213,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u76 Z2287 76),Z5616,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6946,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u30 Z658 30),Z4711,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u30 Z1608 30),Z5293,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2459,(R (R Z5694 u36 36) u100 100),Z2459,Z2459⟩,⟨Z3428,(R Z7692 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z938,(R Z5009 u102 102),Z938,Z938⟩,⟨(R u7 Z1987 7),(R Z5389 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2745 u61 61),Z6046,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4050 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5131 u36 36) u84 84) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2183,Z5479,Z2183,Z2183⟩,⟨(R u116 Z2917 116),(R Z6558 u28 28),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4423 u36 36) u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1391,Z5242,Z1391,Z1391⟩,⟨Z2334,Z5636,Z2334,Z2334⟩,⟨Z3256,Z7084,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z723 7),(R Z4926 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),Z5310,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2516 57),(R Z5743 u102 102),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3519,(R Z7765 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3778,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,Z5037,Z1023,Z1023⟩,⟨(R u71 Z2023 71),(R Z5406 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2813 126),(R Z6130 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4131 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1201,(R Z5155 u84 84),Z1201,Z1201⟩,⟨Z2221,Z5502,Z2221,Z2221⟩,⟨(R u121 Z2956 121),Z6713,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z535,(R (R Z4495 u36 36) u100 100),Z535,Z535⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5259 u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2402,(R (R (R Z5656 u36 36) u100 100) u102 102),Z2402,Z2402⟩,⟨Z3327,Z7493,Z3327,Z3327⟩⟩,⟨⟨(R u80 Z794 80),(R Z4944 u90 90),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1758,(R (R Z5341 u90 90) u102 102),Z1758,Z1758⟩,⟨(R (R Z2584 u52 52) u58 58),Z5777,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3577⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3823,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1079,(R (R (R Z5061 u36 36) u84 84) u100 100),Z1079,Z1079⟩,⟨(R (R Z2082 u100 100) u102 102),Z5439,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2852,Z6274,Z2852,Z2852⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4215,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1234 u84 84),(R (R (R Z5196 u36 36) u90 90) u100 100),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2243,(R Z5598 u102 102),Z2243,Z2243⟩,⟨(R u57 Z3031 57),Z6887,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z4595,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u93 Z1581 93),Z5276,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,(R (R Z5674 u36 36) u100 100),Z2435,Z2435⟩,⟨Z3380,Z7545,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z840 65),Z4962,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1813 u100 100),(R (R (R Z5357 u36 36) u90 90) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2643 116),Z5825,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3663,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R Z4980 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R (R (R Z5362 u36 36) u90 90) u100 100),Z1871,Z1871⟩,⟨(R u116 Z2648 116),Z5841,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3828,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R Z5066 u84 84),Z1088,Z1088⟩,⟨(R u57 Z2100 57),(R (R Z5446 u36 36) u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2859,Z6366,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z392 1),Z4237,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1256 u29 29),(R Z5201 u90 90),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5603 u102 102),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u121 Z3047 121),Z6892,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z621,Z4623,Z621,Z621⟩,⟨Z1588,Z5281,Z1588,Z1588⟩,⟨Z2441,(R (R Z5681 u36 36) u100 100),Z2441,Z2441⟩,⟨Z3388,Z7584,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z887,(R (R Z4996 u36 36) u100 100),Z887,Z887⟩,⟨Z1928,(R Z5378 u90 90),Z1928,Z1928⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z5966,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩⟩,⟨⟨Z290,Z3864,Z290,Z290⟩,⟨(R u7 Z1132 7),(R (R Z5085 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,Z5466,Z2151,Z2151⟩,⟨Z2888,(R Z6454 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z450,(R Z4281 u90 90),Z450,Z450⟩,⟨Z1369,Z5218,Z1369,Z1369⟩,⟨Z2313,Z5623,Z2313,Z2313⟩,⟨(R u126 Z3204 126),Z6955,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4910 u84 84) u102 102),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u80 Z1649 80),Z5298,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2482,(R (R Z5700 u36 36) u100 100),Z2482,Z2482⟩,⟨Z3446,(R Z7743 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3753,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z956,Z5016,Z956,Z956⟩,⟨(R u7 Z1996 7),(R Z5394 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2758,Z6074,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z320 71),Z4070,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5137 u36 36) u84 84) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2189,Z5484,Z2189,Z2189⟩,⟨(R u57 Z2940 57),Z6610,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4443,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u76 Z1430 76),(R (R Z5248 u36 36) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2345 u125 125),Z5642,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7134 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4932,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1704 65),(R (R Z5316 u90 90) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),Z5754,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3546⟩⟩,⟨⟨⟨Z87,Z3786,Z87,Z87⟩,⟨Z1053,Z5045,Z1053,Z1053⟩,⟨(R Z2052 u36 36),(R Z5411 u90 90),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2829,Z6154,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z338 7),(R Z4159 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1212,(R Z5170 u84 84),Z1212,Z1212⟩,⟨Z2228,(R (R (R Z5587 u36 36) u100 100) u102 102),Z2228,Z2228⟩,⟨(R (R u121 Z2964 121) u125 125),Z6802,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4506 u36 36) u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5265 u102 102),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2411,(R (R Z5663 u36 36) u100 100),Z2411,Z2411⟩,⟨Z3341,Z7518,Z3341,Z3341⟩⟩,⟨⟨(R u80 Z799 80),(R Z4949 u90 90),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1763 u102 102),(R Z5346 u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 Z2598 116),Z5794,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3672,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z859,Z4984,Z859,Z859⟩,⟨Z1893,(R (R Z5366 u90 90) u102 102),Z1893,Z1893⟩,⟨Z2657,Z5857,Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3833,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R Z5071 u84 84),Z1105,Z1105⟩,⟨(R u121 Z2117 121),(R (R Z5450 u36 36) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2864,Z6382,Z2864,Z2864⟩⟩,⟨⟨(R u1 Z404 1),Z4247,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5205 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u76 Z2272 76),Z5608,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u121 Z3057 121),Z6896,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u93 Z635 93),Z4651,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1592 93),Z5286,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2448,(R (R Z5686 u36 36) u100 100),Z2448,Z2448⟩,⟨Z3415,(R Z7591 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5000 u36 36) u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5382 u90 90),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2732,Z6010,Z2732,Z2732⟩⟩,⟨⟨(R Z298 u102 102),Z3880,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1141 7),(R Z5117 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5470,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6494 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4305 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1376,(R (R Z5235 u36 36) u100 100),Z1376,Z1376⟩,⟨(R (R Z2320 u46 46) u61 61),Z5628,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3211,(R Z6995 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z696,(R Z4915 u84 84),Z696,Z696⟩,⟨(R u1 Z1666 1),Z5303,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u80 Z2495 80),(R (R Z5704 u36 36) u100 100),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3498,(R Z7753 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z967 u84 84),Z5021,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2012 71),(R Z5398 u90 90),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2769 u125 125),Z6090,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4086,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,(R (R Z5145 u84 84) u102 102),Z1182,Z1182⟩,⟨Z2207,Z5489,Z2207,Z2207⟩,⟨(R u57 Z2947 57),Z6650,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z519,Z4467,Z519,Z519⟩,⟨(R u93 Z1485 93),(R (R Z5252 u36 36) u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 Z2380 126),Z5649,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3319,(R Z7217 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z748 71),Z4936,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,(R Z5320 u90 90),Z1729,Z1729⟩,⟨(R u121 Z2548 121),Z5766,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3803,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u93 Z1060 93),Z5050,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2064,(R Z5415 u90 90),Z2064,Z2064⟩,⟨Z2836,Z6202,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z361 71),(R Z4176 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1224,(R Z5176 u84 84),Z1224,Z1224⟩,⟨Z2236,(R (R Z5591 u36 36) u100 100),Z2236,Z2236⟩,⟨Z3018,(R Z6829 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z582 76),(R Z4539 u102 102),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1562,Z5269,Z1562,Z1562⟩,⟨Z2422,(R (R Z5667 u36 36) u100 100),Z2422,Z2422⟩,⟨Z3355,(R Z7526 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R Z4954 u36 36) u100 100),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R Z1788 u36 36),(R Z5350 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2613,Z5798,Z2613,Z2613⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z871,Z4988,Z871,Z871⟩,⟨Z1911,(R (R Z5370 u90 90) u102 102),Z1911,Z1911⟩,⟨(R u116 Z2693 116),Z5866,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z247,Z3841,Z247,Z247⟩,⟨Z1118,(R (R (R (R Z5076 u36 36) u84 84) u90 90) u100 100),Z1118,Z1118⟩,⟨(R u121 Z2125 121),(R Z5455 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2869,(R Z6410 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4266 u36 36) u90 90) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5210 u36 36) u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2280,Z5612,Z2280,Z2280⟩,⟨Z3069,Z6919,Z3069,Z3069⟩⟩,⟨⟨Z647,Z4671,Z647,Z647⟩,⟨Z1598,Z5290,Z1598,Z1598⟩,⟨Z2452,(R (R Z5691 u36 36) u100 100),Z2452,Z2452⟩,⟨Z3424,(R Z7596 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3732,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5005 u102 102),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R Z5386 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6030,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z309 7),Z3884,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5127 u36 36) u84 84) u100 100) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2173,Z5474,Z2173,Z2173⟩,⟨(R u116 Z2911 116),(R Z6546 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z473,Z4337,Z473,Z473⟩,⟨Z1388,Z5239,Z1388,Z1388⟩,⟨Z2328,Z5632,Z2328,Z2328⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7000 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4922,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),Z5307,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),(R Z5715 u102 102),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,(R Z7759 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z973,Z5027,Z973,Z973⟩,⟨(R u71 Z2019 71),(R Z5402 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2803 126),Z6114,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4115,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1195,(R Z5150 u84 84),Z1195,Z1195⟩,⟨Z2217,Z5494,Z2217,Z2217⟩,⟨(R u121 Z2952 121),Z6674,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4491 u36 36) u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5256 u36 36) u100 100),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u126 Z2393 126),(R (R (R Z5653 u36 36) u100 100) u102 102),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3324,(R Z7358 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z4941 u90 90) u102 102),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R Z1736 u36 36),(R Z5325 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2570,Z5771,Z2570,Z2570⟩,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3818,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,(R (R Z5057 u84 84) u90 90),Z1076,Z1076⟩,⟨(R (R Z2079 u100 100) u102 102),Z5433,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2849,Z6230,Z2849,Z2849⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4207 u36 36) u100 100),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1231 u84 84),(R Z5191 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2240,(R (R Z5595 u36 36) u100 100),Z2240,Z2240⟩,⟨(R u57 Z3022 57),(R Z6845 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z587 76),Z4564,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1577 u29 29),Z5273,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2429,(R (R Z5671 u36 36) u100 100),Z2429,Z2429⟩,⟨Z3373,Z7531,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z814 1),Z4959,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1802,(R (R (R Z5354 u36 36) u90 90) u100 100),Z1802,Z1802⟩,⟨(R Z2635 u52 52),Z5807,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3694,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z879,(R (R Z4992 u36 36) u100 100),Z879,Z879⟩,⟨(R Z1921 u102 102),(R Z5374 u90 90),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z5872,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨Z270,Z3860,Z270,Z270⟩,⟨(R Z1126 u94 94),(R (R Z5080 u84 84) u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2136,(R Z5462 u102 102),Z2136,Z2136⟩,⟨Z2875,Z6430,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4272 u90 90) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1363 u28 28),Z5214,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2289 u100 100),Z5617,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6947,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u30 Z660 30),(R Z4904 u84 84),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5294,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z5696 u36 36) u100 100),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3430,(R Z7693 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z35,Z3738,Z35,Z35⟩,⟨Z940,(R Z5010 u102 102),Z940,Z940⟩,⟨(R u7 Z1990 7),(R Z5390 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2748,Z6050,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z316 7),Z4055,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5132 u36 36) u84 84) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2185,Z5480,Z2185,Z2185⟩,⟨Z2920,(R Z6566 u28 28),Z2920,Z2920⟩⟩,⟨⟨Z484,(R (R Z4424 u36 36) u100 100),Z484,Z484⟩,⟨Z1392,Z5243,Z1392,Z1392⟩,⟨Z2336,Z5637,Z2336,Z2336⟩,⟨Z3257,Z7096,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z725 7),Z4927,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),Z5311,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),(R Z5748 u102 102),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3521,(R Z7767 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3780,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1044 u29 29),Z5038,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2024,(R Z5407 u90 90),Z2024,Z2024⟩,⟨(R u126 Z2816 126),Z6134,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4144 u36 36) u84 84) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1203,(R Z5158 u84 84),Z1203,Z1203⟩,⟨Z2222,Z5503,Z2222,Z2222⟩,⟨(R u121 Z2957 121),Z6734,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z545,(R (R Z4498 u36 36) u100 100),Z545,Z545⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5260 u102 102),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2404,(R (R (R Z5657 u36 36) u100 100) u102 102),Z2404,Z2404⟩,⟨Z3328,Z7495,Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z4945 u90 90),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5342 u90 90),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5782,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3579⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3824,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u30 Z1081 30),(R (R Z5062 u84 84) u102 102),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2083,Z5441,Z2083,Z2083⟩,⟨Z2853,Z6350,Z2853,Z2853⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4222,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1235,(R (R Z5197 u90 90) u102 102),Z1235,Z1235⟩,⟨Z2245,(R Z5599 u102 102),Z2245,Z2245⟩,⟨(R u57 Z3033 57),Z6888,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z592 76),Z4596,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u93 Z1582 93),Z5277,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2437,(R (R Z5676 u36 36) u100 100),Z2437,Z2437⟩,⟨Z3382,Z7558,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z843 65),Z4963,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1814 u100 100),(R (R (R Z5358 u36 36) u90 90) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2644 116),Z5831,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),Z4981,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,(R (R Z5363 u90 90) u102 102),Z1879,Z1879⟩,⟨(R u116 Z2649 116),Z5843,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3829,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u30 Z1090 30),(R Z5067 u84 84),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u57 Z2102 57),(R (R Z5447 u36 36) u100 100),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2860,Z6370,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z395 1),Z4239,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5202 u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z5604 u102 102),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u121 Z3048 121),Z6893,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z625 u29 29),Z4627,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1589,Z5283,Z1589,Z1589⟩,⟨Z2443,(R (R Z5683 u36 36) u100 100),Z2443,Z2443⟩,⟨Z3390,(R Z7588 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3712,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z897,(R (R Z4997 u36 36) u100 100),Z897,Z897⟩,⟨Z1931,(R Z5379 u90 90),Z1931,Z1931⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),(R Z5990 u28 28),(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩⟩,⟨⟨(R Z295 u102 102),Z3866,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1135 7),(R (R Z5086 u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5467,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6462,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z459,(R Z4282 u90 90),Z459,Z459⟩,⟨Z1372,Z5219,Z1372,Z1372⟩,⟨(R (R Z2316 u46 46) u61 61),Z5625,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 Z3205 126),Z6956,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z687,(R Z4911 u84 84),Z687,Z687⟩,⟨(R (R Z1654 u94 94) u128 128),Z5299,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2485,(R (R Z5701 u36 36) u100 100),Z2485,Z2485⟩,⟨Z3447,(R Z7744 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3754,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z958,Z5017,Z958,Z958⟩,⟨(R u7 Z1997 7),(R Z5395 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2761,Z6078,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4074 u36 36) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R (R Z5138 u84 84) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2194,Z5485,Z2194,Z2194⟩,⟨(R u57 Z2941 57),Z6618,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4445,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u76 Z1439 76),(R (R Z5249 u36 36) u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2346 u125 125),Z5643,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R Z3263 u125 125),(R Z7136 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z742 71),Z4933,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1706,(R Z5317 u90 90),Z1706,Z1706⟩,⟨(R u121 Z2542 121),Z5755,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3787,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u93 Z1054 93),Z5046,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2053 u36 36),(R Z5412 u90 90),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2830,Z6182,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z340 7),(R Z4163 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1217,(R Z5171 u84 84),Z1217,Z1217⟩,⟨Z2232,(R (R Z5588 u36 36) u100 100),Z2232,Z2232⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6808 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R Z4510 u36 36) u100 100),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5266 u102 102),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2413,(R (R Z5664 u36 36) u100 100),Z2413,Z2413⟩,⟨Z3351,(R Z7522 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u80 Z800 80),(R Z4950 u90 90),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5347 u90 90),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u116 Z2599 116),Z5795,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3674,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,Z4985,Z864,Z864⟩,⟨Z1894,(R (R Z5367 u90 90) u102 102),Z1894,Z1894⟩,⟨Z2658,Z5863,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3835,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R Z5072 u84 84),Z1108,Z1108⟩,⟨(R u121 Z2119 121),(R (R Z5452 u36 36) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2865,Z6386,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z415 65),Z4248,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5206 u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2274,Z5609,Z2274,Z2274⟩,⟨(R u121 Z3058 121),Z6897,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u93 Z637 93),Z4656,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1594 93),Z5287,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2449,(R (R Z5687 u36 36) u100 100),Z2449,Z2449⟩,⟨Z3417,(R Z7592 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z913 u84 84),(R (R Z5001 u36 36) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5383 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2735,Z6014,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z302 7),Z3881,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1143 7),(R Z5118 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5471,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u116 Z2905 116),(R Z6534 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4307 u90 90),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1378,(R Z5236 u102 102),Z1378,Z1378⟩,⟨Z2323,Z5629,Z2323,Z2323⟩,⟨Z3231,(R Z6996 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R Z703 u94 94),(R Z4917 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1672 1),Z5304,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u80 Z2498 80),(R (R Z5705 u36 36) u100 100),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3500,(R Z7754 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z968 u84 84),Z5022,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2013 71),(R Z5399 u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2770 u125 125),Z6098,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z4095,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1183,(R (R Z5146 u84 84) u102 102),Z1183,Z1183⟩,⟨Z2210,Z5490,Z2210,Z2210⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6654,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4475 u36 36) u100 100),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u93 Z1487 93),(R (R Z5253 u36 36) u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 Z2384 126),Z5650,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3321,(R Z7254 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z751 71),(R Z4937 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1732,(R Z5321 u90 90),Z1732,Z1732⟩,⟨(R u121 Z2550 121),Z5767,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3805,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1064 93),Z5051,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2076,(R Z5416 u90 90),Z2076,Z2076⟩,⟨Z2840,Z6206,Z2840,Z2840⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4189 u90 90),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1228,(R Z5181 u84 84),Z1228,Z1228⟩,⟨Z2237,(R (R Z5592 u36 36) u100 100),Z2237,Z2237⟩,⟨(R u57 Z3019 57),Z6835,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4554,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1563,Z5270,Z1563,Z1563⟩,⟨Z2423,(R (R Z5668 u36 36) u100 100),Z2423,Z2423⟩,⟨Z3357,(R Z7527 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u80 Z804 80),(R Z4955 u102 102),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1789 u36 36),(R Z5351 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2630,Z5800,Z2630,Z2630⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,Z4989,Z873,Z873⟩,⟨Z1914,(R (R Z5371 u90 90) u102 102),Z1914,Z1914⟩,⟨(R u116 Z2694 116),Z5868,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z267,Z3854,Z267,Z267⟩,⟨Z1121,(R (R (R Z5077 u84 84) u90 90) u102 102),Z1121,Z1121⟩,⟨(R u121 Z2126 121),(R Z5456 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2872,Z6418,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4267 u36 36) u90 90) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,(R Z5211 u102 102),Z1341,Z1341⟩,⟨(R u76 Z2281 76),Z5613,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3071,Z6925,Z3071,Z3071⟩⟩,⟨⟨Z652,Z4683,Z652,Z652⟩,⟨Z1604,Z5291,Z1604,Z1604⟩,⟨Z2453,(R (R Z5692 u36 36) u100 100),Z2453,Z2453⟩,⟨Z3425,Z7627,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,(R Z5007 u102 102),Z926,Z926⟩,⟨(R u7 Z1984 7),(R Z5387 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6034,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z312 7),Z3885,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5128 u36 36) u84 84) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2177,Z5475,Z2177,Z2177⟩,⟨Z2914,(R Z6550 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u76 Z477 76),Z4352,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1389,Z5240,Z1389,Z1389⟩,⟨Z2330,Z5633,Z2330,Z2330⟩,⟨(R (R Z3235 u61 61) u64 64),Z7031,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4924,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),Z5308,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),(R Z5716 u102 102),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3506,(R Z7762 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3775,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z976,Z5030,Z976,Z976⟩,⟨(R u71 Z2021 71),(R Z5404 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2807 126),Z6118,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4123 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1197,(R Z5153 u84 84),Z1197,Z1197⟩,⟨Z2219,Z5499,Z2219,Z2219⟩,⟨(R u121 Z2953 121),Z6678,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4492 u36 36) u100 100),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5257 u36 36) u100 100),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2396 u102 102),(R (R (R Z5654 u36 36) u100 100) u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3325,(R Z7359 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z4942 u90 90),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1737,(R Z5326 u90 90),Z1737,Z1737⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5774,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3572⟩⟩,⟨⟨⟨Z141,Z3821,Z141,Z141⟩,⟨Z1077,(R Z5058 u84 84),Z1077,Z1077⟩,⟨(R Z2080 u102 102),Z5434,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2850,(R Z6254 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z366 71),(R Z4211 u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1232,(R Z5193 u90 90),Z1232,Z1232⟩,⟨Z2241,(R (R Z5596 u36 36) u100 100),Z2241,Z2241⟩,⟨(R u57 Z3029 57),Z6884,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z4579,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1578,Z5274,Z1578,Z1578⟩,⟨Z2430,(R (R Z5672 u36 36) u100 100),Z2430,Z2430⟩,⟨Z3375,Z7539,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z817 1),Z4960,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1805,(R (R (R Z5355 u36 36) u90 90) u100 100),Z1805,Z1805⟩,⟨(R Z2637 u52 52),Z5810,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z882,(R (R Z4993 u36 36) u100 100),Z882,Z882⟩,⟨(R Z1922 u102 102),(R Z5375 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z5954,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨Z272,Z3861,Z272,Z272⟩,⟨(R Z1127 u94 94),(R (R Z5081 u84 84) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2138,(R Z5463 u102 102),Z2138,Z2138⟩,⟨Z2876,Z6434,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z431 65),(R Z4274 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1364 u28 28),Z5215,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2295,Z5618,Z2295,Z2295⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6949 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z4905 u84 84) u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1637,Z5295,Z1637,Z1637⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z5697 u36 36) u100 100),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3441,(R Z7736 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z942,(R Z5011 u102 102),Z942,Z942⟩,⟨(R u7 Z1992 7),(R Z5391 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2749,Z6054,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z317 7),(R Z4058 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5133 u36 36) u84 84) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2186,Z5481,Z2186,Z2186⟩,⟨(R u116 Z2923 116),Z6586,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R Z491 u90 90),Z4432,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1393,Z5245,Z1393,Z1393⟩,⟨Z2339,Z5638,Z2339,Z2339⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7097 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4928,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1700 65),Z5312,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2525 57),(R Z5750 u102 102),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3524,Z7808,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3782,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1046,Z5040,Z1046,Z1046⟩,⟨Z2030,(R Z5408 u90 90),Z2030,Z2030⟩,⟨Z2825,Z6138,Z2825,Z2825⟩⟩,⟨⟨Z334,(R (R Z4147 u84 84) u102 102),Z334,Z334⟩,⟨Z1205,(R Z5163 u84 84),Z1205,Z1205⟩,⟨Z2223,Z5505,Z2223,Z2223⟩,⟨(R u121 Z2961 121),Z6735,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z4499 u36 36) u100 100),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5261 u102 102),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2407,(R (R (R Z5659 u36 36) u100 100) u102 102),Z2407,Z2407⟩,⟨Z3335,Z7497,Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z4946 u90 90),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5343 u90 90),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5785,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3609⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3825,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1082,(R Z5063 u84 84),Z1082,Z1082⟩,⟨(R u57 Z2086 57),Z5442,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2854,Z6354,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z370 71),Z4223,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1239 57),(R Z5198 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2248,(R Z5600 u102 102),Z2248,Z2248⟩,⟨(R u57 Z3034 57),Z6889,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z596 76),Z4615,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u93 Z1583 93),Z5278,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2438,(R (R Z5678 u36 36) u100 100),Z2438,Z2438⟩,⟨Z3384,(R Z7568 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z845 65),Z4964,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1815 u100 100),(R (R (R Z5359 u36 36) u90 90) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2645 116),Z5833,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),Z4982,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1885,(R (R Z5364 u90 90) u102 102),Z1885,Z1885⟩,⟨Z2652,Z5846,Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3830,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u30 Z1093 30),(R Z5069 u84 84),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u121 Z2112 121),(R (R Z5448 u36 36) u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2862,Z6374,Z2862,Z2862⟩⟩,⟨⟨(R u1 Z398 1),Z4243,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R Z5203 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2269,(R Z5606 u102 102),Z2269,Z2269⟩,⟨(R u121 Z3055 121),Z6894,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u93 Z628 93),Z4639,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1590 93),Z5284,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2444,(R (R Z5684 u36 36) u100 100),Z2444,Z2444⟩,⟨Z3412,(R Z7589 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3713,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z909,(R (R Z4998 u36 36) u100 100),Z909,Z909⟩,⟨Z1937,(R Z5380 u90 90),Z1937,Z1937⟩,⟨Z2719,Z5998,Z2719,Z2719⟩⟩,⟨⟨(R Z296 u102 102),Z3868,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1137 7),(R (R Z5087 u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5468,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6478,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z460,(R Z4283 u90 90),Z460,Z460⟩,⟨Z1374,Z5220,Z1374,Z1374⟩,⟨(R (R Z2318 u46 46) u61 61),Z5626,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u126 Z3207 126),(R Z6961 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 Z689 80),(R Z4913 u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1659,Z5301,Z1659,Z1659⟩,⟨(R u80 Z2487 80),(R (R Z5702 u36 36) u100 100),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3449,(R Z7747 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z964 u84 84),Z5019,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2007 71),(R Z5396 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2766 u125 125),Z6082,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4076 u36 36) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R (R Z5140 u84 84) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2196,Z5486,Z2196,Z2196⟩,⟨(R u57 Z2945 57),Z6626,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z517 u12 12),Z4447,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5250 u36 36) u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2347 u125 125),Z5645,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3317,Z7158,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z745 71),Z4934,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,(R Z5318 u90 90),Z1712,Z1712⟩,⟨(R u121 Z2544 121),Z5759,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3789,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1056,Z5047,Z1056,Z1056⟩,⟨Z2054,(R Z5413 u90 90),Z2054,Z2054⟩,⟨Z2832,Z6190,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z341 7),(R Z4167 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1222,(R Z5174 u84 84),Z1222,Z1222⟩,⟨Z2233,(R (R Z5589 u36 36) u100 100),Z2233,Z2233⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6812,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R Z4511 u36 36) u100 100),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1553,(R Z5267 u102 102),Z1553,Z1553⟩,⟨Z2417,(R (R Z5665 u36 36) u100 100),Z2417,Z2417⟩,⟨Z3352,(R Z7523 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z4951 u90 90),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1765,(R Z5348 u90 90),Z1765,Z1765⟩,⟨(R u116 Z2602 116),Z5796,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3675,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z866,Z4986,Z866,Z866⟩,⟨Z1897,(R (R Z5368 u90 90) u102 102),Z1897,Z1897⟩,⟨Z2659,Z5864,Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3837,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,(R (R Z5073 u84 84) u90 90),Z1114,Z1114⟩,⟨(R u121 Z2121 121),(R (R Z5453 u36 36) u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2866,Z6390,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z418 65),(R Z4261 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1294 30),(R Z5207 u90 90),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u76 Z2275 76),Z5610,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u121 Z3059 121),Z6898,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u93 Z641 93),Z4667,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1595 93),Z5288,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2450,(R (R Z5688 u36 36) u100 100),Z2450,Z2450⟩,⟨Z3418,(R Z7593 u28 28),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3725,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5002 u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5384 u90 90),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2738,Z6018,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z304 7),Z3882,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R Z5125 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2164,Z5472,Z2164,Z2164⟩,⟨Z2908,(R Z6538 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4322 u36 36) u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1379,Z5237,Z1379,Z1379⟩,⟨Z2325,Z5630,Z2325,Z2325⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6997 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z705,(R Z4919 u84 84),Z705,Z705⟩,⟨(R u1 Z1674 1),Z5305,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2501 u128 128),(R (R Z5706 u36 36) u100 100),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3501,(R Z7755 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,Z5024,Z969,Z969⟩,⟨(R u71 Z2016 71),(R Z5400 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2771 u125 125),Z6102,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z327 71),Z4099,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1189,(R Z5148 u84 84),Z1189,Z1189⟩,⟨Z2212,Z5491,Z2212,Z2212⟩,⟨(R u121 Z2949 121),Z6662,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4485 u36 36) u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u93 Z1490 93),(R (R Z5254 u36 36) u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 Z2386 126),Z5651,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3322,(R Z7256 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z4939 u90 90),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R Z1734 u36 36),(R Z5323 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2551 121),Z5768,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3806,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1067 93),Z5052,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5417 u90 90),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2847,Z6214,Z2847,Z2847⟩⟩,⟨⟨(R u71 Z363 71),(R Z4191 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1229 u84 84),(R Z5187 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2238,(R (R Z5593 u36 36) u100 100),Z2238,Z2238⟩,⟨(R u57 Z3020 57),(R Z6843 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z4556,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1571,Z5271,Z1571,Z1571⟩,⟨Z2426,(R (R Z5669 u36 36) u100 100),Z2426,Z2426⟩,⟨Z3359,(R Z7528 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u80 Z808 80),Z4956,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R Z1790 u36 36),(R (R (R (R Z5352 u36 36) u90 90) u100 100) u102 102),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2632,Z5802,Z2632,Z2632⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z875,Z4990,Z875,Z875⟩,⟨(R Z1919 u102 102),(R (R Z5372 u90 90) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u116 Z2697 116),Z5869,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z268,Z3858,Z268,Z268⟩,⟨(R Z1123 u94 94),(R (R Z5078 u84 84) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2128 121),(R Z5460 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2873,Z6422,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4268 u36 36) u90 90) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,Z5212,Z1358,Z1358⟩,⟨(R u76 Z2284 76),Z5615,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6931,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z657,Z4691,Z657,Z657⟩,⟨Z1606,Z5292,Z1606,Z1606⟩,⟨Z2454,(R (R Z5693 u36 36) u100 100),Z2454,Z2454⟩,⟨Z3427,(R Z7649 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3735,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,(R Z5008 u102 102),Z935,Z935⟩,⟨(R u7 Z1986 7),(R Z5388 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6038,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),(R Z3903 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5130 u36 36) u84 84) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2180,Z5476,Z2180,Z2180⟩,⟨(R u116 Z2916 116),(R Z6554 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4422 u36 36) u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1390,Z5241,Z1390,Z1390⟩,⟨Z2332,Z5634,Z2332,Z2332⟩,⟨Z3255,Z7082,Z3255,Z3255⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4925 u36 36) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),Z5309,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2515 57),(R Z5740 u102 102),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3517,(R Z7763 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3776,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z982,Z5031,Z982,Z982⟩,⟨(R u71 Z2022 71),(R Z5405 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2809 126),Z6122,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4126 u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1200,(R Z5154 u84 84),Z1200,Z1200⟩,⟨Z2220,Z5500,Z2220,Z2220⟩,⟨(R u121 Z2955 121),Z6686,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4494 u36 36) u100 100),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5258 u102 102),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2401,(R (R (R Z5655 u36 36) u100 100) u102 102),Z2401,Z2401⟩,⟨Z3326,(R Z7491 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z4943 u90 90),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1746,(R (R (R Z5340 u36 36) u90 90) u100 100),Z1746,Z1746⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5776,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3575⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3822,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u30 Z1078 30),(R Z5060 u84 84),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R Z2081 u100 100),Z5438,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2851,Z6262,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z367 71),Z4213,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1233 u84 84),(R Z5195 u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2242,(R (R Z5597 u36 36) u100 100),Z2242,Z2242⟩,⟨(R u57 Z3030 57),Z6885,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z4584,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u93 Z1580 93),Z5275,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2433,(R (R Z5673 u36 36) u100 100),Z2433,Z2433⟩,⟨Z3376,Z7543,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z823 1),Z4961,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1808,(R (R (R Z5356 u36 36) u90 90) u100 100),Z1808,Z1808⟩,⟨(R u116 Z2642 116),Z5818,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z883,(R (R Z4994 u36 36) u100 100),Z883,Z883⟩,⟨Z1923,(R Z5376 u90 90),Z1923,Z1923⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z5958,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩⟩,⟨⟨Z285,Z3862,Z285,Z285⟩,⟨(R Z1128 u94 94),(R (R Z5082 u84 84) u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2140,Z5464,Z2140,Z2140⟩,⟨Z2877,Z6438,Z2877,Z2877⟩⟩,⟨⟨Z436,(R Z4276 u90 90),Z436,Z436⟩,⟨(R Z1365 u28 28),Z5216,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2306,Z5619,Z2306,Z2306⟩,⟨(R u116 Z3117 116),Z6951,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u80 Z679 80),(R Z4908 u84 84),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u80 Z1638 80),Z5296,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R Z5698 u36 36) u100 100),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3443,(R Z7737 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3750,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z943,Z5012,Z943,Z943⟩,⟨(R u7 Z1993 7),(R Z5392 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2755,(R Z6062 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z318 71),(R Z4060 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5134 u36 36) u84 84) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2187,Z5482,Z2187,Z2187⟩,⟨(R Z2928 u128 128),Z6598,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z493,Z4435,Z493,Z493⟩,⟨(R u76 Z1426 76),Z5246,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2342 u125 125),Z5639,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7128 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4929,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1701 65),(R Z5314 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2535 121),(R Z5752 u102 102),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3525,Z7812,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3783,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1049 u29 29),Z5042,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2044,(R Z5409 u90 90),Z2044,Z2044⟩,⟨Z2826,Z6142,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z335 7),(R Z4150 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1207,(R Z5167 u84 84),Z1207,Z1207⟩,⟨Z2224,Z5507,Z2224,Z2224⟩,⟨(R u121 Z2962 121),Z6737,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4500 u36 36) u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5263 u102 102),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2408,(R (R (R Z5661 u36 36) u100 100) u102 102),Z2408,Z2408⟩,⟨Z3337,(R Z7512 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z4947 u90 90),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5344 u90 90),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u116 Z2589 116),Z5790,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3610⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3826,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u30 Z1084 30),(R Z5064 u84 84),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u57 Z2089 57),(R (R (R Z5443 u36 36) u100 100) u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2855,Z6358,Z2855,Z2855⟩⟩,⟨⟨Z387,Z4227,Z387,Z387⟩,⟨(R u57 Z1250 57),(R Z5199 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2254,(R Z5601 u102 102),Z2254,Z2254⟩,⟨(R u121 Z3045 121),Z6890,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z599,Z4616,Z599,Z599⟩,⟨Z1585,Z5279,Z1585,Z1585⟩,⟨Z2439,(R (R Z5679 u36 36) u100 100),Z2439,Z2439⟩,⟨Z3385,(R Z7578 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z847 65),Z4965,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1816 u100 100),(R (R (R Z5360 u36 36) u90 90) u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 Z2646 116),Z5834,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38576 ok38576)
