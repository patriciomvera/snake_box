import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s35704 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440961) (lf 130854232637460) (lf 90117)) (node (lf 123708011454623) (lf 1080990363466727526) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197695665) (lf 14631305280) (lf 141300197695665) (lf 141300197695665)) (node (lf 193520556818464) (lf 13154844740) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 7379382255801213173892) (lf 100064618266635) (lf 7305703371390492999706) (lf 7379382255801213173892)) (node (lf 11879637157) (lf 9150539907251877609496) (lf 11879637157) (lf 11879637157)) (node (lf 40136939708425) (lf 1917146) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040009) (lf 936823494652624904) (lf 2040009) (lf 2040009))) (node (node (lf 9731940489) (lf 1026915279751708683) (lf 828759099868315690) (lf 9731940489)) (node (lf 11879702699) (lf 125354795368476) (lf 11879702699) (lf 11879702699)) (node (lf 5436465223) (lf 1103490769752735756) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 7453277314084833198088) (lf 2007251) (lf 2007251))) (node (node (lf 120407194837147) (lf 1026930675263766600) (lf 120407194837147) (lf 120407194837147)) (node (lf 101717107859607) (lf 8486457135990288580660) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728659) (lf 1103489671583268896) (lf 1728659) (lf 1728659)) (node (lf 3162383) (lf 7674593209172499939340) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1138823) (lf 3391821) (lf 8191048005539336503318) (lf 1138823)) (node (lf 1335331) (lf 8486204919017992585240) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 116561655005256) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 114361960628286) (lf 15369789603) (lf 15369789603))) (node (node (lf 95117487743109) (lf 102264783036440) (lf 7674584212968361459744) (lf 95117487743109)) (node (lf 1515657) (lf 7822194192156302082076) (lf 1515657) (lf 1515657)) (node (lf 13490495625) (lf 136355548954736) (lf 13490495625) (lf 13490495625)) (node (lf 16175177963) (lf 6125012661583527231496) (lf 16175177963) (lf 16175177963))) (node (node (lf 14161207443) (lf 954862086109429812) (lf 8191237171017337569328) (lf 14161207443)) (node (lf 11216124826914795126800) (lf 9150449846254446313516) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14966972615) (lf 134703328296980) (lf 14966972615) (lf 14966972615)) (node (lf 2023655) (lf 7453367386077380771848) (lf 2023655) (lf 2023655))) (node (node (lf 15944730714125) (lf 1026932871938015243) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115288703129) (lf 12483739702) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826967) (lf 1103490771363348516) (lf 1826967) (lf 1826967)) (node (lf 3490073) (lf 7305793435686459179020) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409392645) (lf 3277151) (lf 828759098526138390) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 9150395792063801491480) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907571876035) (lf 8855392030659290234956) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369543845) (lf 1103503968053215306) (lf 15369543845) (lf 15369543845))) (node (node (lf 253963) (lf 10200743947) (lf 7305766425083811184672) (lf 253963)) (node (lf 8633913990596238000266) (lf 7822239228152575868956) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129207314768067) (lf 82472499068936) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192090799) (lf 7453205256490795139080) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10256524826167014998022) (lf 1026920779659116598) (lf 936859785516154954) (lf 10256524826167014998022)) (node (lf 16174686353) (lf 1053967668673806380) (lf 16174686353) (lf 16174686353)) (node (lf 53331750363153) (lf 96767089967126) (lf 53331750363153) (lf 53331750363153)) (node (lf 17181868268) (lf 101164465160204) (lf 17181868268) (lf 17181868268))) (node (node (lf 6375612447) (lf 1117009264881107028) (lf 6375612447) (lf 6375612447)) (node (lf 855786745484361882) (lf 13423296584) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711950549) (lf 1103496269055787046) (lf 16711950549) (lf 16711950549)) (node (lf 3309861) (lf 936833390257324052) (lf 3309861) (lf 3309861)))) (node (node (node (lf 581639) (lf 3309935) (lf 7674737329858134196246) (lf 581639)) (node (lf 125905692565637) (lf 8265042148516679974936) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 8412724220483030745172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175128805) (lf 7231754255613330292744) (lf 16175128805) (lf 16175128805))) (node (node (lf 1695879) (lf 128653329661963) (lf 7305766427282834440228) (lf 1695879)) (node (lf 130303739076749) (lf 1053954473460334620) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323595) (lf 1103503963624030216) (lf 130306155323595) (lf 130306155323595)) (node (lf 17248952559) (lf 7305658325498614562824) (lf 17248952559) (lf 17248952559))) (node (node (lf 1261025489527685140) (lf 136351925231736) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 169328347742228) (lf 12483723316) (lf 169328347742228) (lf 169328347742228)) (node (lf 132505178579089) (lf 1103478676064174106) (lf 132505178579089) (lf 132505178579089)) (node (lf 3326211) (lf 7305604284502109274124) (lf 3326211) (lf 3326211))) (node (node (lf 1318945) (lf 1080987064931844192) (lf 1318945) (lf 1318945)) (node (lf 864796144299327646) (lf 15033909344) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 999919527894007962) (lf 130853293113386) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211569) (lf 936839987327189012) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 936856480001851412) (lf 155659)) (node (lf 106113677893777) (lf 136355146457208) (lf 106113677893777) (lf 106113677893777)) (node (lf 1153027620231119024) (lf 123158187999296) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101321425) (lf 13557497930) (lf 15101321425) (lf 15101321425))) (node (node (lf 352267) (lf 116557292929035) (lf 1071957876719599642) (lf 352267)) (node (lf 11879637129) (lf 8412724187497681911832) (lf 11879637129) (lf 11879637129)) (node (lf 1477224663142154248) (lf 125359358771296) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 131407546245291) (lf 5903633718300100444168) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 10805715081) (lf 128654403534859) (lf 936849888971980842) (lf 10805715081)) (node (lf 12819226795) (lf 7822230229749414133804) (lf 12819226795) (lf 12819226795)) (node (lf 6375989323) (lf 1103503963892465676) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 882806691161735176) (lf 2023603) (lf 2023603))) (node (node (lf 102815008776339) (lf 128656283328584) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076653869361651925158) (lf 116560312827956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 22817710148) (lf 1103496268653133856) (lf 22817710148) (lf 22817710148)) (node (lf 3293455) (lf 7305676342096147333132) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204363) (lf 3539277) (lf 7305631311597431685142) (lf 1204363)) (node (lf 11476967587) (lf 6641602569237720039448) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 1053965471529566280) (lf 15235375299) (lf 15235375299)) (node (lf 15772442819) (lf 1103492972534120516) (lf 15772442819) (lf 15772442819))) (node (node (lf 112711552868493) (lf 954846692946640920) (lf 7305658338692754096160) (lf 112711552868493)) (node (lf 1342097980609806346) (lf 9150359765465805717532) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1663051) (lf 16443031590) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 7305604282303086018568) (lf 16175177957) (lf 16175177957))) (node (node (lf 29139004465171) (lf 119858847449099) (lf 891817192172601406) (lf 29139004465171)) (node (lf 132503030849709) (lf 112161729380396) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712209) (lf 134704133701652) (lf 1712209) (lf 1712209)) (node (lf 3080313) (lf 7674737322161552801800) (lf 3080313) (lf 3080313))) (node (node (lf 1279038238836817932) (lf 1080976069815566412) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953526425) (lf 8855301946572114755638) (lf 12953526425) (lf 12953526425)) (node (lf 1108007568218308758) (lf 114360215797796) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3277083) (lf 738672804676943892) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 882806692101259286) (lf 4630683653)) (node (lf 15369281699) (lf 864793393237590040) (lf 15369281699) (lf 15369281699)) (node (lf 117111747322053) (lf 14631403596) (lf 117111747322053) (lf 117111747322053)) (node (lf 196819964190790) (lf 130855843250256) (lf 196819964190790) (lf 196819964190790))) (node (node (lf 647215) (lf 810733704162213916) (lf 7453376406470775062560) (lf 647215)) (node (lf 26941055131661) (lf 864793393506025500) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058123378647646346) (lf 1103473177297993736) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1080995317913796782) (lf 6125057697579801018376) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 100615582834835) (lf 12214255623) (lf 7453376422963449479230) (lf 100615582834835)) (node (lf 12550840499) (lf 131952938975276) (lf 12550840499) (lf 12550840499)) (node (lf 101553901283135817486237712) (lf 108861718052886) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17248952545) (lf 936825693675880460) (lf 17248952545) (lf 17248952545))) (node (node (lf 4228112407) (lf 123159932829707) (lf 4228112407) (lf 4228112407)) (node (lf 11732417495893667069982) (lf 13691732044) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 16711950537) (lf 130853024677926) (lf 16711950537) (lf 16711950537)) (node (lf 3260711) (lf 101165807435796) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1630343) (lf 3375481) (lf 6051252716781923729434) (lf 1630343)) (node (lf 56628540137507) (lf 109961363914776) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630151028807) (lf 1053967671358160980) (lf 56630151028807) (lf 56630151028807)) (node (lf 16711999689) (lf 8190984947447971807240) (lf 16711999689) (lf 16711999689))) (node (node (lf 7600842271574581133446) (lf 10470121500) (lf 882806693175001126) (lf 7600842271574581133446)) (node (lf 1062944631225090188) (lf 8412670146501176623132) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886871693) (lf 1103466580496564236) (lf 130305886871693) (lf 130305886871693)) (node (lf 141303419363505) (lf 8781397851398063046664) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10805780631) (lf 918839886160166976) (lf 10805780631) (lf 10805780631)) (node (lf 134152566751396) (lf 8855301945472603127860) (lf 134152566751396) (lf 134152566751396)) (node (lf 8855446076609906966728) (lf 1103490770692259866) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3514795) (lf 6125039685380314759180) (lf 3514795) (lf 3514795))) (node (node (lf 53330676293661) (lf 15033524320) (lf 53330676293661) (lf 53330676293661)) (node (lf 1581121) (lf 1917114) (lf 1581121) (lf 1581121)) (node (lf 192420910841886) (lf 104465416306736) (lf 192420910841886) (lf 192420910841886)) (node (lf 3391797) (lf 936842186350477332) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548883) (lf 3342663) (lf 999907975236206612) (lf 548883)) (node (lf 123708011454617) (lf 16107044875) (lf 123708011454617) (lf 123708011454617)) (node (lf 1597507) (lf 15705047104) (lf 1597507) (lf 1597507)) (node (lf 123710025113761) (lf 14899675230) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1400971) (lf 15704580107) (lf 7674737332057157451802) (lf 1400971)) (node (lf 12416589989) (lf 123155503644696) (lf 12416589989) (lf 12416589989)) (node (lf 13490512069) (lf 136354475212896) (lf 13490512069) (lf 13490512069)) (node (lf 131407411962027) (lf 828744803935240200) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14027071633) (lf 1116987274916986924) (lf 7674755355251759988778) (lf 14027071633)) (node (lf 16040583343) (lf 100067101294636) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 10737680404) (lf 7449862223) (lf 7449862223)) (node (lf 1108019663920054450) (lf 999900281473581064) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 6862900449933387776138) (lf 1117002667811340360) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9076653868811560468630) (lf 123157382692916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 186922681532436) (lf 1103473179177041956) (lf 186922681532436) (lf 186922681532436)) (node (lf 3227925) (lf 7231916387398939181068) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597587) (lf 3342673) (lf 7674584207470803320854) (lf 1597587)) (node (lf 12013887651) (lf 1053936881005592600) (lf 12013887651) (lf 12013887651)) (node (lf 55531042021443) (lf 125357748158536) (lf 55531042021443) (lf 55531042021443)) (node (lf 23891583044) (lf 1103512763743715396) (lf 23891583044) (lf 23891583044))) (node (node (lf 112711552966797) (lf 1008889888475185176) (lf 7231916398394055458848) (lf 112711552966797)) (node (lf 129204227498147) (lf 7822230220953321111580) (lf 129204227498147) (lf 129204227498147)) (node (lf 113813212455107) (lf 16443228222) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906676909) (lf 8781343808202534502408) (lf 15906676909) (lf 15906676909))) (node (node (lf 46732801155093) (lf 1080962874132037643) (lf 909834889216999492) (lf 46732801155093)) (node (lf 12953460909) (lf 9150539918246993887276) (lf 12953460909) (lf 12953460909)) (node (lf 62127843434569) (lf 134706147213332) (lf 62127843434569) (lf 62127843434569)) (node (lf 17249018103) (lf 8781559980984648679432) (lf 17249018103) (lf 17249018103))) (node (node (lf 10738704538) (lf 1008922871206674443) (lf 10738704538) (lf 10738704538)) (node (lf 105015911276715) (lf 125356540198966) (lf 105015911276715) (lf 105015911276715)) (node (lf 1745049) (lf 1103475378334548006) (lf 1745049) (lf 1745049)) (node (lf 3473693) (lf 882787994900283412) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221568645) (lf 3424613) (lf 1071957876451164182) (lf 13221568645)) (node (lf 12148121765) (lf 12483493912) (lf 12148121765) (lf 12148121765)) (node (lf 125908377247941) (lf 9150611993433217990732) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007335) (lf 5682227753418909384712) (lf 15504007335) (lf 15504007335))) (node (node (lf 1302673) (lf 918820090991050763) (lf 828753601907441700) (lf 1302673)) (node (lf 1351106279510458380) (lf 12483526684) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535388921869) (lf 12349145096) (lf 44535388921869) (lf 44535388921869)) (node (lf 1076488969238724782) (lf 7231862342004387381256) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12282159251) (lf 116560715898964) (lf 8191264204709729747014) (lf 12282159251)) (node (lf 12282388643) (lf 8412535051706494795828) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573325) (lf 1103503964563554326) (lf 123709085573325) (lf 123709085573325)) (node (lf 3162371) (lf 7305586270103599759372) (lf 3162371) (lf 3162371))) (node (node (lf 10805829783) (lf 131956025982987) (lf 10805829783) (lf 10805829783)) (node (lf 106115691405487) (lf 14228602964) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610245066955) (lf 12349423658) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195179) (lf 747687700647411732) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79791760533807327459983364) (lf 3473785) (lf 7305631313796454940698) (lf 79791760533807327459983364)) (node (lf 10847144912193109417990) (lf 8412634115505134338072) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13490512067) (lf 9150666041026793046100) (lf 13490512067) (lf 13490512067)) (node (lf 16175112393) (lf 720650709317615624) (lf 16175112393) (lf 16175112393))) (node (node (lf 3288473613) (lf 918828891043889196) (lf 7305766428382346068006) (lf 3288473613)) (node (lf 3288719399) (lf 9150539909450900865052) (lf 3288719399) (lf 3288719399)) (node (lf 130305886822541) (lf 1103473177566429196) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057660081) (lf 7305676339897124077576) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12416458905) (lf 128655745875979) (lf 12416458905) (lf 12416458905)) (node (lf 1396149973036613654) (lf 7822338320538517733428) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 8855446076609906933904) (lf 1103503964831989786) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3227913) (lf 7231844329804901122060) (lf 3227913) (lf 3227913))) (node (node (lf 87046200935750735069642768) (lf 1080989262411497483) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1441187619047604256) (lf 109964048269376) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101321423) (lf 1103492971191943216) (lf 15101321423) (lf 15101321423)) (node (lf 3522869) (lf 909823886718533652) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 6125012669280108625942) (lf 1138821)) (node (lf 8265006124671624773784) (lf 6641530511643681980440) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 13356277955) (lf 9150503904843137646664) (lf 13356277955) (lf 13356277955)) (node (lf 141302345375905) (lf 1103490773108179006) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 42334217805837) (lf 774702707851493400) (lf 828752502127362080) (lf 42334217805837)) (node (lf 1515685) (lf 131951596797976) (lf 1515685) (lf 1515685)) (node (lf 1646791) (lf 131956697071716) (lf 1646791) (lf 1646791)) (node (lf 1071986469458690218) (lf 7674521149379438624776) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1812111379) (lf 900818890580885556) (lf 936849889374634032) (lf 1812111379)) (node (lf 62126769446959) (lf 7822284272944942678060) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040730831) (lf 134701985955860) (lf 16040730831) (lf 16040730831)) (node (lf 2007221) (lf 7453340364479616499720) (lf 2007221) (lf 2007221))) (node (node (lf 8043618172539877081226) (lf 954875276826345483) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115288719513) (lf 15704948788) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728711) (lf 12349374500) (lf 1728711) (lf 1728711)) (node (lf 3227927) (lf 891813890684928012) (lf 3227927) (lf 3227927)))) (node (node (node (lf 872488965) (lf 3490133) (lf 7674593214670058078230) (lf 872488965)) (node (lf 55528894275619) (lf 8264952076524132401176) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042086981) (lf 136352864600136) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789637) (lf 1103503967784779846) (lf 15369789637) (lf 15369789637))) (node (node (lf 7527046286980976582794) (lf 128653061193739) (lf 891813892027105312) (lf 7527046286980976582794)) (node (lf 129205167022243) (lf 1053941279320604700) (lf 129205167022243) (lf 129205167022243)) (node (lf 129206375243971) (lf 1103458883646619656) (lf 129206375243971) (lf 129206375243971)) (node (lf 13503521126143398363182) (lf 828750301493461000) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1237015) (lf 12080021515) (lf 909835988728627270) (lf 1237015)) (node (lf 132504104607917) (lf 14631141420) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192781) (lf 1103473178237517846) (lf 62128917192781) (lf 62128917192781)) (node (lf 2039993) (lf 675616911396077580) (lf 2039993) (lf 2039993))) (node (node (lf 1302559) (lf 128657088217099) (lf 1302559) (lf 1302559)) (node (lf 104466155454634) (lf 1008911882130292800) (lf 104466155454634) (lf 104466155454634)) (node (lf 2040009) (lf 1103486373450989606) (lf 2040009) (lf 2040009)) (node (lf 3244321) (lf 747682203089190932) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1105927) (lf 3359079) (lf 7453367393773962166294) (lf 1105927)) (node (lf 15369412773) (lf 9150449835259330035736) (lf 15369412773) (lf 15369412773)) (node (lf 8412670172896167502018) (lf 131955086458956) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15503777959) (lf 6272523563778688778248) (lf 15503777959) (lf 15503777959))) (node (node (lf 1433739) (lf 119857236639755) (lf 855785095276511268) (lf 1433739)) (node (lf 95119232770189) (lf 105563585773596) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495239061920104460) (lf 1103490769484300296) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 202317723713584) (lf 6494001586253917896712) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 18143619768341) (lf 125356808634379) (lf 18143619768341) (lf 18143619768341)) (node (lf 6863008549520194945170) (lf 918836590645182516) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 132505178579145) (lf 90170288537626) (lf 132505178579145) (lf 132505178579145)) (node (lf 3252619) (lf 6125012663782550487052) (lf 3252619) (lf 3252619))) (node (node (lf 12819095707) (lf 1026943869403299936) (lf 12819095707) (lf 12819095707)) (node (lf 105015911309487) (lf 136354073100408) (lf 105015911309487) (lf 105015911309487)) (node (lf 122060489244874) (lf 111062083518506) (lf 122060489244874) (lf 122060489244874)) (node (lf 3440941) (lf 792724797103849492) (lf 3440941) (lf 3440941)))) (node (node (node (lf 10268778629) (lf 3219847) (lf 828755800259641370) (lf 10268778629)) (node (lf 15503515811) (lf 8265096191712208519192) (lf 15503515811) (lf 15503515811)) (node (lf 15503843527) (lf 128658163056740) (lf 15503843527) (lf 15503843527)) (node (lf 1876169) (lf 101164196724744) (lf 1876169) (lf 1876169))) (node (node (lf 5435957257) (lf 119858311258156) (lf 7453376409769309945894) (lf 5435957257)) (node (lf 4228243499) (lf 1053965468576776220) (lf 4228243499) (lf 4228243499)) (node (lf 1062962225558880396) (lf 134702523580428) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303419117745) (lf 828759097586614280) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10404098780955983101962) (lf 954873081225707592) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015777091763) (lf 112162266251316) (lf 105015777091763) (lf 105015777091763)) (node (lf 14295916739) (lf 1103478676466827296) (lf 14295916739) (lf 14295916739)) (node (lf 3178765) (lf 8191075021639542636556) (lf 3178765) (lf 3178765))) (node (node (lf 88521357631641) (lf 15301640199) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115691323553) (lf 1053958873922830400) (lf 106115691323553) (lf 106115691323553)) (node (lf 1008928926708908190) (lf 1103512762401538096) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162431) (lf 108863999754260) (lf 3162431) (lf 3162431)))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 891817184522125332) (lf 155653)) (node (lf 88521223381137) (lf 1117019160485757030) (lf 88521223381137) (lf 88521223381137)) (node (lf 141300197695649) (lf 8412724209487914467392) (lf 141300197695649) (lf 141300197695649)) (node (lf 1585320401457250336) (lf 134703463465030) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1138699) (lf 105562176487435) (lf 891813891624452122) (lf 1138699)) (node (lf 11208532105) (lf 116558433779736) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453641) (lf 16107913328) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117024664420122824) (lf 999873890375335944) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 10805715085) (lf 1026915282369413164) (lf 7305703380186586021930) (lf 10805715085)) (node (lf 12819243183) (lf 15704752156) (lf 12819243183) (lf 12819243183)) (node (lf 6376005711) (lf 1103492968776024076) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 7674638242969750470664) (lf 2007219) (lf 2007219))) (node (node (lf 102814874558611) (lf 1026930672914726923) (lf 102814874558611) (lf 102814874558611)) (node (lf 135802102669463) (lf 1053958873117524020) (lf 135802102669463) (lf 135802102669463)) (node (lf 14698569923) (lf 1103490771094913056) (lf 14698569923) (lf 14698569923)) (node (lf 3211535) (lf 6494019602851450667020) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204359) (lf 3440973) (lf 6125039690877872898070) (lf 1204359)) (node (lf 2617548835) (lf 1053928084912439320) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 128657491820616) (lf 14161600707) (lf 14161600707)) (node (lf 15772475619) (lf 1103512763341062206) (lf 15772475619) (lf 15772475619))) (node (node (lf 112709673787525) (lf 864774700399067160) (lf 6494001599448057430048) (lf 112709673787525)) (node (lf 828759099600830600) (lf 981879287236100124) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1712329) (lf 16442785800) (lf 1712329) (lf 1712329)) (node (lf 15906726117) (lf 6493947543058389352456) (lf 15906726117) (lf 15906726117))) (node (node (lf 12013756563) (lf 954862082686615563) (lf 7453376415266868084784) (lf 12013756563)) (node (lf 11216124835161333678096) (lf 105564659515436) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040714439) (lf 134703462531092) (lf 16040714439) (lf 16040714439)) (node (lf 16577781943) (lf 7674728314962298044424) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888187405) (lf 128656551764044) (lf 18143888187405) (lf 18143888187405)) (node (lf 136902151184565) (lf 7527136373262611120182) (lf 136902151184565) (lf 136902151184565)) (node (lf 2023623) (lf 1103492970386636836) (lf 2023623) (lf 2023623)) (node (lf 3162395) (lf 7453376395475658784780) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 7305703369191469744150) (lf 2483134469)) (node (lf 10773348927598900822020) (lf 98966247473176) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747289283) (lf 9150539935839179931724) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003074083391570215076) (lf 1103512764146368586) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 385035) (lf 774704906874748956) (lf 7305793446681575456800) (lf 385035)) (node (lf 8633913991695749628042) (lf 981884784794320924) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8043708269824413548682) (lf 1103469878763061256) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411994831) (lf 7674566185375712411656) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10256632912558071889926) (lf 1035927978913873974) (lf 1071967774337515594) (lf 10256632912558071889926)) (node (lf 132504104607889) (lf 125355869110316) (lf 132504104607889) (lf 132504104607889)) (node (lf 62127843385361) (lf 134702523662358) (lf 62127843385361) (lf 62127843385361)) (node (lf 17249018097) (lf 882782497342128140) (lf 17249018097) (lf 17249018097))) (node (node (lf 2080595991) (lf 1117009263874179083) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 954875283671515212) (lf 1564735) (lf 1564735)) (node (lf 15101239449) (lf 114360350015526) (lf 15101239449) (lf 15101239449)) (node (lf 3162407) (lf 738678302235164692) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122439) (lf 3457393) (lf 8191246163922941165590) (lf 1122439)) (node (lf 125906229436549) (lf 8412616101106624823320) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172896167501956) (lf 1053965472334872660) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504023753) (lf 7305541231908302716936) (lf 15504023753) (lf 15504023753))) (node (node (lf 1433759) (lf 1080949679992307723) (lf 7453376408669798318116) (lf 1433759)) (node (lf 792728653582860428) (lf 9150503880653881835548) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082829) (lf 1103512759717183496) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194321) (lf 7453232278088559411208) (lf 16175194321) (lf 16175194321))) (node (node (lf 1261025489527685128) (lf 1523719) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 169328347742228) (lf 7822284277342989189172) (lf 169328347742228) (lf 169328347742228)) (node (lf 132506252353737) (lf 96767358402586) (lf 132506252353737) (lf 132506252353737)) (node (lf 3350935) (lf 7453178237092054122508) (lf 3350935) (lf 3350935))) (node (node (lf 35736342749213) (lf 1117015861950873696) (lf 35736342749213) (lf 35736342749213)) (node (lf 864796144299262110) (lf 128658162794596) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1826911) (lf 134702523875376) (lf 1826911) (lf 1826911)) (node (lf 3244337) (lf 1071947978161569812) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286731) (lf 3227975) (lf 999906875724562452) (lf 286731)) (node (lf 123705863938193) (lf 1917063) (lf 123705863938193) (lf 123705863938193)) (node (lf 1153027620231119008) (lf 1053967670015983680) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 17248821471) (lf 134704134553680) (lf 17248821471) (lf 17248821471))) (node (node (lf 614411) (lf 123154362793995) (lf 8191210137324945391642) (lf 614411)) (node (lf 1450151) (lf 1053965468308340760) (lf 1450151) (lf 1450151)) (node (lf 1477224663142137864) (lf 15705309280) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 130307900334283) (lf 6051207670890045292552) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 11879456905) (lf 1080958477629521964) (lf 1071957877793341482) (lf 11879456905)) (node (lf 16040452267) (lf 9150395803058917769260) (lf 16040452267) (lf 16040452267)) (node (lf 7449731147) (lf 1103512759985618956) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 891813890416492552) (lf 1859795) (lf 1859795))) (node (node (lf 120407194820755) (lf 128656282812427) (lf 120407194820755) (lf 120407194820755)) (node (lf 9076653869361651925142) (lf 1080983769416859700) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 22817710100) (lf 114359947362336) (lf 22817710100) (lf 22817710100)) (node (lf 3326223) (lf 7453250294686092181516) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335435) (lf 3178833) (lf 7674566193072293806102) (lf 1335435)) (node (lf 12013838499) (lf 7084324427007554584600) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 9150593976835685220424) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442787) (lf 1103496271069052996) (lf 15772442787) (lf 15772442787))) (node (node (lf 95118293049477) (lf 954846689523597323) (lf 7674593220167616217120) (lf 95118293049477)) (node (lf 102816082665643) (lf 94568469331996) (lf 102816082665643) (lf 102816082665643)) (node (lf 12175202411205714526218) (lf 16443064362) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16175177933) (lf 7453178234893030866952) (lf 16175177933) (lf 16175177933))) (node (node (lf 46732801122323) (lf 1026919680147488820) (lf 909831590682116158) (lf 46732801122323)) (node (lf 12953460911) (lf 981901278542725164) (lf 12953460911) (lf 12953460911)) (node (lf 44535523156041) (lf 13959299092) (lf 44535523156041) (lf 44535523156041)) (node (lf 3080313) (lf 8191246156226359771144) (lf 3080313) (lf 3080313))) (node (node (lf 1279039888305586188) (lf 13690830859) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 16711688377) (lf 8265096208204882935862) (lf 16711688377) (lf 16711688377)) (node (lf 1843413) (lf 1103503965503078436) (lf 1843413) (lf 1843413)) (node (lf 3293467) (lf 747680004065902612) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 891813891356016662) (lf 4630814725)) (node (lf 99517413499043) (lf 954865385785163800) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840344261) (lf 8412724216084984234060) (lf 125907840344261) (lf 125907840344261)) (node (lf 196819964190758) (lf 1103512765488545886) (lf 196819964190758) (lf 196819964190758))) (node (node (lf 81605370723245044590002182) (lf 102265051471900) (lf 7674737335355692335136) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 954865386053599260) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058124478159274122) (lf 1103475376321282056) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855513644349823500462) (lf 6493992579054663139336) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10268893331) (lf 109963646132296) (lf 7674737351848366751806) (lf 10268893331)) (node (lf 12148170915) (lf 136350985551916) (lf 12148170915) (lf 12148170915)) (node (lf 101553901350691461298487312) (lf 1103492969447112726) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17248952513) (lf 6272568601973985820684) (lf 17248952513) (lf 17248952513))) (node (node (lf 6375596055) (lf 125358956118027) (lf 6375596055) (lf 6375596055)) (node (lf 1432179870104141854) (lf 1008922877246570580) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 15101141145) (lf 1103478677137915946) (lf 15101141145) (lf 15101141145)) (node (lf 3309863) (lf 882793492458504212) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3408249) (lf 6125039693076896153626) (lf 1122313)) (node (lf 56628540203047) (lf 7822338305145354944536) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027628456416746422278) (lf 9150611997831264501844) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2040039) (lf 8781280757807751200776) (lf 2040039) (lf 2040039))) (node (node (lf 1187857) (lf 810742494416699403) (lf 891813892429758502) (lf 1187857)) (node (lf 1062946280693858444) (lf 8486457122796149047324) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306155323589) (lf 84671790792716) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507191877809) (lf 6494019600652427411464) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10268893321) (lf 1008911878707740736) (lf 10268893321) (lf 10268893321)) (node (lf 134152768102564) (lf 9150449850652492824628) (lf 134152768102564) (lf 134152768102564)) (node (lf 8265082710607389065360) (lf 1103492969715548186) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3547567) (lf 6272613637970259607564) (lf 3547567) (lf 3547567))) (node (node (lf 53328528744465) (lf 128658162089995) (lf 53328528744465) (lf 53328528744465)) (node (lf 35738356162593) (lf 16107651184) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321435) (lf 1103489672657010736) (lf 15101321435) (lf 15101321435)) (node (lf 3424565) (lf 101166881308692) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548899) (lf 3457353) (lf 1071965570347876372) (lf 548899)) (node (lf 123708011454609) (lf 16644104312) (lf 123708011454609) (lf 123708011454609)) (node (lf 4765294659) (lf 136352327729216) (lf 4765294659) (lf 4765294659)) (node (lf 17248821457) (lf 134706147819630) (lf 17248821457) (lf 17248821457))) (node (node (lf 1663115) (lf 1105931) (lf 6125057710773940551712) (lf 1663115)) (node (lf 11879620745) (lf 1053967667331629080) (lf 11879620745) (lf 11879620745)) (node (lf 14027399367) (lf 1080992568731107428) (lf 14027399367) (lf 14027399367)) (node (lf 131407411765419) (lf 7231799291609604079624) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14027202705) (lf 11543085063) (lf 882806693846089776) (lf 14027202705)) (node (lf 8781505959783715651750) (lf 119859251085356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448523) (lf 134701180551188) (lf 14027448523) (lf 14027448523)) (node (lf 2040053) (lf 1071957875511640072) (lf 2040053) (lf 2040053))) (node (node (lf 8043492070650799079562) (lf 13422878792) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115288719541) (lf 1053967669210677300) (lf 106115288719541) (lf 106115288719541)) (node (lf 14295916741) (lf 1103475378200330276) (lf 14295916741) (lf 14295916741)) (node (lf 3293461) (lf 7305703363693911605260) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597603) (lf 3391829) (lf 828753600967917590) (lf 1597603)) (node (lf 15235113123) (lf 9150359763266782461976) (lf 15235113123) (lf 15235113123)) (node (lf 46734412161093) (lf 15705112648) (lf 46734412161093) (lf 46734412161093)) (node (lf 23891583012) (lf 1103492972668338246) (lf 23891583012) (lf 23891583012))) (node (node (lf 6346382602072256233604) (lf 1026904286984699928) (lf 7305703374689027883040) (lf 6346382602072256233604)) (node (lf 129205167038635) (lf 8264952078723155656732) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410416455883) (lf 16443375696) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906480301) (lf 6051252706886319079432) (lf 15906480301) (lf 15906480301))) (node (node (lf 46732801187861) (lf 1116991672695062580) (lf 936856486981271620) (lf 46732801187861)) (node (lf 11879686289) (lf 116559775957036) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192783) (lf 1103469879702585366) (lf 62128917192783) (lf 62128917192783)) (node (lf 2105593) (lf 8191291192222633558024) (lf 2105593) (lf 2105593))) (node (node (lf 87971467575436) (lf 1026937272333533268) (lf 87971467575436) (lf 87971467575436)) (node (lf 105015911276699) (lf 900825491073204288) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843401) (lf 1103478676869480486) (lf 1843401) (lf 1843401)) (node (lf 3490077) (lf 891795194289242132) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074117765) (lf 3457381) (lf 7305766419586253045782) (lf 11074117765)) (node (lf 11611185285) (lf 7822284261949826400280) (lf 11611185285) (lf 11611185285)) (node (lf 117111747289221) (lf 125358016593996) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 5903588682303826657288) (lf 16577847527) (lf 16577847527))) (node (node (lf 1433745) (lf 954848891969896476) (lf 7305658340891777351716) (lf 1433745)) (node (lf 1351104630041640972) (lf 8412580074508629049372) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 42336231399437) (lf 1103486371437723656) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 7453223270889304653832) (lf 1974385) (lf 1974385))) (node (node (lf 12282224791) (lf 116560715481099) (lf 8781560015069509140550) (lf 12282224791)) (node (lf 12282388627) (lf 8855256909476329340980) (lf 12282388627) (lf 12282388627)) (node (lf 132505178595533) (lf 1103512760656707606) (lf 132505178595533) (lf 132505178595533)) (node (lf 3187075) (lf 7453160222693544607756) (lf 3187075) (lf 3187075))) (node (node (lf 12819112095) (lf 1785863) (lf 12819112095) (lf 12819112095)) (node (lf 106115691405471) (lf 123159933567072) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610245066907) (lf 1103486373719425066) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244331) (lf 792723697592205332) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740205138888510980100) (lf 3506553) (lf 6272631660065350516762) (lf 9740205138888510980100)) (node (lf 88859811120685952352403462) (lf 1053954473191899160) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893181639) (lf 131955623329876) (lf 13893181639) (lf 13893181639)) (node (lf 1974501) (lf 738665108095533064) (lf 1974501) (lf 1974501))) (node (node (lf 5435957261) (lf 918828887084204043) (lf 7305793449980110340134) (lf 5435957261)) (node (lf 4228259887) (lf 116558702215196) (lf 4228259887) (lf 4228259887)) (node (lf 1062963875027697860) (lf 1103475376589717516) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17248952529) (lf 7453250292487068925960) (lf 17248952529) (lf 17248952529))) (node (node (lf 828750302635278472) (lf 12886007872) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 170428463505446) (lf 981896881033019444) (lf 170428463505446) (lf 170428463505446)) (node (lf 8855446076609772716176) (lf 130852219371546) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3260681) (lf 7305631306099873546252) (lf 3260681) (lf 3260681))) (node (node (lf 87046201075363972919820304) (lf 1080989264223535204) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 175926222913568) (lf 1053954475876253760) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321375) (lf 111062486171696) (lf 15101321375) (lf 15101321375)) (node (lf 3359031) (lf 936845484885409812) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 7010456384819777716246) (lf 1204357)) (node (lf 8265006124671624773776) (lf 837755302798655512) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13624713411) (lf 112163608428616) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564843680) (lf 1103492972131467326) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 80999653353768227677749252) (lf 810731504870522904) (lf 7010501426313609642016) (lf 80999653353768227677749252)) (node (lf 1351817) (lf 136349643374616) (lf 1351817) (lf 1351817)) (node (lf 14027399365) (lf 136354743648356) (lf 14027399365) (lf 14027399365)) (node (lf 1071986469458493610) (lf 8191029983444245594120) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1812127763) (lf 900818886352863243) (lf 7305766433879904206896) (lf 1812127763)) (node (lf 35737416605713) (lf 981890283426283564) (lf 35737416605713) (lf 35737416605713)) (node (lf 13893198023) (lf 16443179028) (lf 13893198023) (lf 13893198023)) (node (lf 16712130791) (lf 7674701293364533772296) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 119860458258443) (lf 1286173) (lf 1286173)) (node (lf 136902151184567) (lf 9150666023434607001652) (lf 136902151184567) (lf 136902151184567)) (node (lf 1728663) (lf 1103486373316771876) (lf 1728663) (lf 1728663)) (node (lf 3277079) (lf 909828289194442764) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409359877) (lf 3539285) (lf 828755799991205910) (lf 1409359877)) (node (lf 55528894341157) (lf 8412526029114077249560) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505150469) (lf 8265096220299510841420) (lf 55530505150469) (lf 55530505150469)) (node (lf 15369789605) (lf 1103512763877933126) (lf 15369789605) (lf 15369789605))) (node (node (lf 7527046286980775231620) (lf 1080947482513244184) (lf 909828290536620064) (lf 7527046286980775231620)) (node (lf 6862972516324592599178) (lf 9150395794262824747036) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129207314784459) (lf 134699301371912) (lf 129207314784459) (lf 129207314784459)) (node (lf 13503521126143398363182) (lf 7010483398720960593928) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 30238247673875) (lf 12080734260) (lf 936857586492899398) (lf 30238247673875)) (node (lf 132503030833297) (lf 1053965469650518060) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750395921) (lf 1103475377260806166) (lf 53331750395921) (lf 53331750395921)) (node (lf 2105589) (lf 720652908340871180) (lf 2105589) (lf 2105589))) (node (node (lf 2214846491) (lf 128657088667732) (lf 2214846491) (lf 2214846491)) (node (lf 104466155454618) (lf 128655746875456) (lf 104466155454618) (lf 104466155454618)) (node (lf 1646745) (lf 1103489671985922086) (lf 1646745) (lf 1646745)) (node (lf 3277089) (lf 101165404733460) (lf 3277089) (lf 3277089)))) (node (node (node (lf 73735) (lf 3457383) (lf 7674728322658879438870) (lf 73735)) (node (lf 15369281669) (lf 105563317338136) (lf 15369281669) (lf 15369281669)) (node (lf 7822338331541218279556) (lf 136353133035596) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805726941383) (lf 6493884492663606050824) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695883) (lf 1026906486007955484) (lf 882806693040783396) (lf 1695883)) (node (lf 130303739125901) (lf 1053952274437046300) (lf 130303739125901) (lf 130303739125901)) (node (lf 1495237412451287052) (lf 108860778528776) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 202317723467824) (lf 828753600028393480) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 13745439023113) (lf 126456320548966) (lf 13745439023113) (lf 13745439023113)) (node (lf 1482805) (lf 954865387664212020) (lf 1482805) (lf 1482805)) (node (lf 114912724066449) (lf 1103473178505953306) (lf 114912724066449) (lf 114912724066449)) (node (lf 3260675) (lf 6272586616372495335436) (lf 3260675) (lf 3260675))) (node (node (lf 14966579355) (lf 1026943867054456843) (lf 14966579355) (lf 14966579355)) (node (lf 105015911309471) (lf 1786042) (lf 105015911309471) (lf 105015911309471)) (node (lf 122060489244826) (lf 114360618450986) (lf 122060489244826) (lf 122060489244826)) (node (lf 3506477) (lf 101166210138132) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10268844169) (lf 3416479) (lf 7453250302382673575962) (lf 10268844169)) (node (lf 12282355879) (lf 8412670144302153367576) (lf 12282355879) (lf 12282355879)) (node (lf 8486430125394151096454) (lf 15302606948) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712081609) (lf 882780298318872584) (lf 16712081609) (lf 16712081609))) (node (node (lf 3288604689) (lf 119858310512651) (lf 7674737338654227218470) (lf 3288604689)) (node (lf 4228243495) (lf 9150593952646429409308) (lf 4228243495) (lf 4228243495)) (node (lf 1062963875027648652) (lf 12349177868) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9445818464107209818288) (lf 7010555456314998652936) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1270031589404983306) (lf 954873077803057163) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 101717107957911) (lf 981901279079596084) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916691) (lf 96767761055776) (lf 14295916691) (lf 14295916691)) (node (lf 3195149) (lf 7305649320498383061004) (lf 3195149) (lf 3195149))) (node (node (lf 106113677910173) (lf 15301640203) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197744817) (lf 8855392024062220468288) (lf 141300197744817) (lf 141300197744817)) (node (lf 1843297) (lf 130853695766576) (lf 1843297) (lf 1843297)) (node (lf 3309887) (lf 111063023042580) (lf 3309887) (lf 3309887)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 936853181466918932) (lf 286725)) (node (lf 106113677893785) (lf 131957099913328) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197630113) (lf 1053965470992695360) (lf 141300197630113) (lf 141300197630113)) (node (lf 1585320401457250336) (lf 13289062470) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 106507) (lf 109960223064075) (lf 909828290133966874) (lf 106507)) (node (lf 1368229) (lf 128657491427352) (lf 1368229) (lf 1368229)) (node (lf 44535120437257) (lf 16644784248) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407546245347) (lf 1071931485487005704) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 11879456909) (lf 128654403534855) (lf 891813892698193962) (lf 11879456909)) (node (lf 16040468655) (lf 136349911810076) (lf 16040468655) (lf 16040468655)) (node (lf 7449747535) (lf 111060070252556) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 8781442887394336833544) (lf 2023651) (lf 2023651))) (node (node (lf 120407060603027) (lf 1035937874518523976) (lf 120407060603027) (lf 120407060603027)) (node (lf 100617327796375) (lf 8855392017465150701620) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698569875) (lf 108862389141536) (lf 14698569875) (lf 14698569875)) (node (lf 3244303) (lf 828755799320117260) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335431) (lf 3457357) (lf 828750302432985110) (lf 1335431)) (node (lf 2885984291) (lf 9150287705672744402968) (lf 2885984291) (lf 2885984291)) (node (lf 15235342531) (lf 1117012567778066504) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 130854635290686) (lf 15504007363) (lf 15504007363))) (node (node (lf 95118293082253) (lf 900803497418096664) (lf 828753601639006240) (lf 95118293082253)) (node (lf 1400875) (lf 8264916049926136627228) (lf 1400875) (lf 1400875)) (node (lf 14027399305) (lf 2007060) (lf 14027399305) (lf 14027399305)) (node (lf 15906726093) (lf 828747002958528520) (lf 15906726093) (lf 15906726093))) (node (node (lf 14161240211) (lf 954862086377865268) (lf 7674737344151785357360) (lf 14161240211)) (node (lf 11879702701) (lf 109962706092076) (lf 11879702701) (lf 11879702701)) (node (lf 16040845519) (lf 13288128532) (lf 16040845519) (lf 16040845519)) (node (lf 2023607) (lf 8191237149027105013768) (lf 2023607) (lf 2023607))) (node (node (lf 1279039888305635348) (lf 128656551280651) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12416622745) (lf 7822284278442500816950) (lf 12416622745) (lf 12416622745)) (node (lf 1630359) (lf 111061680865316) (lf 1630359) (lf 1630359)) (node (lf 3195163) (lf 7674737324360576057356) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630618117) (lf 3342687) (lf 7674638250666331865110) (lf 4630618117)) (node (lf 11611185315) (lf 7084369463003828371480) (lf 11611185315) (lf 11611185315)) (node (lf 125907840311491) (lf 116561923440716) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 1103503968455868496) (lf 1892455) (lf 1892455))) (node (node (lf 385055) (lf 774704900767711243) (lf 7674728328156437577760) (lf 385055)) (node (lf 1417261) (lf 8412535038512355262492) (lf 1417261) (lf 1417261)) (node (lf 8634004080183119200394) (lf 87970057289736) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411994799) (lf 8191075019440519381000) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10256632915856673923078) (lf 1080963975187660854) (lf 999913478834339920) (lf 10256632915856673923078)) (node (lf 8855301943827497320592) (lf 15704883244) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62128917192721) (lf 1103489670912180246) (lf 62128917192721) (lf 62128917192721)) (node (lf 17249018081) (lf 891789696731086860) (lf 17249018081) (lf 17249018081))) (node (node (lf 4228112411) (lf 14227767303) (lf 4228112411) (lf 4228112411)) (node (lf 35738356211759) (lf 119860459159628) (lf 35738356211759) (lf 35738356211759)) (node (lf 14295834777) (lf 1103503965637296166) (lf 14295834777) (lf 14295834777)) (node (lf 3211559) (lf 747685501624123412) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1237127) (lf 3482023) (lf 7674755344256643710998) (lf 1237127)) (node (lf 8412526040113556504708) (lf 1053952274168610840) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 8855446078252865290324) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 7453115184498247565320) (lf 1892581) (lf 1892581))) (node (node (lf 1695903) (lf 1116978478555529244) (lf 7674737337554715590692) (lf 1695903)) (node (lf 1062946280693907620) (lf 112160655638556) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130305886871749) (lf 9395404812) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194289) (lf 7674593206973476683784) (lf 16175194289) (lf 16175194289))) (node (node (lf 1261025489527668744) (lf 1523723) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1098979476296319140) (lf 8265006135112823734324) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709085524113) (lf 134702523695130) (lf 123709085524113) (lf 123709085524113)) (node (lf 3449251) (lf 7674539165976971395084) (lf 3449251) (lf 3449251))) (node (node (lf 35736342732825) (lf 15033491552) (lf 35736342732825) (lf 35736342732825)) (node (lf 864796144030826654) (lf 15302344804) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1576312652513787934) (lf 12349472816) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3260721) (lf 101166478606356) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548875) (lf 3260743) (lf 909835981346619412) (lf 548875)) (node (lf 123708011454621) (lf 1916939) (lf 123708011454621) (lf 123708011454621)) (node (lf 1153027620231053472) (lf 9150611986836148224064) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15101321377) (lf 13960151120) (lf 15101321377) (lf 15101321377))) (node (node (lf 1155211) (lf 125353386082315) (lf 7305793443383040573466) (lf 1155211)) (node (lf 1515687) (lf 8855446045267516456984) (lf 1515687) (lf 1515687)) (node (lf 114912455614661) (lf 9150666047623862812768) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307900137643) (lf 6124994647185017716744) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14026940553) (lf 1080958476085461003) (lf 7453376411968333201450) (lf 14026940553)) (node (lf 12819226791) (lf 98967589650476) (lf 12819226791) (lf 12819226791)) (node (lf 6375989319) (lf 134700240912404) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 909828288926007304) (lf 1859763) (lf 1859763))) (node (node (lf 120409073901723) (lf 1080973870792310856) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076626847213796245654) (lf 14631206964) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 186922681532436) (lf 1103503965234642976) (lf 186922681532436) (lf 186922681532436)) (node (lf 3178773) (lf 7674611223571009454092) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3211601) (lf 828752501456273430) (lf 1597579)) (node (lf 15235063971) (lf 7822194189957278826520) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 123158724870216) (lf 1613893) (lf 1613893)) (node (lf 8634112179769926238370) (lf 114362363281476) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 112710479093893) (lf 954846693215076376) (lf 7453250305681208459296) (lf 112710479093893)) (node (lf 129204361732267) (lf 6715425576528734748700) (lf 129204361732267) (lf 129204361732267)) (node (lf 1486229663507824650) (lf 16443113520) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 16175177901) (lf 7674539163777948139528) (lf 16175177901) (lf 16175177901))) (node (node (lf 29139004497941) (lf 1026919677798285323) (lf 936853188446388286) (lf 29139004497941)) (node (lf 16174686383) (lf 8265096202707324796972) (lf 16174686383) (lf 16174686383)) (node (lf 53331750412365) (lf 134705073340436) (lf 53331750412365) (lf 53331750412365)) (node (lf 3080313) (lf 7674755336560062316552) (lf 3080313) (lf 3080313))) (node (node (lf 88521223397517) (lf 119860995194891) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711622809) (lf 8412670160794827784246) (lf 16711622809) (lf 16711622809)) (node (lf 1745097) (lf 1103512761596231716) (lf 1745097) (lf 1745097)) (node (lf 3391773) (lf 792716001010696212) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 909828289865531414) (lf 9463472261)) (node (lf 125905692565667) (lf 119859250921496) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713432342661) (lf 1053965471798001740) (lf 112713432342661) (lf 112713432342661)) (node (lf 196819494158374) (lf 630578715964833800) (lf 196819494158374) (lf 196819494158374))) (node (node (lf 1187979) (lf 102265050595339) (lf 8191246169420499304480) (lf 1187979)) (node (lf 26941055082509) (lf 119859250954268) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 1103478674856214536) (lf 1679437) (lf 1679437)) (node (lf 1080995317913600174) (lf 828752500516749320) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10671562903) (lf 112162669387852) (lf 8191246189211708604484) (lf 10671562903)) (node (lf 12148170899) (lf 7084369478396991160372) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461298454544) (lf 1103496267982045206) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17248821441) (lf 828744804203675660) (lf 17248821441) (lf 17248821441))) (node (node (lf 6375858207) (lf 126458468032614) (lf 6375858207) (lf 6375858207)) (node (lf 1432179319744348190) (lf 128657089052756) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 16711950489) (lf 96768432144426) (lf 16711950489) (lf 16711950489)) (node (lf 3326247) (lf 891800691847462932) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40133852274697) (lf 3424633) (lf 828750302701420570) (lf 40133852274697)) (node (lf 10846928735012479320070) (lf 981896879153971224) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217785703672605851654) (lf 125358553464916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892553) (lf 675614712372822024) (lf 1892553) (lf 1892553))) (node (node (lf 1140957193) (lf 102266124468235) (lf 909828290939273254) (lf 1140957193)) (node (lf 1433647) (lf 1053958871506911260) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 1103469879031496716) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177937) (lf 828755799051681800) (lf 16175177937) (lf 16175177937))) (node (node (lf 12416393367) (lf 1026926277485690944) (lf 12416393367) (lf 12416393367)) (node (lf 1499191) (lf 105565196386356) (lf 1499191) (lf 1499191)) (node (lf 8855378520966094717072) (lf 111061009776666) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3178761) (lf 6493974566855176880140) (lf 3178761) (lf 3178761))) (node (node (lf 53330676293657) (lf 128658162409572) (lf 53330676293657) (lf 53330676293657)) (node (lf 175926223028272) (lf 16644522104) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195727) (lf 1103490772168654896) (lf 123710025195727) (lf 123710025195727)) (node (lf 3473717) (lf 882802288551657492) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490121) (lf 999913472794427412) (lf 77978150488493595035746308)) (node (lf 7084274890716363292816) (lf 16643981323) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 5033730115) (lf 7822338331533634011208) (lf 5033730115) (lf 5033730115)) (node (lf 15101206689) (lf 15973417070) (lf 15101206689) (lf 15101206689))) (node (node (lf 1155085) (lf 702645113813434392) (lf 6272631663363885400096) (lf 1155085)) (node (lf 1450149) (lf 125354526933016) (lf 1450149) (lf 1450149)) (node (lf 14027399367) (lf 15705342052) (lf 14027399367) (lf 14027399367)) (node (lf 129207851638955) (lf 7305586267904576503816) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7674638256168252833928) (lf 11543085067) (lf 891813893100847152) (lf 7674638256168252833928)) (node (lf 1450033) (lf 128655344107564) (lf 1450033) (lf 1450033)) (node (lf 14027448519) (lf 134701314785300) (lf 14027448519) (lf 14027448519)) (node (lf 2007269) (lf 7231979435594699227144) (lf 2007269) (lf 2007269))) (node (node (lf 8043618172539944263818) (lf 13422911560) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416639157) (lf 125356405981236) (lf 12416639157) (lf 12416639157)) (node (lf 134154714497220) (lf 1103478676735262756) (lf 134154714497220) (lf 134154714497220)) (node (lf 3162391) (lf 7674638245168773726220) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 7231871356900223533078) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 94568200896536) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505183301) (lf 9150666034429723279432) (lf 55530505183301) (lf 55530505183301)) (node (lf 195719848296484) (lf 1103496271203270726) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 7526974222789667537028) (lf 1026904284635267083) (lf 7674638256163890004000) (lf 7526974222789667537028)) (node (lf 102816082649251) (lf 8412526031313100505116) (lf 102816082649251) (lf 102816082649251)) (node (lf 129206509478091) (lf 16443490398) (lf 129206509478091) (lf 129206509478091)) (node (lf 1957999) (lf 6125039683181291503624) (lf 1957999) (lf 1957999))) (node (node (lf 83418980732527781374738436) (lf 1116991672963498036) (lf 999906881764573252) (lf 83418980732527781374738436)) (node (lf 16174686381) (lf 1008926174841929772) (lf 16174686381) (lf 16174686381)) (node (lf 53331750395977) (lf 1103472078725873686) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249018041) (lf 8781587002582412951560) (lf 17249018041) (lf 17249018041))) (node (node (lf 10537353356) (lf 1026937269984591883) (lf 10537353356) (lf 10537353356)) (node (lf 105015911211163) (lf 954868686601748544) (lf 105015911211163) (lf 105015911211163)) (node (lf 2040033) (lf 96768163708966) (lf 2040033) (lf 2040033)) (node (lf 3178785) (lf 936831191234035732) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221601413) (lf 3506533) (lf 8191210135125922136086) (lf 13221601413)) (node (lf 15369347237) (lf 8412580072309605793816) (lf 15369347237) (lf 15369347237)) (node (lf 125907840311429) (lf 15705145420) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911047) (lf 6051162634893771505672) (lf 16040911047) (lf 16040911047))) (node (node (lf 1695889) (lf 954848888546885643) (lf 7453250307880231714852) (lf 1695889)) (node (lf 97318390292645) (lf 1053947876390469660) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 1103489669972656136) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856716849) (lf 7674584199774221926408) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6715326495144419672198) (lf 14631256071) (lf 8781587038866296668234) (lf 6715326495144419672198)) (node (lf 12550824099) (lf 100067638165556) (lf 12550824099) (lf 12550824099)) (node (lf 123709085573321) (lf 130851950936086) (lf 123709085573321) (lf 123709085573321)) (node (lf 3195139) (lf 7674521151578461880332) (lf 3195139) (lf 3195139))) (node (node (lf 14966595743) (lf 1785867) (lf 14966595743) (lf 14966595743)) (node (lf 106115691372719) (lf 15705260218) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245001371) (lf 104465013653546) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309867) (lf 891802890870751252) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740205143286557491204) (lf 3539321) (lf 828753601236353050) (lf 9740205143286557491204)) (node (lf 11745419427) (lf 8855355973274968883224) (lf 11745419427) (lf 11745419427)) (node (lf 13893165251) (lf 136353669906516) (lf 13893165251) (lf 13893165251)) (node (lf 16711983305) (lf 747672307484491784) (lf 16711983305) (lf 16711983305))) (node (node (lf 2214731785) (lf 954857688062918700) (lf 7674728331454972461094) (lf 2214731785)) (node (lf 7449485359) (lf 14631010332) (lf 7449485359) (lf 7449485359)) (node (lf 936861435992506508) (lf 93467883945996) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17248952497) (lf 7674611221371986198536) (lf 17248952497) (lf 17248952497))) (node (node (lf 1269787) (lf 12885426187) (lf 1269787) (lf 1269787)) (node (lf 170428463505430) (lf 8855355988668131672116) (lf 170428463505430) (lf 170428463505430)) (node (lf 1745107) (lf 1103472079396962336) (lf 1745107) (lf 1745107)) (node (lf 3293449) (lf 7453205258689818394636) (lf 3293449) (lf 3293449))) (node (node (lf 87046201075363972919787536) (lf 1117018060974129252) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691389089) (lf 112163071557696) (lf 106115691389089) (lf 106115691389089)) (node (lf 14967070927) (lf 1103496269726875696) (lf 14967070927) (lf 14967070927)) (node (lf 3424567) (lf 104465953177620) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 7305604289999667413014) (lf 1335429)) (node (lf 8265006124671624741008) (lf 7822122132363240767512) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14161584323) (lf 1053958874459701320) (lf 14161584323) (lf 14161584323)) (node (lf 15772459235) (lf 111063425695806) (lf 15772459235) (lf 15772459235))) (node (node (lf 81000833945388945089052676) (lf 810731505138958360) (lf 7231862355198526914592) (lf 81000833945388945089052676)) (node (lf 1515697) (lf 6641602571436743295004) (lf 1515697) (lf 1515697)) (node (lf 1646789) (lf 16108044400) (lf 1646789) (lf 1646789)) (node (lf 1062978719843958954) (lf 8781325793804024987656) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10403111059) (lf 918833289090400308) (lf 7305793455477668479024) (lf 10403111059)) (node (lf 62126769446957) (lf 8265006130714777223212) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972619) (lf 1507348) (lf 14966972619) (lf 14966972619)) (node (lf 2040055) (lf 8191210127429340741640) (lf 2040055) (lf 2040055))) (node (node (lf 18143888236565) (lf 1008918475777507404) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416639129) (lf 131953475846196) (lf 12416639129) (lf 12416639129)) (node (lf 1827015) (lf 104464611000356) (lf 1827015) (lf 1827015)) (node (lf 3293463) (lf 936849886958714892) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483101701) (lf 3162463) (lf 7453250300183650320406) (lf 2483101701)) (node (lf 55528894275589) (lf 8486313005409049673752) (lf 55528894275589) (lf 55528894275589)) (node (lf 55531042021381) (lf 8486457149184428113996) (lf 55531042021381) (lf 55531042021381)) (node (lf 125909316706469) (lf 1103496271471706186) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 139275) (lf 1116976279532273688) (lf 936849888300892192) (lf 139275)) (node (lf 8633859947400709554314) (lf 98966515908636) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120410416439491) (lf 9126969352) (lf 120410416439491) (lf 120410416439491)) (node (lf 132507192090855) (lf 7231844327605877866504) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 30238650343447) (lf 900819990092513334) (lf 999907981276201030) (lf 30238650343447)) (node (lf 12953460881) (lf 9150593961442522431532) (lf 12953460881) (lf 12953460881)) (node (lf 62127843418129) (lf 93468555034646) (lf 62127843418129) (lf 62127843418129)) (node (lf 2105581) (lf 747674506507747340) (lf 2105581) (lf 2105581))) (node (node (lf 2214846487) (lf 1080980467862077524) (lf 2214846487) (lf 2214846487)) (node (lf 104466155389082) (lf 12886425664) (lf 104466155389082) (lf 104466155389082)) (node (lf 2039961) (lf 1103490771497566246) (lf 2039961) (lf 2039961)) (node (lf 3195173) (lf 882790193923571732) (lf 3195173) (lf 3195173)))) (node (node (node (lf 188423) (lf 3162479) (lf 8191237156723686408214) (lf 188423)) (node (lf 99517413499013) (lf 7527172385566955733016) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 128657491918932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143297191) (lf 828739306377019400) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302663) (lf 1026906483658555403) (lf 891813892295540772) (lf 1302663)) (node (lf 97318390243469) (lf 109961632350236) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495239061920055308) (lf 1103492968507588616) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16175194349) (lf 7010510420318724866056) (lf 16175194349) (lf 16175194349))) (node (node (lf 18143619768329) (lf 15704997899) (lf 18143619768329) (lf 18143619768329)) (node (lf 20669964324) (lf 119859251150900) (lf 20669964324) (lf 20669964324)) (node (lf 132506252353741) (lf 1103475377529241626) (lf 132506252353741) (lf 132506252353741)) (node (lf 3293443) (lf 828747003226963980) (lf 3293443) (lf 3293443))) (node (node (lf 12819095703) (lf 128657893941344) (lf 12819095703) (lf 12819095703)) (node (lf 7084410014100092207262) (lf 128657894359136) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 122060489179290) (lf 1103503965905731626) (lf 122060489179290) (lf 122060489179290)) (node (lf 3522861) (lf 882796790993436692) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13490069641) (lf 3383707) (lf 7674611231267590848538) (lf 13490069641)) (node (lf 15503646887) (lf 8486457120597125791768) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 15436824678) (lf 1646665) (lf 1646665)) (node (lf 2040049) (lf 891787497707831304) (lf 2040049) (lf 2040049))) (node (node (lf 5436088337) (lf 1008900883591462956) (lf 8191246172719034187814) (lf 5436088337)) (node (lf 7449468967) (lf 123155772080156) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 1103489670241091596) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 7231916385199915925512) (lf 2023669) (lf 2023669))) (node (node (lf 87421711769747) (lf 119860190306376) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015777091735) (lf 8265096207105371308084) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794259) (lf 134702523744288) (lf 1794259) (lf 1794259)) (node (lf 3244301) (lf 7231871351402665394188) (lf 3244301) (lf 3244301))) (node (node (lf 123705863954589) (lf 15301959780) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197744801) (lf 116561118134336) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332689952801) (lf 134702926594110) (lf 53332689952801) (lf 53332689952801)) (node (lf 3350935) (lf 114361557975060) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 548869) (lf 3162439) (lf 891820483057057812) (lf 548869)) (node (lf 123705863938201) (lf 131957099724811) (lf 123705863938201) (lf 123705863938201)) (node (lf 869299194036617376) (lf 9150593972437638709312) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 193520556703776) (lf 134703731900490) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 221195) (lf 112159246352395) (lf 936849887898239002) (lf 221195)) (node (lf 12416589991) (lf 14630977560) (lf 12416589991) (lf 12416589991)) (node (lf 1477224663142154308) (lf 1053967672163467360) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 131407546245323) (lf 5682272789415183171592) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14026940557) (lf 128654404280364) (lf 909828291207708714) (lf 14026940557)) (node (lf 11745452199) (lf 7527082324569524437036) (lf 11745452199) (lf 11745452199)) (node (lf 5302214727) (lf 1103496267310956556) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 855785093397463048) (lf 2023635) (lf 2023635))) (node (node (lf 120409073885339) (lf 128656282812423) (lf 120409073885339) (lf 120409073885339)) (node (lf 7010591510958326464662) (lf 9150539922645040398388) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 1103492970118201376) (lf 1744981) (lf 1744981)) (node (lf 3260687) (lf 7010528436916257636364) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597575) (lf 3490125) (lf 7231844335302459260950) (lf 1597575)) (node (lf 2886000675) (lf 85772107743256) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 14631370824) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 1103490773510832196) (lf 15504007331) (lf 15504007331))) (node (node (lf 112710479126669) (lf 918817895927611416) (lf 7231871362397781671968) (lf 112710479126669)) (node (lf 10994466657705893576714) (lf 1053936881274028060) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1646729) (lf 16442982432) (lf 1646729) (lf 1646729)) (node (lf 15906726061) (lf 7231817306008113594376) (lf 15906726061) (lf 15906726061))) (node (node (lf 945853788618670227) (lf 119858848129076) (lf 8191246178216592326704) (lf 945853788618670227)) (node (lf 106114751783085) (lf 7822338316140471222316) (lf 106114751783085) (lf 106114751783085)) (node (lf 8781650092566125297862) (lf 134703730999316) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2039929) (lf 8781532959386884407304) (lf 2039929) (lf 2039929))) (node (node (lf 1279039888305635340) (lf 128656551796812) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 16711622837) (lf 8265006136212335362102) (lf 16711622837) (lf 16711622837)) (node (lf 2023575) (lf 1103496268921569316) (lf 2023575) (lf 2023575)) (node (lf 3244315) (lf 720658405899026452) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 855785094336987158) (lf 2483200005)) (node (lf 12148056227) (lf 8486322012608304431128) (lf 12148056227) (lf 12148056227)) (node (lf 125908377182403) (lf 128657491853388) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808136231) (lf 122059750096976) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647199) (lf 810733703893778460) (lf 8191237162221244547104) (lf 647199)) (node (lf 26941055131685) (lf 8486322014807327686684) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058124478226456714) (lf 1103472077786349576) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1080995317913796814) (lf 8781370829800298774536) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10256632915856606773254) (lf 1116992772206690358) (lf 7305793463174249873470) (lf 10256632915856606773254)) (node (lf 12282405043) (lf 9150666019036560490540) (lf 12282405043) (lf 12282405043)) (node (lf 101553310987325458780586000) (lf 1103490770423824406) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17249018049) (lf 909804095509004300) (lf 17249018049) (lf 17249018049))) (node (node (lf 6375596059) (lf 14227767307) (lf 6375596059) (lf 6375596059)) (node (lf 35738356211743) (lf 128656552181836) (lf 35738356211743) (lf 35738356211743)) (node (lf 16711852185) (lf 1103512761730449446) (lf 16711852185) (lf 16711852185)) (node (lf 3227943) (lf 792721498568917012) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1368199) (lf 3252619) (lf 8191291199919214952470) (lf 1368199)) (node (lf 30239724199971) (lf 8855337958876459368472) (lf 30239724199971) (lf 30239724199971)) (node (lf 56629748359235) (lf 123159530176596) (lf 56629748359235) (lf 56629748359235)) (node (lf 1974503) (lf 7674476113383164837896) (lf 1974503) (lf 1974503))) (node (node (lf 1695919) (lf 10469212171) (lf 7305703377987562766374) (lf 1695919)) (node (lf 1062946280693907596) (lf 8265096193911231774748) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 112713566560397) (lf 1103464381473275916) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303419363537) (lf 8191102041038283653128) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 101715631349911) (lf 1523851) (lf 101715631349911) (lf 101715631349911)) (node (lf 134152768102578) (lf 8412580087702768582708) (lf 134152768102578) (lf 134152768102578)) (node (lf 132506252353681) (lf 1103489671180615706) (lf 132506252353681) (lf 132506252353681)) (node (lf 3482023) (lf 6051252709085342334988) (lf 3482023) (lf 3482023))) (node (node (lf 53328528777241) (lf 15033171979) (lf 53328528777241) (lf 53328528777241)) (node (lf 860289795624386718) (lf 131957100331120) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1576312652513787934) (lf 1103486374122078256) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3309873) (lf 891806189405683732) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286739) (lf 3293511) (lf 936857579513495572) (lf 286739)) (node (lf 106113677861009) (lf 16107233392) (lf 106113677861009) (lf 106113677861009)) (node (lf 1153027619828400288) (lf 125357211287616) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 141302345490641) (lf 134705074077790) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1269899) (lf 126452897726475) (lf 7453376403172240179226) (lf 1269899)) (node (lf 1368201) (lf 9150593950447406153752) (lf 1368201) (lf 1368201)) (node (lf 13490512069) (lf 131956428636256) (lf 13490512069) (lf 13490512069)) (node (lf 131407411962059) (lf 6493929528659879837704) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879587985) (lf 1116987274648551468) (lf 7674737340853250474026) (lf 11879587985)) (node (lf 16040452263) (lf 8264961094718503436332) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 134700912082964) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 936849886690279432) (lf 1728691) (lf 1728691))) (node (node (lf 120409073868947) (lf 1080973869248479243) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076653869361651826838) (lf 1053965470187388980) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 186922681532436) (lf 1103512761327796256) (lf 186922681532436) (lf 186922681532436)) (node (lf 3195157) (lf 828759097855049740) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3244369) (lf 7305649325995941199894) (lf 1335443)) (node (lf 11476983971) (lf 8264916047727113371672) (lf 11476983971) (lf 11476983971)) (node (lf 55530505150531) (lf 9150611991234194735176) (lf 55530505150531) (lf 55530505150531)) (node (lf 1876069) (lf 1103503967650562116) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835717) (lf 119856969080856) (lf 828759099197227040) (lf 112711552835717)) (node (lf 102815948431523) (lf 7084360458003596869660) (lf 102815948431523) (lf 102815948431523)) (node (lf 1486230763019452426) (lf 2007224) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 15906676941) (lf 8191047997842755108872) (lf 15906676941) (lf 15906676941))) (node (node (lf 46731190542357) (lf 128654941151284) (lf 891820490707484740) (lf 46731190542357)) (node (lf 132504104607919) (lf 1053958872580653100) (lf 132504104607919) (lf 132504104607919)) (node (lf 53331750412361) (lf 14898937876) (lf 53331750412361) (lf 53331750412361)) (node (lf 3080313) (lf 8191264170624869285896) (lf 3080313) (lf 3080313))) (node (node (lf 87971467575436) (lf 1008922873824018516) (lf 87971467575436) (lf 87971467575436)) (node (lf 9150449853405433594008) (lf 8486457137089800208438) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 2040021) (lf 130852890460196) (lf 2040021) (lf 2040021)) (node (lf 3440925) (lf 101165136265236) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074084997) (lf 3391845) (lf 936849887629803542) (lf 11074084997)) (node (lf 125906229436579) (lf 128655343943704) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907571875973) (lf 9150593979034708475980) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911075) (lf 5534653800828964536328) (lf 16040911075) (lf 16040911075))) (node (node (lf 1187975) (lf 900805696441352220) (lf 7674755349754201849888) (lf 1187975)) (node (lf 1351106279510458404) (lf 128655343976476) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535388921925) (lf 134702523547656) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080995317645164718) (lf 7010501413119470108680) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12282175639) (lf 112162668904459) (lf 8191291225207982391364) (lf 12282175639)) (node (lf 12550856883) (lf 8264961099116549947444) (lf 12550856883) (lf 12550856883)) (node (lf 114912858317001) (lf 114359276273686) (lf 114912858317001) (lf 114912858317001)) (node (lf 1157561459784024256) (lf 7231799293808627335180) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10805829787) (lf 15705260043) (lf 10805829787) (lf 10805829787)) (node (lf 106115691405495) (lf 1117009268303659092) (lf 106115691405495) (lf 106115691405495)) (node (lf 1117015867118911640) (lf 134702523826218) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3162411) (lf 936836688792256532) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9739988966106397196292) (lf 3449251) (lf 7231844337501482516506) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 8265060162915189489688) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736546106338197510) (lf 15705210964) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712081637) (lf 693629111150739464) (lf 16712081637) (lf 16712081637))) (node (node (lf 2214731789) (lf 900814492534374444) (lf 936849888703545382) (lf 2214731789)) (node (lf 3288719403) (lf 8855392004271011168284) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323533) (lf 1103472078054785036) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177905) (lf 7231889363602151653384) (lf 16175177905) (lf 16175177905))) (node (node (lf 10805780617) (lf 128655746457664) (lf 10805780617) (lf 10805780617)) (node (lf 34638307581975) (lf 109963242962996) (lf 34638307581975) (lf 34638307581975)) (node (lf 8855446076609906966672) (lf 1103496268250480666) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3211529) (lf 828750301761896460) (lf 3211529) (lf 3211529))) (node (node (lf 87045020344130017658339344) (lf 1080989263955099748) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 175926223028256) (lf 1053952276852965440) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025195679) (lf 108863462883376) (lf 123710025195679) (lf 123710025195679)) (node (lf 3506485) (lf 891809487940616212) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 1071971067906097172) (lf 1106053)) (node (lf 8264866511433774596240) (lf 6346382606463792283672) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 5033746499) (lf 8265060189303468556360) (lf 5033746499) (lf 5033746499)) (node (lf 17248821409) (lf 1103489673596534846) (lf 17248821409) (lf 17248821409))) (node (node (lf 42333143965709) (lf 702645114081869848) (lf 6493992592248802672672) (lf 42333143965709)) (node (lf 12416491657) (lf 15704719384) (lf 12416491657) (lf 12416491657)) (node (lf 114912455614601) (lf 9150666049822886068324) (lf 114912455614601) (lf 114912455614601)) (node (lf 1071986469458690250) (lf 7453160220494521352200) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1543675923) (lf 102266661404683) (lf 909828291610361904) (lf 1543675923)) (node (lf 35737416622125) (lf 12483657772) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966989007) (lf 134701583253524) (lf 14966989007) (lf 14966989007)) (node (lf 2007253) (lf 7305766411889671651336) (lf 2007253) (lf 2007253))) (node (node (lf 8043618171440365453450) (lf 954875280248963148) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526455) (lf 1117021362528911412) (lf 12953526455) (lf 12953526455)) (node (lf 1827027) (lf 134702523777060) (lf 1827027) (lf 1827027)) (node (lf 3211543) (lf 882806691430170636) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1089541) (lf 3473749) (lf 7305658333195195957270) (lf 1089541)) (node (lf 1351717) (lf 7084360455804573614104) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 131954818023496) (lf 55531042054213) (lf 55531042054213)) (node (lf 195719848296484) (lf 114362497499206) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 7527046280383705464964) (lf 128653062103064) (lf 882806692772347936) (lf 7527046280383705464964)) (node (lf 129205167055019) (lf 8486313007608072929308) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410282221763) (lf 16443621486) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856897071) (lf 6493974564656153624584) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 83418980840614172431630340) (lf 12080701492) (lf 1071964475802632260) (lf 83418980840614172431630340)) (node (lf 106114751766673) (lf 128657491591212) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843418185) (lf 90170020102166) (lf 62127843418185) (lf 62127843418185)) (node (lf 17249018041) (lf 8781650052977196253192) (lf 17249018041) (lf 17249018041))) (node (node (lf 10738704524) (lf 128657088634964) (lf 10738704524) (lf 10738704524)) (node (lf 102816351084699) (lf 119859653853248) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843353) (lf 12349390886) (lf 1843353) (lf 1843353)) (node (lf 3211553) (lf 999881586956746772) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221798021) (lf 3539301) (lf 7305793441184017317910) (lf 13221798021)) (node (lf 12148056197) (lf 1053947876122034200) (lf 12148056197) (lf 12148056197)) (node (lf 125908377182341) (lf 9150666036628746534988) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911015) (lf 6124949611188743929864) (lf 16040911015) (lf 16040911015))) (node (node (lf 1302667) (lf 954848892238331932) (lf 8191120070829955956772) (lf 1302667)) (node (lf 97318390292621) (lf 9150449837458353291292) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495239061920104516) (lf 107761266884616) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 202317723713616) (lf 6272640657369000624136) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1253401) (lf 14631256075) (lf 1253401) (lf 1253401)) (node (lf 12550824083) (lf 864793395116638260) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556937) (lf 1103472078994309146) (lf 123709085556937) (lf 123709085556937)) (node (lf 3227907) (lf 8781325796003048243212) (lf 3227907) (lf 3227907))) (node (node (lf 10671579287) (lf 1785995) (lf 10671579287) (lf 10671579287)) (node (lf 106115691372703) (lf 131956026589296) (lf 106115691372703) (lf 106115691372703)) (node (lf 120410684874907) (lf 1103490771766001706) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391789) (lf 936838887815544852) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740205143287027277830) (lf 3187075) (lf 7305658335394219212826) (lf 9740205143287027277830)) (node (lf 12282290339) (lf 112160387203096) (lf 12282290339) (lf 12282290339)) (node (lf 15503777987) (lf 15034171488) (lf 15503777987) (lf 15503777987)) (node (lf 2040037) (lf 792708304429285384) (lf 2040037) (lf 2040037))) (node (node (lf 3288473609) (lf 954857684640038923) (lf 8191237165519779430438) (lf 3288473609)) (node (lf 3154468903) (lf 8412724189696705167388) (lf 3154468903) (lf 3154468903)) (node (lf 1062963875027697804) (lf 1103478675124649996) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16174948529) (lf 8191120055436793167880) (lf 16174948529) (lf 16174948529))) (node (node (lf 10404098780955983101962) (lf 918844284206678088) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 170427993604118) (lf 9150503893848021368884) (lf 170427993604118) (lf 170427993604118)) (node (lf 14698586323) (lf 1103473178908606496) (lf 14698586323) (lf 14698586323)) (node (lf 3326217) (lf 7674566187574735667212) (lf 3326217) (lf 3326217))) (node (node (lf 87046201075363972785569808) (lf 1117018061242564708) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 141300197744825) (lf 8265096213702441074752) (lf 141300197744825) (lf 141300197744825)) (node (lf 14967070879) (lf 1103503966308384816) (lf 14967070879) (lf 14967070879)) (node (lf 3522871) (lf 107764488110100) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 7453178242589612261398) (lf 1597573)) (node (lf 8265006124671490523280) (lf 8412417942723020161048) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 15235326147) (lf 9150539933640156676168) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 1103496270666399806) (lf 15369789635) (lf 15369789635))) (node (node (lf 81000834017446539126980612) (lf 819738704125280280) (lf 7305649331493499338784) (lf 81000834017446539126980612)) (node (lf 1450121) (lf 7084324429206577840156) (lf 1450121) (lf 1450121)) (node (lf 13490495625) (lf 16644915320) (lf 13490495625) (lf 13490495625)) (node (lf 1071985919098699946) (lf 5903651732698609958920) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 12013723795) (lf 918833285130780683) (lf 7674728336952530599984) (lf 12013723795)) (node (lf 11215908654132681342992) (lf 1053947877464211500) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714443) (lf 134702925594644) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 7305793433487435923464) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236557) (lf 1026932874287022156) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526453) (lf 136351522422836) (lf 12953526453) (lf 12953526453)) (node (lf 2023647) (lf 1103489671851704356) (lf 2023647) (lf 2023647)) (node (lf 3326231) (lf 1071957875780075532) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630585349) (lf 3244383) (lf 8781415873493153955862) (lf 4630585349)) (node (lf 10773132750418740527108) (lf 1053941279052169240) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 112713432342723) (lf 1053958874728136780) (lf 112713432342723) (lf 112713432342723)) (node (lf 15906676933) (lf 114362765934666) (lf 15906676933) (lf 15906676933))) (node (node (lf 647185) (lf 10201653272) (lf 999900283084193824) (lf 647185)) (node (lf 8633913991695816810634) (lf 7084369465202851627036) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129207314800843) (lf 1103464381204840456) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192090831) (lf 7305631303900850290696) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 84022336846697872777953286) (lf 1008906381149601846) (lf 1071965575314260038) (lf 84022336846697872777953286)) (node (lf 16174817457) (lf 123156845821996) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192777) (lf 1103478675795738646) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007277) (lf 792710503452540940) (lf 2007277) (lf 2007277))) (node (node (lf 4228128799) (lf 1080980466318344203) (lf 4228128799) (lf 4228128799)) (node (lf 102816283967642) (lf 128656283746376) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101239497) (lf 1103492970520854566) (lf 15101239497) (lf 15101239497)) (node (lf 3227941) (lf 891797393312530452) (lf 3227941) (lf 3227941)))) (node (node (node (lf 319495) (lf 3285391) (lf 7453376400973216923670) (lf 319495)) (node (lf 125906229502117) (lf 7822320290746845429784) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 14631469140) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870067985174806694) (lf 7010393326728413020168) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433735) (lf 128653330538524) (lf 936849888569327652) (lf 1433735)) (node (lf 130304007577741) (lf 981896879422406684) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082885) (lf 1103496267042521096) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192107185) (lf 7231871349203642138632) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 18143619751945) (lf 131953878499339) (lf 18143619751945) (lf 18143619751945)) (node (lf 20669964308) (lf 1008908583192756276) (lf 20669964308) (lf 20669964308)) (node (lf 123709085556881) (lf 93468823470106) (lf 123709085556881) (lf 123709085556881)) (node (lf 3318163) (lf 7231817308207136849932) (lf 3318163) (lf 3318163))) (node (node (lf 14966841503) (lf 128657893621771) (lf 14966841503) (lf 14966841503)) (node (lf 864796144299327662) (lf 1080987068354396256) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 120410617757850) (lf 1103512761998884906) (lf 120410617757850) (lf 120410617757850)) (node (lf 3178801) (lf 891803990382395412) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13490135177) (lf 83571943604235) (lf 828759098794573850) (lf 13490135177)) (node (lf 8486322024707295297670) (lf 1053958871238475800) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 136355147104376) (lf 44535120453701) (lf 44535120453701)) (node (lf 1974473) (lf 909801896485748744) (lf 1974473) (lf 1974473))) (node (node (lf 5436219409) (lf 1008900880973791243) (lf 8191291208715307974694) (lf 5436219409)) (node (lf 7449600047) (lf 1053967667600064540) (lf 7449600047) (lf 7449600047)) (node (lf 5436465227) (lf 107761535320076) (lf 5436465227) (lf 5436465227)) (node (lf 2007267) (lf 7305703361494888349704) (lf 2007267) (lf 2007267))) (node (node (lf 102815008792731) (lf 1008916276754251848) (lf 102815008792731) (lf 102815008792731)) (node (lf 135802505339063) (lf 8412670159695316156468) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728707) (lf 12349341728) (lf 1728707) (lf 1728707)) (node (lf 3326221) (lf 7305658327697637818380) (lf 3326221) (lf 3326221))) (node (node (lf 106113677910169) (lf 128658296594534) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115288670369) (lf 128657491755072) (lf 106115288670369) (lf 106115288670369)) (node (lf 193520556818512) (lf 134703329247300) (lf 193520556818512) (lf 193520556818512)) (node (lf 3408193) (lf 122058139484180) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p35704 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb0604882c088f701a423d415580ca0552040c063010102d604680b48167023405940b9811a02e2321c7150c85165638b859486cf1c641b3436b8e320daa1b2c71906c9457e047915e8327023c0c94191811e06420cbc08f032d464638c9190a30b01448c2515980ce4562941c6af0e814a0603281d102ce0552917d22f00dd05de0438119033a05da93fc6290069484e07b9212a4fb13bc30c527b88061d04357839f04c91ed635982e48f031d348b040cb8196140c2fe878110ee1ed441581f5063a152a93cc1d50c1a085a93bc57d0bc149d62fc92738afa177a938c6a705cd1fee42187fa903f1ff440f526f8ef21e8e43b87a2a457021407882cd0086026a3e5c01524561f2a936c11702b204fa932c08f03b649921c0c06703a20e040aa526b83a203a2934c149024d45ae048916a8a43148432f426f80be09ba065c0ff0a06032a3c3c7870195499e28a80e8a4cb044c931c51701d1492e00a924b0ef947ce8f9809ea4c30cac074525f865a03a292ec8070ed9496e3d28808a4b313342b64783819620643c144af882e12ba8fbd1f70195474e17b91d2a4af202440cc87910314956048830101d1131e04984c6a4a70cec074480b821e085a3c2c0cb0f021e1443b88670eda202c929846a8997024c2655251838a021c9285253800e01ca8efc36f23bd494608d836f0eb14826065878510ce202c904524f8072027a3e9c7710fa5493641585488f171e2c065524b90ce1d5a924c0cb0f0221dc3b68072a48f016c0ae8140a48b1e0406551d5a3aa09ba91fc05b247d490e3b887e2a48303d403bc05b00ed48fe01e806ea47b057407a82f123bd48ee02d91eea40b0fac19151df80b6481442187cb04da003c00291dea40b016c3ba879d240947de8fb8270a473016c0ae81448f4f47ec3d351e9802a032c8f487548fab210c3ea523781ce15c291ac22905cd20463fe8810a3e747cc06552338f06032a918cab907e548be90c81eea45b1dc43be521186060f8a153c089054d2e0e8fd87b885bb023408282dd24212ae643688008ebf1d7c4184a3f94fe28fc5c1812f157129fe53f812d02622bb253fca7f0266288a915c8430eb91da63b48838a45315cc300486d90de21b23c4c789019520ce43d8832a44f083420652258aba1bea911c1d907cd48861f381d3081d487e28c80e8a43b14942fc476382021d8a90dc06503ba0df40aa47cf90ee1f3a3e3c8670f8d48663dc877190ce1dc2909c05f24251d6602e8758a42f044430a821ca42b03941f351c386ba1e668e1872a8eb3032c3c287590f32051a909c03b00dd1dee43c877aa39f473c190521180a602ca3e8c8790fa147de8fb87c6a41f083420751f38f0221dc3bc47c381e20b341904763811a0134059475f81961d8c3c547538f861f2c3a9875f0eda203c8f9520d8f0a032a8f9d1f300e5482e433880aa413191c903c41708dd48160378003027d480e04d831f24031dec43c87e0a3ff024c8fec51301d147e68fc80caa3eb47d406551fb90ce1e628fcc79923ef219c3c251f58f0e464c09f47e78ebe1f9a8f9c00708d91e5643b8794a3c301748f051f180ba00f407a815d23df01bc8e6c0cb239a1db23d4c85f0f51476e8ed87c2a3db21dc3e147a590f21e92403c877100d47ae0bc80cb0f4a47a643c8782a3cf0fe41f151e58f6a07c28f1c0fb03de032c8e687b4832b023c0ca51e182361f2606587850eb21e640a0479b8f36217c3e451df827e01bc8eec79523b721dc3b6478f90f21e3a8ecc0fb23a14636049918ca3af1d7c3e551d58f96032c3af87888333023c0cc51d3844e09b20ccc11d0331474618f91cf81961f7c8e6c8770f01472e068886381a60f9a3b3c76710c5466612c919887c3023c0cc43df87c2038c1ef47f781ca0f8a3b5c76b0fed1da63b48872a393079c30051c7829e0e328e2c0a709f5470e43587e990f61fa28dfc719237d1d96436876510020fb28e0c31507d946fe1a38366a37b1da442586008fe721f43f951bb83d20fba8dcc20303611fae3f583ef0eca20028dbc7af106b21bc41a47a18ed21e828dac3bb077a0d5415e51b38f5e0d0e43787ea865f0d0c19780e88dbb1b743a051b1805e00c431651af814e082c0d951ad84660c2c15e51ab8412029c0d951a98dfe1d028d3c3090575469618382bca3471abc22884f2a3431a9425d84f2a33f1ca42ff857390da21bc42445698ad203542b9519d803600c422d422b845608a41df519b87760efc048822906120af28bcc42122f1466638c839f06c91fe643b87f8a32f03540728216a32b01a4390847aa327217c3cd519186920d928c7c0db01c200d2116c22b045a1c428c6c51d0995462e39c81710b9d462629280e8a30f13fc2a551858212018c0b7849f0101460e2a585e7105620f643b883c843f033c06e821a8433087c0688218a30318448bfc5170ae145f6071821aa2f70c1436751798126146c26146198c321d028bbc60f0e8145d63a68740a2e3024c20d9170891b1454034848d083211ea8b9c1d50c22145c2fc517189be144c261516f84c6093c01a516d8e021d028b5c30b057d45a611782baa2cf1cac319916590d6213e43d884ea2c71c048b0c6b30e81159609281b08aab15542b280e8a2bf04940c9515d8af215ec01a515b863a1b6a8acc22f060e09fa8abc31d059d313e29b853f189d) (ReplayFast.packedGroup 6 0x4f0618183e4a77f048c1f053bd8eaa1dba9ddc03b00dd1f2602e87c8a773089c15353b780ae00d29dac10902de02029d9c6250e461c429d8c0d501a61b329d7c3370d6602a417353ad85de089416382a6a757480419053a98daa0c8a9c4c51b27113ede7db859d1f6547e60de91f902894e9e0ec83b506120f729d2c3b5234d4cee99d85fea74716ac2d9845a85bf0b7c08280b6a7430d0c400539f879e0d3c1dc539d816206da9cdc30307cd4e664278632a72f0cc4207539584a20d929c9c7470e814e463d68846a71f0c241f2538d8d421d029c5c1070add4e26210847a88c71d0c3a0445988b2007c2315387820e02da9c2c05509ce106c22d53838fe20d729c0c70d0c854dfe25d92f4a6fb10b426d537b86920efa9bcc84f0c614dde21c84daa6eb15dc2ca5373810a0224168537184be0da29b7c34906d14db61d0836aa6d702c49b4c18703694d9e2288594a6cb20844235363829e4d8639285a8a6bf1c941c5535d84b20daa9adc7490e814d662288642a6af1c940a7838aa6ab0acc1df53538c3a1a5a9a8c20d08154d3e25d85d8a69b061c2ed534b8c0e4d262b9872ca68f20e4439872ca68b1d2c19f840ea6870c241f1534190d61cb299fc71525054cf63a58740a677211c419858aa67307b43035337885a18c299ac6210c3e00d2999c187266315f42ed52538652494a997c72d15720fba996c20b03fa03a2168c31d05a14cae09981a8a65320a43ee82d2a64f0acc34c532585660ee2991c22905794c86045808526354c7e1988408a63b21b43d7531b8a72136298cc087010a4c5e0f481a690db21b4396531586120ed491147b1904a1ec2005c05f101e482c8eb920d001609ba845c08b0a16213282ac08d020603a2810c0550169406e80d81c320a9406e810901b0396422a810c1c9038a073481052d982224b6282ac1c7038a4152404c77b10113e5607c80ed01ee3e52989c46d26234974039526383aa0444931530f8f2a1de2986c1a301350f2617983eb07914c2e3118696a6131fec1e45307a4ba01c2982c04d01694c0e2fa93018afa176297fc1d7023a064297ec6b309f1174e2e9915ea5f7048c1a48190a5f30fac0df922ea5ef07241b7813ea5eb15f42f585d8a5771a8c95d52f38322065409285d8a5e3039c2b652ef8f9609ba976c03d00e549fe315927ea5d718b43884423884a108c38852e9902211aa973c29d1f354b962028740a5c7145423d51db844648fc8ed826ca5c30d1c1b252df8a06213296ec6a50d3949ae032926a8df3133404e46f18df21bc43a052db81da00e403752d98c22086a96bc6f70ae14b560b8861525a71ce42e752d1838a05e2967c3e307ca4b361a783bea5970f4c074518983be4622964c6cf0d9a4b1e311869ca58b104c23552c38d7e03a2960c05708b51ede0f8809d0ef61eda95fd23d08bd4af629292a8a3130c448c452bb8c3a1a723c8c7910ef94ae6350869ca56f169489c5219a43207c295ac63d0e214ace26a809ca3e34abc8f852b18a2a15aa8f8c10323e14abe37986ed0e814ab61fb8740a55700cc22e4b83970605028f2c84d23c94936426924ca5530c4436747a782821e9c0bc52a7858a02da3e9c7d3054d4a9625185cea54708b413252a18ee201ca94fc523253b106423d529b8e321c4c1d752998c2e1d0294bc6a705c94a5620c849108bd4a4e3528740a523070c0a0528f805e047c1b38264a51b190422f528b800a4a263b8806ea50f06ec0ce803b245d4a1608384ed016d49f620c845ea4db01bc928c76d0f2a2172927d1fb0281491e0888216a48b4774037523d883e1074388520780a60b8427880b6a40b071c426520386220f928fbc2f123ab03c402182cd23a947ce088856aa3e315c493e856c871f1f1c1364387870e1c241c740cb81fe032a8eac085240521f604291f290f7017c8ea487980be47da3a9c0610ea521de0de91f090df0bcc90244af811612ba433c5110bd1219617d925090c31424903485f837a49b242ec1bd248d216e0de923c90b30214927407380b601ca037c05b00dd01d602d807480e3016c038426d80be09b204fc085013d05e6043817882f7021c0bd446d80c211b204dc085013511ae030846a88df0184237427380be09ca138c05f04e1051e02e8146828301740a0414380ba050a0a2c05d028904fe02e813e8957022c25544ad811612b204ec08501390e0629c84d685530224154416782ce0e023fac86f0fe921464378850904321ec41047d790f61f5a3d6c87b0f591d5e43387568f7f219c3df479190ce1e42426c87724891d4643b8750902f21dc42e480590ee205a401c80510051fc640287f08fbb20143ee484b909a212a41cc84d1071209e4268826902b213440a47b3909a1eca429c86510b52096432882490272194409484590ca214a421c87d10b11ff63fe884490631ff44184841908621823e0c8430f811ef642f88408f77217c3dd475590f21d523b0c8790f7900563b080148ebb1d7400a475b8eb600523abc75700291d563aa80148ea31d4400a522f81ea016c91751d380be474a0bbc1bb02ed46b604891aca34b02448d251a78122469a8c0c1112301130e04984c28177023405d40b7811a02da1b4c71906d1131604984c48993024c264427f80ce09fa161c09105850aee04882ba857b024415e42bf81220afa8b4c09122d1)) (q (ReplayFast.packedGroup 6 0x52bca5a54bb921e24cc11d89f4a9731fa41ae54b786de47d265ec063197952d638b87409ca339447388e4d033e39ba728ce511ca6068474f4e518346067472854af804e005c355863f08b91e4604e87910269527635586a1098951f603180850116221c72e84e71e194c4e3e485b110fd221617e82f11e261b9477c413ba8fe1ce409d85af08fa01a40318027002e2214785947d2965221623e8063004e005c241847f110925fea598f0a928b251449f413b82761a044bf413b8e7204ec8f4c0dd019e055c10e82689a93004c0029312940b1aac3528a0492ff16f4452413ba8fe04ec2de897e93df0ce420749bd890a415a4c2c9790266233a4bfc6810cfa529c4524885a8fa3c22423c8b1294e14d435588a682771d1ca3f871300d2019c03280630e7204ec1c383cf0b5e16e44a58741295a09ac299854508fe3c2a2a2c0631e1114ce242815b209109ae034826b09061214803426b80d2018c73e847f1cf509a60328063293904ee2d7873900c6009c00b94af0cee211c340845f027625fc4d791e913b104ee3408027002e51fc33b845f0e72019403180590cd626f4442893d12f226044c2867d04d609a44c685450a663a44784813d027635224dec53f0cfa018c4de91e913dd251629f8944a3d310dc7844d49887a10c48f44847a8fe03e4a5786770e72019401380170b72117ca5a888512fe24f44bc89810cd619f44c2898d04d609a4299884700d2019402c803f086201cca5b876d100e11ac6a454b7827a04ec8f44847a0924de40ae8846a96b01a4a59c483090a44baa57c739295e019c032903302b63f6aa58c76d100e11aaa57c06700c63b6a404c809013952b601380170c7e117aa55c6b10e8152a60988590a94f22c429f88baa94b48fc3b6826b1099528e9c18632a943490c190549da936527473c806500c6527e0ac8e90a93b0194a4d80631d71526ea4d815d02be3ebaa4dcfc902b64092a4cce9902b23a02a4bc6a3098952560ad904ea84f03840679426a927033c0709491a55e15c2741c06500c63a6c76281591d053c7603280631d360dbc78e547f8e7251faa47c017004a1abc3598264a91b22bca45c1870361522609888c6a90f045c3e4548582ba057c7da48c786be0d0c4244895918e2252a41c34f072151fe340947ea70301a4032806320963c2c0ae90b886cb4e041b2548180ce01941a3838ca8ff19f407080cf0ae23832a3ec67708bd51ee07080cf285112be40c84aea8f31dcc406848308d6001c03843c9837e0f22a3bd1dd028951d6178887a8ea71d4c137526f869e0eea420c0f3038e0684959926f108151ce11192a185fa09ba2a3c547105f4a844175471809a0404040546f8a4611eaa36c6230d3d51ae07280d502d20872a34c4e728cf106c2615465821e0fe4306821a908304640d08178903b12ac35c88411039518e04480871dea0ed4756546180ba072c3c4545f87ea0ee2a2ec103035a02caa2dc57f08521c42139c2f704e5516625993028f4f070c08d819d02b21e9aa2bc1ed265d5156109855f0c352ba628f868f0852131255ad32d0c3528ee51d8ab5143e04c45744ab5825a04cc53d4a3b94762ad40978b7e912b225445481331135231ea2a88c70262234aa2ac12f025a2482a29d37910d551462ba883b8e4a1c422c6c58d10761fc41b0544f829e1c942dd944d8afa17649c485a8a89710d43185449a892211431954498fda0d82a23c1d32791511621b9378a88712ec27c5441904e2152a1fc73d096a13daa1ec34d06d150ee35980b105cd50e6220844f006950de02a80baa58f024c04892c6a86b44dc7898481227d50ce11b8632a7074e0c42b54318fd20d82a17c08d01221ac412f82e8a85b09441b5542b8126023c2ee44d389a63d542678f4e89a71344269905aa8531b8c2b854278dda15c2a12c23b06c1508e108840ea83b024c04892bb011a00b400c86a52839508621c86309f771a7434f86a10d9d3d067e48fbb033e3d02a0fc1310f31232635588c8a83b13e427b855708bd506e09987998f320d7aa0cc8750e59505e42287ec924b023404883392819235e096835e915b023404788ac8d771aec42087889193024c046855d09ed22b610681b2913b024c0479410912f225c464889d026622b2464c12f025a249244bc897119204c446b541586be1fc441d5413811a023c0d954118aee177aa07c64f0e21503635682e6a8170944174476b86ea1cb43b58874a8131c643a05347a68e162aa03c57109ed5016049808f24e5500e02a80b6a8031cec9ffc23104661c429fec71104660efa423c8470c014fee04482ef0f114fe629286cea7ef017c1118750a7eb142c20b93f38c8e11ba9f8c08b0a1221329f7c2fb039a48329f6c0f101f6394a11fc223047d4fae0ec83b503214fa60e980e8a7cf13943a053e59ffa12147fb42d586020b549f1c22905754f861ff83f52235013e0278080a2cb18dc8b2872aa7b74f6c4bb8437133d4f6e21c843313014f669ec83af27b60a641b453df8db24f763b38870a7b70d241ef53d983a616d410e5307a60e11aa9ebc81f00293f8e17882f51fc54f5601c84d10139197632e827ea7a7074c9e053d18386046c0bc53cf85323b2a9e6d2890ef94f2e916809a8df303b401c92d90c2215ac0cd86f8a793024418480e8a78f1a9434c53c581ee01ba9e1c3b307bd) (ReplayFast.packedGroup 6 0x3f9c7f4919f073e52ea7f4c3e901ee0b14359831f0e821f8c20187711f9e52140374fe780ce3f8417880f7044601947da80dd0d763f3ca4281bd10b648fc8ef836d0eda40148f6920304de191c80b46bb81ba033c35d490f80ce3f8409d80dd019e18bc22886411fae00f4111890f058a09043df87610fc61dbc14e8ff301ee0bc418f806f07d207b40ab821d1f9d243e0678017016e3d2448782cd1f830a747f9490fa33e243a0a2c47d09023edca49900900ce3f840328fb50276009c00b80250b9e462c22f8ef702ae3f3c3178fd701ea06f401e923f04461db43b787950ec20a740a2885d04823fcc1b7811b058a0b1c8028fc1274a3fa27dbc027002e1c5c38a845f1a413dce01c91ee903b1e0c23e80e1019e01a40338ffd1ff23f6c2b8856b09021b4c2668ff709be51ec7fd90010a0e105c17e864710393d868cf88bc9e6f1334034806700ca0164240803f21d6412c85c911505fa03d40de806f0eda1dbc3ba908b0ef61f9c89c832309c607a404e8f989e5f44ec793c48122653bde01380172519280e07080cf0ae201a470192ae8f0701a40dd87831ff21e0c03481bb00c63c2ca59913d00ca412c03390eb0a5e14d42a0853f08fa04ec06e815b022e3bdc3b6876f0eea1e543bd878f0fce4bdc8948f271f323cbc501817328ca06b49489082940706ec03180690f063c2c032904b02b6280a797c06500d2412c08b80631e1600ec0ad806721d6033c02c8017222a0bc419082c5016e02cc273819b227204d40458587109a173c0e18173035a420a793c06300d23c2c01d80dd004a027442c819b0346068416290b921064e94a328f1da20a0b2488a4ef780c601a4785803b00ca412c0ad806e9d8f00e49e6809c8f23068c3c84eaf9d5e41c40d08f729d5f068c0ce8f60941f19cc22e49a98e2a1d0435786a913511e0e50781570f0612140dd853f08fa04ec06e80cf00d2019477b8ec7043a100c78e815b1a8e415c2e785931d5d3c760dd8783141e019477b8ec701ba055c067821d080614fc23e813b00d209ac8088d230b2e173c757ceaf1e0b18fc3a04ef782be05747db4ec780d201948148eb182b63f32757c71701ba033c0138017043a100c2ca8e978e82281422e4e87a8a61cba507c783090a06ec29785410a7e11f40348065004e005c50185b1141e117c7434a0f941e121403480651d0f09ac82b81710076045c93690c2941f01a4033806502e2283c81b90a91fbe39be01d8cdb822e49b2507c1710c8218e438a862f00d20194011802507423edc8149063205e00ec2cf8597044648fc388876d0ede1dd43d187610fce090c1ad8a0f20a60de41ac83b302ee4072507c06900ca21bc14e904287431c5431780690742283c1628cdb00d21db43b787950ec20504001800f022e09047ea4a0f80d2283c3b68cdba47e4eec7ea4a0f80d20164012879502820514004811702360dbc4268fbf20060bdc9d28fe6874305c40348023004a03140e481c3037a430484f9071219a167c2cb91db0e220db41d993c307420d62501c4850a6a11f409d88bd114e1cbc435884f0c6222cc2e789ff8aea4d9a4b4c4bb0d2d250e1b782fb23f11e0e03481bb00c6336a330c6b3016213ea257c36f07dd06ee29f81bb141d09ce11194748377150429a852f090652f43a586e10dea11f429f873d04e606ec3c18661095d1e0e06e80cf00ce019403180591db63b9c7468ee91db2175417a8ee30116105c255881f0f1606f475a86bb82e20872330c57d00ca018c35d85d50cc23a743838e968d77037c06e806900ca018c79b85a90c8e1c9439083e51e3a250a330c13b004e005c35d85b108be18e4330869712d206f43c1864713fd1e0e03180591e0a3cc4178808b082e1e0c255496980c625a43238f1302e23b1a4b4ca030f4f48a439746bb81ba033c031821d0d763b1c7608707882e4fd492b84aa8d7722fc0f68972895f11fc241852f0a6a14a409d80dd019e018c7848f25298617542d884f3043a229c4b481ed1d7906ee23e853f0a8214bc241847f297a1cf43a586e104e614d409d80dd019e019c0328063266206ec7848edf1d263c9c75394c305fa16c410e870683770374067806500c60164a5f85b1043a12bc35d82fd0f4e3a247368e870232067404381bb23d51e9e25780630e0e3a7c73781bd022e0564989470781be03740318059010e046c0e1886523c248cc3ac87a506da05e41f281e71d751aee03280631d3a3ac474287a71d8d12be033806500c63a347508e750f4e3ad2139c0e101ba019c032806300b217e47738e9b1e6e0bf432382731d5e021c0e186ba84e7038406e85f900c6019c7738f370c8e01a403282731e3a12bc2d487250e42250a257c06900ce0194383870b0e1e197c1c8894284e7008c06e83e100c6019c7738f370c8e038406f806900ca009c1da83e51dee0db4392822704e616a43e2870b095e1a642658f2ea97b11fc241852f0a6a04ec07080dd00c652f47848f25298617e40318cd51e4a15dca6385df0e82527607080272939531e0318cd500ce3b7c2ea8f21082e12ac40d920b27ea1b7479354c380c611fc03284831d2611f42e7918b02ae3af413581bd022e05043cb881929861e9c75385d51e42531620b84aaa987038406e85f8a983070c8f054bf804e005ca5f54bd804e005c23e94bd297f19cc22f54bd88fa))) (q (q (ReplayFast.packedGroup 6 0xb343bd809e9d2f019c02c8fc508d23f0a73fc0591f8e3fc47e9815d10c2497491f48af915e3fca736c4cd00ca3ed427686151e723e9c0e08e6d053a3eb2736c06500c639b4076803900ce3eac02c846905323ea2739c54308fa4a44a498d2a940b10043a048af81da00e40338fe100b211a47f44543828a032c2868cbd08fa018c24188af08a2150c2fd85fd231639c22a1c06313b248a40328e6d0396133402c85430ebe03fc904475f8ebe152a2a1c54313512766042808b1c9a139c73f49a980c648a40328e6d03960164a6e48af8196120c65e806324521ce40a280651cda072c0338e75099a143423e8027002e117c45789a90da6150c34186450532002c739846f0446003443d49a980c6019473681cb252226a4a5789d91ce203f48c149d98b56243a4d4c5ab13c122be013801708fa117c65e80cb00c6120c0a280dd019e17ec2fe853f140a39c40b8821d0487100ca5a40cb997a11f4948814501ba033c0348027002e22bc80780cb0bf617f429f85351f9a05c410e840313523a5a065c06900c639f4a6b873900ca3ecc0e5850301f2019c7ef847d00b2009c00b80cb29aa48343c587710f7e1f1c418824308ba13342a586d30d06191414c826f04463f52121c62f0c823f5401e8223247e090c43b826d02ae0d6c7e6836d06de0ebc1fa9002819701a40318e7d29ae140c0328fb308fa009c00b94d91f9a0574065845d13b219044458fef90ee3f52065c06900ca3ecc0318e7d02ba535c0e580f90bc6016426680cb1e8a139c80685d927e215dc3b68ef7247e3f52065c06900ca3ecc0318e7d02ba535c0e5850301f20164042803910fa032c7f754d980d2018c73e94d700ca3ecc0e5850301f20164a6c94dda9961e2aa6dc22304d953660678069002e021404580871e8a40347df81ad09ce02d2a6bc06700d23f7c1788fef853a3fbaa6ac0e100d202140458f4528d24032a64c06900ca1c2c7edc7050b5122be23e88af25225194a6948af88fa51940348cbd252205142f180e1019e01942b8856b09be3ecc80681cb0a123f6c2c985d90b6201a40328fb300c639f44878fcd02ba22ba7edc06901c2033c2b584ed1e8a1ce403180691cfa02140328fb300ce3f7c07080cf0ae201642e78157297a1bdc7f74cbd88fa4a4407080cf004e005ca6494651fb6117c65e94d38c261d02a68c8190955533e97a88ae9fb7532423e9291028a01a40328ff91f5e14340e58fdb1f924b5e30a94929fb7019c7ed80651f5e018c73c80e1019e01640f0815d02e621fca5e85ab25ae3faaa64cffd2992120c0318cd0a99b1e7ca65c7fd0bcd53260348ff8a98f1c3ca61c7090b511da63b48588a97f037c06e874d07c952f607b82f1109a1f243b6800300dd520e71a84851c4d505e11d8363282e18daa32c0e1019e13aca57856ca7eb03dc034806721a63dfc01e93cd859a4f3442c53c38392477a507c0cf08fa03842b68027002e283a9ddc017270e4d9e356874088d30bc411182cd10fa027c234877d0f8e09ba76bc06700c60bc41778ed6a523009c00b87170e2a117a937d2af0ad9495e0c3926e932f4f6c4cb84351365138607080cf0dda13842b651f98e2a1d02862d0bd090642e2861d0c3090643128a7d14f0c2a431a890c29d22414046013801708be4cfc22d5005a00a1cba805c725290532f63398570935f121c40991f8933b21ac1d0c7e906bd05160a2847d00d2009c00b8cbd135e403c135900b0742267422e853720210e868058cbd00d2018c73e89af201e3fe41358d2300ca3ecc0338fdf028a037406783a1116205747e68299053a085c10e8fd51fde066c1f4840323ee1d042788f448743051465e8069135e403c7fc900b0b62055c03480631cfa03e413580651f66019c7ef847d004e005c77b845f0c720e8429890118ce62782805ccbd00d226bc807826b1a46404423e860b2016170c92b500b80c601a473e80651f6640443068fcd02ba22fa802c86b106616424ecc26b08fa009c00b845b08ba170c45385370ce622ea4d7c069197a40443048145197a14a423e80e1019e15c433989d90276278c39488711026121c2168437135e3f9e2ba8594997b32f4240814508fa402c7f38fb729253f9e24180dd019e019c0328fb51ffa3f847f388b102ba3f3c10e83f5072e40141b7893e9fcf3fa41d4829d1fce3fca805c47d197a1204241900aa51b009c00b90158cca117a805cfb70b564a3480a900b0c26495a946c5ab1f6e182480494ad0c161d0292bd4ad0e8148a603180671cea0bc4904c29d1ced051603185fb0f06051409d8e811cf248240b88e7102ae018c74085fb08fa3f8e03280631cda06f407080cf0ae2019c73a80691cfa016437b947b1cee3a147f180fb0a1e191c914846f001a00443e45229901a482c8c9920d00120502904c47d01c2033c2b594270ae2018c0338e7500ca39b465d80691cfa01642e78575121e165473884df09da06f473f8e4d0116141c07786f728f639dc7428fe3241147e64388728a3d70a6476a51e18e5a22f2866c2cd10f94306397848b102b2054439509f8e2e524a845c717255d41c640c87c49f830bec8ef4d25a67a0872487d33d0d7505160a280691a4920762718f44828b20743c1847d004e005c2408fb7292640240a2890f08ba3f047f4c2991fad3f067e080671fc200f4032813b05e2) (ReplayFast.packedGroup 6 0x3bfc44582f10f0d1f46031806900ca3a540de811702b205043cb87d100ce3b8478fc2f7277139d607080cf1cea15c278bc0cf002e02cc162806700d2018c77082d71dfe0bc407d8320903b068c40e4ea9819e005c16c80b29ceb018c0348cd9255d219604482270ea92106020881d81de02723acc06900c6019474a81170eb21aec1f4806300d2019474a83f51e2e07240338ee107fe3bfc178836f028e4c243ce475980d2018c0b8861500ca3a543068f2b03963ca42818617022e207410680671dc2033c2d588411d52021c73a829d1dfe03fc43287591e2e0db49ec4e7580c601a40338ee105e20a7477f484180c601a4794819b00ce3b8466c847d00b206b47318741010a010407994ad1e3e4acc14e87791dfe0bc4426481d82e2019c03480631dc2019474a80dd019e008c93c8215042e3cac1ff83f50c2a072c77f8f171e520bc407f836f0a0621943ac8ea91102402c0c847b780922102135c1a30f6d032e3858594808b032c40e804504d63ec423e942700c61ce473a8e711fc6055c7d9cfe70b9d3ec60708045019e11f41358571103a018c7d6cccf255d3ea636886cf0d421b843a04ecb80d2018c73ecebd1d8611fc75f426b903a032c1354a0388fe3b923bfce6708fe39820a2cefd08fe3c0a022c81d019605140348063140601143bf8e7d00c609ac30a8ecb053a3ada765c26b0c2a1ce43098ecb08fa3e9e3a08f4985e2018c4ec850d0bc601647268ec909c24fb43228ec10016218266bd4cb010a0bc4078878a8eff011440e80cb00d2018c7858f091d7211fc30a8f0e808b280c2fd881d0196051423e806900c6070466b8ccf1e163c24286847f1e1e3a040228e7b1cb901163bf80e1019e018c02c8023010a03bc022878b110a0bec17b856d1e0e3bb4266809d0336067c7a3d3eb1d493a0603180691e161434a654cd7903a01a40318cd71cf939ee3098e4d0e81335e2d58cd69c9b1cf407080cf09de4eec2b64cd7828a178c0f080cb103a3a0439e861b00c639ec79b84ef19ae39327a1c1e100c60164775878b27da03bc72d4eeb85e23baa79fc50d038217eca654f3788fa0384067856d0d52265a749c06500c63a4c23f8e98932f11f44cb4e818196207476587410c2609ae031826b1d013b2e0318cba99af1ce4065881d00c6335c0a2881d14060a6423f80ef010a070428681e10bc611f407080df019e018c012829d1e6e33347818ecb0c26088c95787410ada3b2435986a50c8a0af443d8eeb85ee3baa79bc0ef010a14340e085fb00b20bc4a6e4ec981c2033c39e873f0c364abc2b686af0d053a5e23e80e1019e01940318059197e3a4c727847f008a03bc74c92af0ada0a6414e84cd1d1611a47474a03903a032c0a2847d00d2019c03280631dc23b6c7468edf0a1a072c23f8ee50c2a184c75a8a0180c6019c66480e101be033c02c80250e824abc2b68299053a133435986a509de3b2476c82bd1cae012c07d8ed721992076034806714023f7c5008e971e7e207430980691a461d0240ecf3f1d2e2804065847d103a280c0348fcd1ceb038406785710de6462c8b685949407280423e8a02903b038479f80cf08fa15c4369856b1cea00fc500814500d201640f080f5038220749c0947b0dee01bc89f8f370eda144417e888b109920760e080f501c2033c2b5806900ca01647d9815d29ae51ec809851100de1db49f8884d201a021440e4f3f9cea12145008069201d3cee0ae8f39a43201ba74bce75090a28040a2847d1d2e01a40328fb3201e138444894d7201a3f34045850905323fba74bce75007e121450080cb028a11f407080df019e01a40328059004a3cbc82586ed09c222440e5856d22724e0485c86b30d4a022c28480f5057a441417b91ee9d0b1db40374e77859a027a448c615284d22364468435110e1a944484e759402032c0349006997b0fd49ec4a01940239d465e84810196019430a8fb102ba3f2a73ac4830902032c23e8e76997b11f40658481090632f42db8e76997b11f40658481090632f473a8e770aba280273fc29d223d39de7db9493201139d623e80cb0902120c07080cf1cea15c48044e758b6a16ac45e9005115139cea6681409cdb185485b4cbd89061204065814508fa143407080cf00ce019402c8fb720123ec47ee94930ada1bcc0e586150dee4eec7e58fed1e86057404294bc9403120c24080cb1c59150e07080cf24dd032e23e8027002e150c22d85b1002e11f4013854308ba18fc3208cbd0e72018c22d859301964a440a285e301c2037c067806900ca16ac2d4856b0e421c9473983af140a19cc3678e751d0239dc7428e6d0daa280273ac50d00ce01942418fb51fc23f5c7f990170396088c07b888f85e2191c447887a9ce705142f1806900ca11f401380170a86116c2c985a90e12117432083689cdb019c0318e750c8e3a124ecc06500c607040e58e889353019c0318ee501fa3ad2457c1cb08d1150e0a280cb197a150c73985fb0a1a018c4578e8113b213b430a8e4d1ce203bc4d448af997a051406585431ce639b40e5850d053a22bc73f84ed1a5539fe03380591e923cf479f84df0c2a3d1c79d808b02ba52f2457c50d099a39b40e5829d00ce016404280ed115e137c30a82991d2e3f647e38fd31cfe057491f94a528ed3a5e0768039010a019c02c8e9702ba52f40378fd10ede)) (q (ReplayFast.packedGroup 6 0x1940348067206e0bc423e9291121e41840b880cf00b2005c45381ad113e40743d587a9010e07143f387870a6213fc190905f058a139c05b48a781ba033c00b8215042e02d42789174913f0194034819b035a4b4480e41f780ca01a40339037053240bc11182f10e7205c494880dd019e009c00b83f5113e08541b6819b04da1f143bd852b1ea207dc31f88a389e21172295c2cd0135003e2f28045018e0a7403489bd05321ce40b8803b00ca26bc07c806f0eda1e54295800f2086045c97b93e122361aec44f860d06da449c324c1cb027d14ae03482990e720a7401d806700ca40dc873811700ca01a4033903701f205c443f805900de1db43ca864921e20bcc0e4884d0a5613fc45393f509ce43e2324c06500d2019c81b817107ea227c35d836d0c1a04fc0e590fc801f03e445e81e105e2484c3b687750f2a47b43f38299001e0db4394887110ea214c401889f1146088c1378ec90c920fbc9d44ec9a3da0bc4111826f10fe016432493a90a0a0f1c42648a380d2019481790e1022e4bda44fc0df01ba0fd41ee936f075d003e0348065113e476c1368397205e003c45192f7265d26be06389bd0e7205c445e842d135d3a5617880f7278526f6063847d137a3f9c8c549bd8bca01a40638e952906185c3a08045018e05c44de820d0b563b224dec0c70bca011474a873902e226f40ad88bd03c2228c77085ab11513b86397886b08fa3b8435586a927b64de44594ee191761cbc43a88031dc22264778c31d07e53b8635388b6937b01a403289bd20c13a5623e8e95121d3b261cf8894921f038406788910c2a243c2b84e9588fa223638b92d48eb3037c0678027002e52bc1a286b30d6211720fbd2990d75078e0e48fc0818f031c0348d84818f01142f2803b08fa01a4033806501ea057c3ac81e3111a3a5406280c7037a06fc825903720c2410c2428e752426415c3b6876f0ee61ddc39c91ed0f1e1d843dd883103ee3b242c38135001e09b43b589e30b8622f2764c06500d2019c81b8027002e3bdc22d845f205e133431782230a960c741204e958bca01140af806900ce019474a90fb20c244944f0c11713c13a562f2804502be03d401d8e751e71398e2c38134911b078c2f280f5008a00ec03480651cc639d414e888d209539d62fd8ee09cc71d642f2804500ca01a4830811702be1f4e07a803b24d91e4608b925083c71d642f2804502be03d4067806900ce019400b819b034606740f190fb20c23e9484881bd01660b143c882dd05ae4394887923f04460bdc3e9479180460194034906100ce43ec8928e952426477c3b6914b0f9e4fac9dc910e83c701140d1819b0bca057c07a8069019e019c0328059002e12147318791209640dc7a89057016a02cc27382c5053a417c8218e95011613fc909876d0eea21343f381e3063d1e46011819b01ba01142f284851cc606440d18069019e019c00b879121d63dfc87980b501660a7427384f121ce43e404584ff1cea3aa41da90d321e20bcc43b4e75853a0a641724791808a045c0cd85e5090a398c0d1815f00d21e447cc829d1f26278692892128f23037401181930eb217940348063008a033c0328017016a02cc35989e105ba0a741b58e0302e61e44a598741112a182c27385930bb127864f08e95019e005c05a80b30d6603740118193037a12140af80f500d2139c2ea9483223a45343a0885b0bfa140c8ef836d1cea451ca5f888a93c33a540678017016a02cc35980dd004606f40c8815f01ea01a423e84f325221d047648e750a0614bc28284ff0a6245448a9860b0dc22782764c089011644341da91df22913a56034802305e20bec17b911b27d6440a73ac1bd02be03d401d805923dd398e0ce819b02be03d403480cf00ce019402c80171d5e41dc841901d211a02d40de84e7211e0a7404584ff2102484c17891cc911b06f479d47d1833a4f423c8c7590bca01140af806900ca018c89d81731dc222c23acc759037a019403481c120c6182403280691a8e11f4a4947598bca01140af80f5007611f407080cf0eb215ac2b884cd0fa222343c892ae9ad348b4909479188fa01a403287152522351c7138d01036e045c0d18791086e236a446c0e1019e11f42b8856b02be01a4032805909c64abc6a38e3301161bdc3718ded1c76142ca5e47d181c2033c23e857100d2019c6de92ae8eb31794022815f01ea00ec3ac92890f711d662fd85e5008a057c07a81f100d201142f28759034601947a8811700ce3dfc7cc815f01ea00ec23e87d128ca3e8430487391d92138414c86651f4601bc7bd888d082a4fdc3b647d180d23404a694759833a066c06e80cf0046005c05a84e30eb24bd40c9475980d211f46b48e7a8bcb01a4031804508fa019466c8f0b1d2a045c3ac8ebf02b206f40a091fb0f721f442f28f291cea03bc7314e758bf6018c03480651d2a06f40ac8cd903e2068c731ce7b1cc517962fd806300d2019474a81bd022e05640a091fb0f721e7c3fe8cd9019e005c07e81f10336068c73180b501661acc3a0860b1e56140c2f247d180c601a40328e95008a3c2c3ac8ebf037a045c0ac814123f61ee423e8e751e5203f477081f10336068c3e88e629dc317f43c147d181fa018c03480651d2a06f408b815902821e743f3919300ce3b840678059002e02cc16287d11de23c5c16b853f0a62) (q (ReplayFast.packedGroup 6 0x3b6c667826902ae11f406e80cf00ca06ea10fc06700c60004022815b1db6333c134815708fa03740678065008201240238e5d1e123b340ddc0c7240e1d047878617043a0ff43a5806d870e3c1c1b789448003003c022847d00ca018c0368e91022e1e44787847f0a023c240dd81cb102e3be43df821f099a0004031806d08fa01140328e91022e1e44787800f0a0211fc78481bb0396205c77c87c10f2e1e3c3bd82f700ce3b6c66780df019e016444094ad1dee3b341118755082e3c3427392e51cba03cc04f87c9058a22141a2488180c60194748811701ba033c2c38135033616ac2d88216843f018c036847d008a019474881170f223c3c007850108fe3c240dd81cb102e3be43e087970f1e0bdc66780dd019e009c00b845b08ba161c31f864125ca3b3402381350336087c0fbc5c3042900063e087970f1e01b4031800f0f223c3c23f8f09008a0194748811708fa0214000947d1cba13340fb481780c6019474880671db6009c00b82f101fe1f24989947d099a116a0ddc2f700da018c007879103763c3a3e0c2f700da018c00787911e1e01140328e91022e0fc40ddcf110c1a06ec4f242f780da018c3c88f0f001e140402280651d22045c0b98eb910fe06f407e8e75249e0bda3dfc047052a3b3217bc06300ca3a440de80671db6016401187b9241a07c417d82f7033606747838f471dd91e46031806500da3a443c887bf0f3e464c40887c102e63ae443f81bd102e17ec3048e811e21205e03180651d2206f400780671db611f407080cf00d201642b8947b110a1bdca1a8ef90a1e03ec3c347c1801e018c784841300ce3b6c23e80690c2a51eca1a850f27e51efe031806d08fa1efc30a80e1019e3eb42b847bf80c601b402280651d22045c75c81bd02811e46031806d199e11f407080cf0f2252423c9c041010a045c0de881d01de1df43bc91fb0eae2134133813e8f23283c266804500c601b423e8ccf018e397402080651d22045c30a8eb90df306f440e86efa49e1df2063d46501c2033c276856b26b615b2036c0c701ea03dc076800f0906120423e86ef2232444c7c7806d215d1bbe06380f501da003c240847d01c2033c37786f70ada15c437c84ed1cd91be630a8f6e8ddf003c2418e0b0df21bbc37a87408df311f4034800f09063cbc06380ed1f3a0114032904f022e03d4862806721de382c01d80df019e0a5486f8223047e13c4972834501624a6410f423f819e009c00b845d016e07dc31782c50f261f0412040c7808a00ec063806e826f141ca6240c78eda1e543b7800f090601140338065018e08fc37c904f21de045c97b912d026e1e4430683f122891e46022800f09060194827811708fa4a443c7877b0076009c00b87bf08b611742c3863f0f2204d23dfc4cd09ca139c7ce809d0f23066c10f878387fa1d0209bc045001e120c032904f022e019c877876f0f1e1db401d847d00b2009c00b91410116105c9fb886521be442477b86410b0e117409a813703360d6c754948f09ed1be6063823f08fa4a4496b423f847e0114032876d0f2a003c24190bd209e1ae60de85e5822e050211fc063008a01940b9847d25221dbc3bd800f090600ec07080cf28ca534c2b588b1099a13b42f2823f0bc651fc7b045e5a04a20747a6423f808a1db43ca8117047e42fc1f8c1cb028108fe3c88044818f1db43ca800f0906120402280652266412408b80c70c2a217485b40c7801e120403390e9090644cc3b6881708fa0384067806900c615c4a3d86d30dee50d4889850f0c8e0bd435c400f88fa038406780690bca031c0078e03047e52cc89d8615292108fe022806500d2003c82585e502b6031c01d847d047e44ec07c8e85001e1794022806500d2412c0ad811708fa00ec063823f227603e41f8860d227a072c28186f90c2e380c3c1911507f21d643a0478380d2019c875806300b2009418a82f10f7d0fc62f2800f00d211f4022803b018e0194825815b047e44ec07c811700ce43ac0318059004a0fc489e81cb0a061be43c1911505e2484c3b687bf909a02240428087220a3e6484182a305b24e923c1c00f0bca011403280692096056c08b847d0076031c11f913b01f20fc489e81cb0a061be406e80cf07f2086c0cd81410bca003c034847d008a00ec06380652096056c11f913b01f2045c3cb91930f1e1dcc09a923f0b0e3bdc86e46f980ca01a4825806721d601641c3912905f60dbc44091f487e3003c034847d0bca011401d80c700ca412c0ad823f2276019c87585e302761e0c4f186f907e20f0c1b78387127d0fc6034911503c244a41fc896b07e21eae55c872e8df31794022806500d2003c825815b08fa00ec063823f2276178c3c188b100ce018c18a82a30b623bda11fc06500d2412c07080dd019e016430a806d0ad615c4a3d8f9909be1b4c37b913f010a03b489c806f222a0bd4285876d0ede1dd4426877b0fce072c191913d07d21be20fbc0cf004e005c05a845b0336398a036d29101c247c2007c47d137a4a4402285e5018e0a7401d806900ca05c448787390532003c0ad806d20c2410c81781f720a608fc7a888a70f5606b408c901c847f0194034806702b640dc0b8803b019e016404282cd113e066c0969279047e418c3df850327dd227e166822305e2475429583e90efa1efc3e3823f04da0d6c1b683ae8f57) (ReplayFast.packedGroup 6 0x3bec76c92f70f2e1d5411193ce87e3012408b806700c60fc476e82f300d90fc607d81bd022e018c02c82f1241a47d43ab836f04460a6476743dd88fa019c03180591d823b8c7808f19037a03ec17883eb06de2e0c0fa91f50bf6143ca3d8f3086f3003c04f81ef054e0bdc000817102ae011408b806700c6016401283791d823b8c7908f01037a104c02480fb07921e943bd875510ca088c7798ed307ba4e943e88eaa87bb0b1416c930d1cc901b60de806c86f3003c000809f03de0a9c17b817102ae011423e80e1019e0de41ee856b284e13e21eec2a702e2055c03186090c26170c2e683dd037a072c76243dd87ba1d0420b850708fa037c0338063004a0fc426692fd0d4a0af423385431d6a3adc7a48ec48a87141c50084170a0e018c02c87931e863cfc734446780ce018c02c8edf1d7a1e4c73043f188fa150a1eec0630e7e1c5466a84f9132d0de6283811708fa019c03183790c1239ec6708cc3199233340ddc1cb03750de623e80e1019e018c2b883dd037a0fc41bc80fb199a4aba1f8c06700c64abc66482f119990f760318cc3255d0de628387c8854f0a9c045847d01c2033c031837909c613bc66e87411cf61bcc2b8437988fa038406780630ad6221c2e18e7b111210cc66a42a78116021423e80e1019e018c65c8e65255e1384a69857083df003c04f80c500c60bdc0a2800102e23b2c07d81bd02ae011408b8059054e1b4c1bc8f23082601241ee83f117060f240f788650eaa066c0d18ef504461dfc7548ed487e3018c044808711063bd4756874b07324c5420643dd81be037403183e907d63c6c1ee946307c50f760318f230092104c0de80c5022e01641e48755044647aa1e4c79702810de6007809f018a018c17b814505e200040b88ecb01f606f40ab8045022e033c02c8023002e11fc2808e7506f20fac78a859703e2066c0ce8ea727d63bbc04481a30ebe1dfc26680b486f303ec0de83c8854f003c04f806305ee051400081711d9603ec0de8157008a045c15383791cea0f265c181f486f3031417881711d9603ec0ab811706f24bdc1b7879d0ff60f221bcc0631e46012420981711d9603140ab8f1b075206f408b806300b2220c5c181ef08ce0de477a886524650a9e031809f05ee003c0a2800102e23b2c1f483eb054e14041bc8f1a854f018c04f82f7001e051400081711d960fac1f8877f018a0bc407d81bd02ae011406780590046005c1ee847f1cea3c542cb81f1033606740598ea7058a4fac7778227054e1f549fd4597837a045c5c143dd82e23b2c1f580c505e203ec0de815700c63c6c1ee948688cf018c011819b033a4fac75643dd87d2037c06e806328c60e741ee43f1801e027c062806305ee0514178800102e23b2c07d81bd02ae011408b8059010a01040d18b8303e207bc73a83e907d63c8c78d841306f221343c9878d086604d21bcc06319be037c06e850f0a1a3cd479993f92406194c32783790b2e1c4217bc29d00010316033806314063b7a04fc00102e2055c007804508fa120423382f7013e031c062829d2161031603380c7214e360408b80e1019e484c3b6879507e2431c3049490813f0bdc233800f0902011401d800102e2055c23e8067013e429c7b482990f8203b484984cd053a4f34851409f80020a7417b8467000205c400780450f7e027c07680f71ed9027e23e87c109be13340b88157022e038406780c524261db43ca83f1013e1f4c7bc86d30c1215c23e0c0e1019e009c00b856b0b86116a04fd2130ede1dec01d87c1013d031601d81171eda031414c90968fa700ec08b921305e21db43ba87e706421f047ba82990116105c9fb8f668f83045c909876d0f2a4bdc3b7877b0076008c062809d0592066c0d08299213642549f590688f7f0bdc0078481008a00ec000817102ae045c7b880c50532427217bc04502ae0bda3acc1bd022e1d648fd87b903e2068c14e8f908f1f03d406392450eb30fc489040c7a522031a233c00f008a00040b8815705ee08fe23e8481090600ec08b806900ce430c855823f1eee0a6406290a0847f08fc14c90a0847f019c855803b00b2088c11f84e7053a433c85a808b082e4ef490940c584460214076923f0eda1e548f693f70282119c062826e8a8b011417bc1170fa5087e425860683770bc4036c0fb0f910006022800104d2055c031800f08fa01940368e911a86120c17b949480db0114000815b00da018c667800104d2003c23e854508fe4b5c787406d80c60004022815b199e09a40ab847d00ce0bdc78781bb00da47a430b87410eb20a8a036c06700c60004022815b1db611f40ab8269199e0bdc78781bb1d9a088c10f8027002e1efc3c7845d0c7e01b23dfc063000201140ad847d04d2333c30b87410f2316aca56478f800201140ad84cd28fa045c1348157001e0374067806300b2085c0cd806d09e2139472e8f0d01e6027420b924a80db0004022806302b6333c03642f781c2037406788910c2a34942b841bb800211f477b81bb0b5647a20ddc01708fa009c000804502b6190422e84cd00c606ec72e80f3001e14040338edb01be00941f482f70d661a9427282bd1e1a0a547768eeb082e534477c82c90fc20c7a17bc063000201140ad8ccf22ea01b699e806700c60004022815b1db6333c13480650e820ff403641bb80ce018c000804502b6))))) (q (q (q (ReplayFast.packedGroup 6 0x11400780010092027c11f80c70e720de211fc21f00021ce404f847d0092011411f815b251a16ac1bcc1350ae6478211fc47d0002087c04f8049004e005c11f85ab202908fe948890f0532018c76a80671dca03740678027002e0f7435d82170e820a741f4819b0c7e3c0c8fb845d09e2399a10fc0010e7211f4948821f047e0f743a094af0c7e1a0a11fc5ab0c2e11f4808421f80021ce404f842d0092003c0228027002e031c45e872910e221cc409884b091604d49d1823f09be533a09ac6071161031e23e80e1019e019c031805902b63ad476180c7053a394c75b804127da087c2b584cd0269087e03180671d6a01642fd86091d06072c2868cd683df087c43941bb8ed21cb20a0c8330b11027e0248045004e005c04f81591cea22c49d18001099a0124022809f02b221fc73a80fd037a003c2808483022e037403181bb08a219040a087c90f3e47ec41887b90a9607c40fa819b033a0c6414e88951d464bec1b441bb808a027c0ac804908fa39d44588027002e16ac22f409f801e1404241847d0002027c0dd81ef001e120c0318cc483df4a4401380170d760f740f78f0508b907be1fa83ff2522019c0318741295e13c427286af1cae396c72f8e650e721a0c07f82f103920dbc045864510f106ee04f800f090611f400080450376185c30681ef0a024a4403380630e720a643a094af09e2139431f829d0d06395c7348e551cb6399432281cb044603fc178808b10f507be30b847d004e005c22e92911e0906ee01380172746120c03181bb008e119a0ddc0630906394c2738ec1082e13340338eb508fa1ce42808529022e06ec8d181ee8377022c03180671d6a0a7475b82f101fe17ec0dd86d30a96070ea68882c8377018c0338eb500b21a0c322829903863aca04fc00f009201140008041013e06ec2d580f30a02120c23e929101ba033c033806300b2009c00b802506f21aec10b83dd07fe066c3a094af108e18fc22e84cd0d66027493d877d24161ce43418645072e11bc4a28417027a3b8c78084691da50de6241847d004e005c1bc845d0c7e0f221bcc06309063b0426880950a5211f427b94af053a150c75b41bb808a003c0008049008211f49488379071e138426680f309061d041ee829d0532018c75b80671d6a025402c8eb305d606ea2a1c48300c6019c75a80f300b2529c09ac13508cd138623e838f06f2003c000848325221d041e483dd88061aea1e4c01708fa009c22e809500c6190414e8eb305d63adc16688fd0a6a23c21c7c0e1004e005c272949708b90de6022800f000201242d5809e83770b3444c813584460bc473b84690efa04f41c7409f81e6010404a848308fa4a44033806300b2009c00b845b099a027c09a8ef703763ad475993e70c160a7476288af1d6d06ee30b93e6826b11f4969409f88fa52b4013801708b614a427b4049801e0114000809f009206ec09a85010a5205c4033806306f226a475a8ee31cea022c1e4829d1db10f26031806702e23ad40de8157022e008c0a087c923f60bcc76b87b91dba07c40cd819d27d63a821bcc5b7001e0114000809f009206ec09a850102e2055c08b80590b6216f40f781bd01fa39d40a0888b13c647ec4a187c90f720bc40fa82678eca1cba0f7c47d004e005c22d84cd0a02045c03180591d82022c20b8ef71d66011c1118015103e12aa0e1c22325dd04d60b88157022e11f4033806300b2009c00b81c3010a01041bc8f2d1dca3b0c2838417037a068c07781ef099a116c2c38135290e1e343ca875104ce217a1bcc1c308fa05c40ab80630f8213340f78cc485ef201425541ef8082045c37c41c382e2055c08b847d00ce018c0e180c71cca394c72b808b0a0e0a741bc8e5a838705c40318ec303860a7478141c380c63cb4283808b00ce3b940ab811706f106ee024847d004e005c0dd85b108b506ee17b804909ce11f40dd809f000205c403181c3010a399c7298e750b6e222a0e1c04909ce133423e81bb013e00040b8800f008a0374031802303de3b0c75b8e530a0203fc1e481cb03863b1474f85d5036e064a1e4c04100c6019c75a82f100b221f4166846683df012427384cd08fa06ec04f8157008a045c007806700c607bc7338e571cb614041bcc2f100d90a9e2ea819283df06f40ab8045022e0f220ddc4df0f81012604f800102e2055c0228117001e11f407080cf00c60bdc0f782a706f20f740de81bb0ad6133427180491cc20f260d186ef1081012623e80e1019e15ac27184cd037a045c03184130092138428783c90ef62074a3d8e6a89c30384067856b09c606f4033806309c2395c72d82f101f6521a270c0e1019e15ac26681bd00ce018c02c80ef0f26521c76c82f528f63ba21f8c7010dfa16a20ddc15702e20a9c1ee81170bf618242e183f1082601240dd89970e2a3cdca6941bb837a018c26684e3037602fc286826b1cd106ee033806300b206ec76c87931cb506ee0de811700ce018c07d826b1cae06ec73443f1837a019c0318edf1dfa3c9417880fb0a1a1f221eec47d00c6330c27080e1019e534ca484379801e027c0f782a705ee00040b88157008a045c033806300b20de41ee8507082e0fc476f8ebd1dfa3c5417881bd01f652da1f8c11700ce018c02c804907e23ad475d92f70f2e1d54111846785323aca1f8c049022e019c031805907e2) (ReplayFast.packedGroup 6 0x14dc3d887b90d4e1e4446a89b511ee22ac11d812d28911ee63c885cb12f51ec63b093210b561df23cfc7610f3e283435386a3011602143c681db0ba61efc26d842d13f610e42ca89c68f3f1e7c3538087010a02244e7895d030e357c16d8cea8f3f28344ba879f26e61a8c3c688fb030e1ee23cfc6a30fb221443c6879311f6272c11d86328f27061c4b2478d810e022c0448d6d0d1a357a2e4c9390f1a17243cf87610f824c843be87930d461ec23e0c8290fba1f023d8c7610116021499084db0efa16ac3c889528b931d8439e8087011602143d886a30f921f4426d84d90a5214dc30d81e10b561e442e488d513864c740d347d18f621a8c35387be8f931ec435186a70ec21df499087bf90521f743df47b18ec223844b887930efa4c843d893188f271d842d5879313711e7e99989d48f2310e43c8478d92721d843c6877d264220a43ee879e8f831f04353895c8f83257435187b88f3f1e7c50686a30f7f021404489150f1e27ea3dcc085011225643c788ec8f3f1a9c506478d8f1a24e23c7c23b05a51e363b085ab0f1a1e3c3c886a30f271e4c2d9898a8f27022c04285370866136441188350b2204c42db88b88f23022c04285b3130614dc21984d9104620d42c881310b6e22d23bfc77f12021a8c484478f8ec2022c042843909b6208c41a85888f1b1d8439e80870116021404489b90d4e1a8c47b89b504760b4c3ed87b3104e1364294861b03c208340d388d48eff1ac435389ea8efb1d8404580850112277c35386a311fe276c11d82d30fb6209c26d842d087226c42ca857713911da6106861a8ecb061c2b945c98b9217044c1843912f51d863b086a30d5e26923b0c76113421a944f547618eca1d8435386b313491d96044808504760b4c3ec834306b91d8647986a512111d661a783888ea71b6c9ee872e8ea303dc35d46f982be00ec97c46ef86920eea364c10701711b1e28f830b0d261b2a35dcd490ea5184e29285cd83be17e21c7c039071d09b611182fb04d9165e08093048ae715dc2ed45458e2248f42a1c627006914ae3a586fa8957105426784aa89c30efc1f344698caa51ba233c10d094a02021e4c22f23490e3e07693cb00dd0bde09285d707c10b8628e85d50bf109ae08e921a84831a9431484b90d2d08fe3a49366828b00ec9e2413583ba0f92063c6c701ce1b22062c2b305c9027e16b804980aa02ca022c05109420202007c64725410006032806300920004007847d01ba033c0338027002e031402280c7197e3a347448171121e0f7435d8217013e0fa41ff819b1d1e0a64745874123ee18fc4518e4e818f019423e80e1019e009c00b8481090604d4063856b013e40ac22e83dd1e09031e23e8481026a0384067949108fa120424180c7026a019404f902b09e20f743a040c788fa120409a80e1019e5244241806501ba033c033903920563d540b882990d76085c14e903107d2066c8fb9044808b031403280490002003c022847d00ce051401d84810906057c09a80c7099a08fca4990391eaa0a7440e8d69208908fe063847d090204d407080cf292213340af848300ca019c04f903909ce0a7483290450a0e105c909821f85ee1db2063c47d02be03d4241803b00ca03840678067004e005c2b5809f207211743178641053a40c48228223247e1dbc3bd8761018e09049538f54828b018c02480651981031e0d1852a818b0124007804508fa03140638481026a00ec30486130c2a17ec03280e1019e1d0473d9465204e41747a780f502be0704376925904d504d603292911a89031e062806500c60124000800f197e534c30a860900ca018c74d89d91d12019c7468cbf08fa51947268e96818b0124007847d013e1e44032804900c6031474c847d0002003c04f9291053a3a3c0338e8d05323a2c111874101fe1404031806500ce3a3430b87490c163a6c4ec80c70c8a224ca3a40c780c601940338e8d01c2037c367888f1d3903160248065001e120c6a7409f80ca3a4c240848320b501260078069013e03142408483018e012409a90c30c1a453c0e58144826b000400780c50902120c04f80c700ce43d4022815b13c239fa024c001001e03142418739008a056c02491e110e6212c2a28134818f0124000847d018e243c30a87170e26173a063c049013e000423e821f00920114062815b10fe003c240803b013e045c000847d00ce17ec30480c7037a03d40a290f713c21e3c3ac41458bf60114062815b001e045c2868e72818f019c02c90c7214e072c286829d297a42c2062c09f00920114000800f08fa019c03180c702b21ce411f80c50c2a184c3048ec519860a7475a8fa71d6d031602280010092027c0638159047e01a40328ecb0c1a0fc4031800f013e01140008049018e056411f8ecb0c1a0314792847f1e65031602280010092027c063838f02b208fc76586170e82003c28681cb013e03140008049047e16ac2fd873900c6016414e814505c2335c3bf42e188fa033c0318017016e1ac416d86ad05c2265c3418f231dde3b4432280ff011209ca1c7c159047e3b2c30694c90e7211f407080df00d2019c94c86ab0d5e1a9434187210d9a197a1bcc1ad016908fe23e821f8e723eca063c049117d027e0248001008a10b404f8739018e056445e90c1018e03d4022803b02b2336a063c47d004e005c10f90150b56)) (q (ReplayFast.packedGroup 6 0x19824e1c1f901d126f607084ca8b1f163c4d7c83910a926a61c5899783ae04740c94887910e1cb24c7c1110ae1262611b91c2930704cc0f481aa92f720e42c749798e723ae2455c331115525c680086d51ff925be9f28e7892d704cc0988a26928b109c01887130e3a16a4a2d834f02a9008e0118c8092871604388493f8b0205449b0492f86be4e841f9490f8f560fca486c71308c523fe3a4861a919f1d2c19c82990811223e2a9851f0a55008e01180b1036a4ccc25984b7030a0604058888f119e0baa447c093111d233e467833324a923560988a4e919f009406f82c2911f08a444748b9866e0baa447c253111d22c63899392915f038c10e402380464cc2448c33105d5223e16180df0069221e55c91ba910b015c27d488388aa220613086428047008c5f482af031e12cc25b80931416221c01a855f0152223a33ac1cf01d1100619c852a8047220c0118bdd096612dc049867513ba0abc0c78401006a21be22a84fa8ceb12cc04989dd110e2e3c6318af9190e04cca2482371115008e44180230ce91bd612a86428047008c5f4466980022462200c2af031e221c01a811304c20baa011c2af031e008c25984b7012610044db866888030abc0c78023096612dc04986f510de22042b880cf0801220601184b30ab62202437c52902ea12cc049874b0ac2221c46f88b912dd1bd6157818f004612cc25b8093125e19a64438401912200d2011c885179a22144588093096622bc01184fb0bae12dc2008669119e21bc37a864105d5233e39d88cf11aa4b9445548d58662101a467c73b140a22ae12a82ea8cd31ceca0082c301be0c0401a82eb02464ad2200c8b10bae117c20086690cfe21ba44fc1e714a919a620088b108be024c39d88d50cfe19a43a744019162117c5cc92ff113e00bc114819105d6073c20088ab14fe3ff47e485fd1ffd22ae24f8172913f10b4161830105d608dc56781330b19221627d84b3096e024c0c782af113e221448688fe913f0abc0c784fb096e024c44f844b08aa22ac01a48b78002233a455c0011311227e27d84b3096e024c455818d055e0ed40c784fb085a05d425b8093089a00d445b896f125e227c46f48b780ca018c4878401080a09a40b988b6921f033c1758299080e16ec10b490d88aa00d4480c00112f12216049844d110923fe04988ab88be005c02b888b110d227e099887f236e164243fc1e9034919d643f8bcd10fe22ac25984b70cea227c47ec6fd0e8122e609988fc913f22bc2b892ff0bae1f4c2d4487983da286233ac093096622bc01185d7096e21e44498675113e2e6445c8ace91fb07a43039391034922e63928bbb117216ec1d7489fa5fe227a46ad3ff058618b406f8711024600d2117c22f060e0b0a44fc4930b5119d633a88b101261c7444f48b9826607a47e4489f8e26227a43cc8af066221e2458c01d00360b0c0718190915f034c06882c3005e0642455c88309f621fc5e68b99085a2b3c453c133114750542c8489fa7fe0b0c06f803502461c44334862c9127073c10d487f9106175c25984b70126063c157874110fe221c01a888f1123044c12982ea911f13ec02b888b86660baa43fc6fd10fd220e25984b70126138c05780a9110627745ee88878556063407448839106221c5e6488986162192011c30927d6076401180e8910f024c0c782af110b26dc01a48839732220c0c78be8910722040c881cf159e04cc6978d2b0bfa3442440c0930556063450580e890ff019403485a890fb0c2c3664879881a10240e783a9042d21be38e874e90cb199c368454781f2151a430c0f928f1217e02f93ee818b1a9c0624043808639da42cc1c702f5211e38b94509083057c943483581f621ba414c06110c112ae27f84aa85c3076c17042a783b60a9a04fc105013d0f7630b83dc903b010440e48238e9627ba32ec30f0cb9207e0ef9202902f075496c47dd873e4d723ecc05d10bd1f5607688588f930d241dc47b18d464d4a2e9c1db0ba51e4634891ac8ec30c1c8b445c98d1a13a416d84d98f621f2405b422b811602141158d0504561e4435085c90d4627c449c876101160224353890d0476257c266808709b241ec86a80530176061c4e844d984561e4435085c90d4627c449c808b0d4e243411d895f05721df46d2422b8f220214044868d19ea1e4434686a10b921a8c4f889390ec2021404580890d4e243411d82d30fb6209c26d8435131e10e44df895f010e13644e885d520e608ac3bec05304c9136604580850ec2022448682d30fb6209c26c895f0f6613342df877d0faa1efc4e847d5810e021404488e30176069c02985fd21ad1f4e333867f08f51f4626384c50aee106c2ca47c9803a007c15e80e709891aee32386ba8f83061c2ee47bf830e1ee62ed870f077d1ec606980d5057a00cc26247918b9224e43b0808b010a022450387910d5227ac11d82d30fb6209c26d89cf085a10e49ba89b88f3f149418580e88f2746cc1af4791940e1ab448445c98b9228323c6c5390bfd172649c87610116021404486a70d46172447d89cb0f6208ec21c82d30f72136a2e4c9390b921e34353879f0ec2133439e808b010a02242ea87931bb234143c880b90f82040c08283b508191ec635186a7010a022447d89cb135a08ec99487b08f731f74414479192721d8435180850116136c990877d09b2) (q (ReplayFast.packedGroup 6 0x32047c88f1b07a53e46640813b030e466c78a8b451f2239d45cc4f15830e0eec7808f3e827704ec64f43d3830e0efc8cd8ec50792061c1df823300660eec1e993330afa17d42ef8f15235613127d2c3a9268911e623c865e9e5b1c947964fa18d5613ea7c9c39f06cd3e461ca91909eff20143bc4f7b886a3a1a60bc439086e305a7bcc0ad036d3dde098835e90a321444244f7586ae3b1209dc13b19013db6355890c8277061c09d93330afa17d42ef84c5003e317209dc1870e261c74a0293330afa178c2ef813b096e3d9c7b08ee89ecf4ff47624f61815a06d27aac1872821135e29b84d69e9f03942b54f498afe1c427a3cc5d1e8701540da4f3f877e4e3c1dd4787863a1b6218dc31b062e1e1a013c677004d3cee29c919e804f009c64f4f398a3a1312013c027030e4ccc2f18c8b03623cce0f087a69e6321c4429864a9e5f14a42f185fe9e5b0e748e340278cf2009a777c39926ad3b5e0f683f2804f009c63f4c5d836206d408180b698474e7c1e48759879e1d62258c01d0066116a013c02709624d044198589188e10cc611486f888a190a258ced718b9009e33c8f2d1e6646ac38a86af267a3c9401393330afa51642fb85df0ae212dc4378eef07a227bc07440279e5a3ccc99f8f37004e111477783fd0361009e3578715267a3c9479b91ab1e5e3b5c321802723360a6414a870f1dd212c420382050b9d12c61e883d301d212c4798486f8d5e02b44374f378d5e007c056845514313cd60dd8c5e9e67061c6404f319e6213e421580a724cd3cc68e284f3096203a2797c70d0c423b12777c3bb077a00841aa8eee9e5b4cfc795c6730e9d3ca628b84b309e53c960468093019a036ca034f2380022292010c08f00423bea790cee907713c560128235056a03a2777cf151ddd3c6e047802b1d89009e06780e1004e15c42794f198c4209243214f17a372500c0da4f1581be0af2782c40b05221032781cedf07763c060e981b09dfb0a640b94efb87760ef40488ee89def023c04883bc9deb033406b821d28253bbe774803503063b12775c0d528053ba61aa835700693b96047808d03693b8e31082349dc314fc8ad4edf836206d4081821c9433286427c4edd863a0fb276cc3b90f221c4276bcc810aee1d940c385df0a3a1654228841b09891d6639287588fd71fac1ae4e67879e4e7c3928e669dab04cc1af4ed38f2606aa497c13303d20c744974ed1a8362c0a767c1550b51008e0118c80972707a43004023804616ac5c94e5b91ae28c25cbc8d715252e4e33e80231da22e4c5cc876516061c5c99e86a90d5a15dc2548c55168a325404c823b0b2a10b472d4b93804615dc7678b970ce62e4c751cea31d0d3b3e01185770bb61d947678c8a9da3008c760876519162e642bb85db1d9f05d46088c9f16061cbc43587ad10fe04b4765c5b1152d0cb619682a28c4f1c8c31387109d9302b422984fa9d8b0efc1dd830905793b0638b8ebb8d564cf275bc5350bfd3ace0f4890e9d5b1c341dc4eab869e211a754c099262d3a9e390871084f309e431382349d4710b42ca4ea1869e0f641dc4e9f81f609ca74ec5771d37015c2ca44018d5a100274cc31504cd3a5e1f283b89d270d3c1e04e65862a39924a2c5bd12893a3e098858a9d1b10dc2c44e8b80ae117a742c43926f1369613e8da49d0700cc15e402380463202727c12f1485008e637802326662c0c35586a90d5a393a6a4c71f07360e22421c84310d12e3e11d94488cf70f0c8e04023804631ba1b1c33f0811008e0118b8f06c619ec6a48b028cf712cc0c387bf0bb61c2c387919b0776190c18484e7057a06cc33d8025288d3a061a78e7f8e460e326a4cd4906c619bc64f4e7b8bae1c4273bc0e304290d8e1b19333160539d611d91c29ce7061c729467b814e06d21b1c0231732506c64a8b45047604cc64f8363026625ec21b867b1865399e1e48e669cdb02540d54e6b867e14aa734c55d0c35399e1cb87589ccb07841f943418682497a51cc1e903ca28e2731c23b2945398611d8e5fa70618d272dc4db288218d272bc0530175395611d835c8b1b10e42c64e53a2da176a5c7cb8f18dd393e5cc8133192a315421c897b284a2d12726c51f01d137661a783cf077536963918758971f19f464f8b8f0ce64ccc5708cd715fd2e3e5c78d698cfa327a5c7c67303362e3c5cc4d49a8362e62697c0530169349619a82e49a0b10a431640238ce6008a67ac23706b933ae289851f0df52e0e2c2818f0bb5008e637802317062c0c64a802317323154453c439114d336e28984c492f725ec3f74cd788723a1a5c7c72d171e21aa660c53509ad146e210851b09892e3e419858b0b1204cc57f843915c12e0e0c385db0f72161421382af098a463c05581b4959f095417246f588361bd255cc34f07b60ee2432c3b903b2064a011c0230f72063443285d71572019403480df159e0ee49b083e4959f1ee403480650bae530a55cc093004612cc3dc818d031e12dc92982e505ce02bc122803490cb12cc99e83390e060b9c1dc84e307a221942004a8983d207945444a198996144c27d489f913e2b4a507c0e507c9282e0f48a229407114c2ca4a018a7e181a4f7c00113252646000899093c700bc01882c301ce132a4f0c1d907c526f601783e0804f009c4de49dd8e261d143a049d9866a0baa4e4c42d0a52) (ReplayFast.packedGroup 6 0x225a76cc703219e259a405c1cf10150d8e1cf83628ba70edc2e98ed88ba3109c2e884caa557007495552d581ee48fa969c23722cd41ce8398034a59f12ec3e050c783b6431a8eac57d2129434e1f5906d85e64752080c0330056009400e8f20809b01340804e7b9cf60efa153c6a705660ef41dc870d02460a9c34e4f598c46434a49acf59126a41b2837c55d09e53f1635e930a9f7f024418591ac9eb3068c836419d834606747ac4fb985f609c235dc50f0d753dc618582c29ebf3d7c0d0819d1ee13d7e7af81a320dd3d167df8f449e7b3ee479e4fbf9f9a067c7df4fb99f72067c7e2506d9ede06747ae4935834241b2488c9f7122208ec49a4071807a01c20f9c1f30fcb1eec3f252cba7fe0aea95ac1d9076a4bca959c41f08b94a9e9ff91a6a5430bec426529981a203942b64f5b83b60642604c089010e3d6a56cc03300620d6491e4a5b9dbe07440d8487b80360202006c00d002621ea513ca271812296c0f38ad8944f289c57e81e51521289e0f681e9144d4a4628885050bfd47c635191f086ef017402f8376a51b51c415152898d5a0b92943c3a906c54a1625d85dea4f7176c2ef851d08363f7c77d526f81ee52840394fa5840a3e922a4c4ff0a9149b602b8264a4cf417c1b344298e16176c2ef84291e71497e35288b099d733ac35f8696a4b307fc1eb8406a4a30cc4062524f89821762925c399040a101a1c9c393237d49261c992e0a453015c84d521989c64e2a8aac5090a0614448aa475185e21d428dac3bb0e060ef404887410d4a1acc8da5213856e0aac01351fd839e023c08891fca413073c0c851e783a6479a903c05b24910c1e048830701d111ae283841708d50afe15f82bb04661a5a8fbc1cb028d47d640e930f0fb121f6349887ca3e3187434c51eb81ee01ca8f4c623237146ce0c3870f077506968d981a4932700044c944c58d261312365c0e101be1a1c36549938b76264a8f0c725072a52028efc70d0e0a0e328e6cedb0c8e3c2a8e3c6b10196190a8e0d1b905663ab28dcc6a7264d1f2e11187cb04d91ae60ac86b8a1a71a84869488381624bf23b4c74d0ed12186359888290bb1abc9ac404381e2010a008c6a52885000e0ae88610906464c42e801100064c1a8dbc08729810cde9ad8026864f0cdc19380e8a35f0d341b351ad8222487a8d5c2370c6d46960968798a347084c20648b9814a22e28c1c0e301ca1b328b4c08d012613e28a9c08f0126177a8a8d38925c613ca8a7c151071945360a4838ca2971c3c9af5073a05e41ca8a4c0a709ed0086047809101ae03649678020a1eb3ba401a81830b0243d2080c101016d451e9da81b6a28b09dc11a51398f4a1dba894c39d1ffd449e10681b6a24b17ac1f051218d5247e288fd0e114a144762ec85df2606076c0744f039dd23c0a88dd1c31719417622b905c9e0745747818034915f034c457510f839e0f82881c34f1e9143f62a9943ea1f700d40c18efaa1f315fc21550f58296049a7a4c7251e9143ce81886faa1e30ba41758329058543ae0e98f3e87070e0c38850e78d8242d437d50e58bd64cc2870d49b1d72527c73c50d788f617e42d450d5888e15e42ca50d38d7a1a624a1c7211285433e0478091077d26f64de82baa137024c84d50cd8bf20b84863c1df07754306817883a9d77061475d483b8afa20ea85fd2750bb942d618083050d3142c618082ba9e9f03447a750a386920d9a850c1d7213b04740aa509b883600d284bc3090585425621384c28deb187437a46d186221b420bec17d036207440935093a18a3ae2846c585030a4234848cf390bbd42362ec85db098a06148c750838302176a781c183024e06c40b48f028e471c8c8178710a103106482f507781a603441f150738e4a250a834c69d0d820aea82fc34b069a00d282ec447201540be1a8902ea0af0154942505386f61c4281bd03702e605341f050438b4e166c3885037829605ca818c0d301aa1b4237ac6f50d3140be1a98034a02f145c2b5501580be52f2809c1ed20213f8e7f18edea02314d4303500f830a177a805d43d06d20d2c01a50098e4a16041a98710a00f1c948e35003816213da7ffc14f070d3fce9b185ce9fe3054c9b04fef986e14d462c4fed81aa039410e49c38406270a7f4c1d307c53f8e0ea81b08deb1874353869d0a3e095417286e50de93f8605281b29d7716142ed47b98be6054c2d446f585ca19948bd46638c3a1a9c15986990cc61bd40c387b9077a0c440ef92ce8deb1bd435382b30162095417446638c3a1a9c15986990d3a024c7f086f50e2a3f74159861d0d4e1a7434c851f1fb202c4a1d8ebb05d245ec33186410ae213ea7f0cfd90e2a061c3dc83bd267a462495e866313dd1bd6159861d0d4e1a7434c851f0dea130a7efc3d125953f7635391749fb3029419b82e691df00044774fd7830e177a7eac0d301a20f927e9c27707193a0e0698e829fa30e7c9a24fc7885a3a1a59bc439166d3f0e0138fc199022e6e2f59332968f2d1c11d8b9a9f6f0a141c64f1b87b20f6c78d8027030e3b148d7802501d212cc2f687c0966f10dc60c413b8abe15440744027804e04ec64a43d3a8321fc41ae823b166d04ee09d83d31f6b39d45a243d387a60d245cc46258e421c442a1c6250a853ec60c383ba9f5b110c2ca4fa7872e0d8e3a583629f23091c12b803487a7)))) (q (q (ReplayFast.packedGroup 6 0x4632991c30b0d264c8a89dc0f12756026a4bfc97f2275282e50581e703da2b52505ca0b14ad54469a491c8aa1f213ca2546d9885a162235bc3190d6e1b62a86c3150a521b6aa85c5e30ec954268b08026aa0f0cf4104840eaa0b12642345503a88a4d02a80c74b296953fe0f68600a9fb1acca5a53dfa7be1caaa7dc12f268d53e6103861aa9571c54a5554f787864cba4d7c9af0c6153d638b935a9c9b39341c34e698e9239a20f9c0fb03e52b3e3588331159d52463a59490a9e7537c8ac83b8a79f015c9e78264a9e3116422f805509ed3dce042805b01da3dca9fbc51927ed53be1a78123241153b669784bb032953ae88e84bf01d2420e2fb9082a9d3061c62e54e78d3a1a5c18586cea9cb043c10e54e3857208d2852d0a52066057476d54e18546537e186827ea9bb0f3c1a79356a80f1a8ca0354658afa4d3a95cc23b27314366a39870b2509434693f92b8a05b434486c836f205907ce0f98834a1030cf42075059894615a2374c66d13dd000e28080028dbf1ba436f87409cef1874a3986af280e0044114805305b251925c0c069210129f62699058947b034c73b4a21944229f40978133147929f653e812d1701536608180b8a96312ec4b491a109ee1c3495fc055257d11ae240846aa623503c28094b088d74c4423554d780b60bc48f7500784ee401aa6ac39d04f60f547ff54cf8d5a52d2a66d33504be51faa65c39f214551a62c2858322dd2ea63a4938c974f1a74174851f28d12e8e5d48ba707022e8a2f7c5ef210525a635289688f031bf43c054c980660aec160830b048153163159472a9833be488c8485222552fe1d2836aa97b1a9c15982e8a96f14e436b54af8d564d6a4ecc6ad04a62762a56c3cf1bb204741cb838aa94b1af48f452c38d824b0aa51c1e5265d097612e936e9c9b024c033830f1c99528639e8408a93f413c7fe815b1e1d4d868a59360a92f076c1f05495a6be0e1c1a7835307c2073c1458406a6a31d349a85493932e4d7aa48c33908114c1e311861d0d0535263a393071a91523e0e78216a5671a843d892b30d2d521e089917ea9030d349b8547f8d62190aa3ec74b281151ee35a91f0a35710b48d554798d4e0acc34e5477806a18ac15c947389764b72a36c25d06d1519605980d3020e468415e5463806a45747d654518e7a13cc27c9443820e02caa06c0ad08a613e2801c6b320054fa6386870507113ee628181cd10991f6618893e88f3703eca0646eb86de1f643cd8fb8860b0c143758344a883138c9c3801f19b54b7e07e92dea86b015484d5427818e1b3c28f869ca833023405690faa82b12d4352930aa827139ca01478580b61e129d6c03d00e61db43e793aca7d70bbc9f54549807e12142a454118ada1e042b8540f89064fb2a06c2f52419502e98a8406a80f1874321505382da05542cd85a720a5124620c8490a80b1a9c175540183824fc290fc3eb03e901d60898074801b002c006846e8f7b1ef42f44811a41611aa3e6c50505fe48321c1c35302420e0a03ac305243d001e3e691ed10221db4236800700e94ff60b49216a7f7007c04053f988fe4b12136c36f04d94fde3758570a7eb4ffc161520781f2481a2f3c1c10bcd4fce0df82f310994fbe04482f924194ede91e93b6901f4f9c323880f23ae51ca9f6c0f900e54fae16383208ba314742e853e78c8e104c287846e83e70fac0df81f2a77718342d44f418ca6503a248c49108d1210e05281b68c9b1cac421864c926b24d47a04a9d8b4616643884a2d92d62a0a514d02f26bd20be4178a29154204c454e4a29825a04bc584482f945a285c0998a288a9303e4417854888c3015438a871708c1070e26781c30a91118620d84608a93133c2a452d9a7760ba2727c6150b9d2bae02a92d8956f0efc0ec83b8944328845758131156d25ae4b58e4f15794f8619a93dd846e03129edc5f9217e03a29ecc12303214f4600e93cf8066117a753c5751d4d4f36049809125714f2e29c8606a7871abc9e153c5811a0244a0553c388a245a2455c6b111554eee00c802b27754ef6046809124e14eee19a8264a17f036c06b8093011e42fa9dcc08d01221cf417453a98d4e4b1a42cc85912cd4dee049809128d94b3604c84dca4b70234048940c9feb4b2434d4f6982b63fd27a2c091011e4b320d0c1a11ed13c7678e8f989d5f3abc7a24fbb81b6036404980911f752166048808f26f520a6414925b10b14e8e9c492e309ed4e86356890c81971144065885ca72700c42c18f5b8bbe3d6c2ec539185ae0c0c1df81d901d14e3e9c582af1e414e2e01a818f1df54e0e25985ed0bb14e0630e803105660d5c8dc92bb077e147c0c784c2a6e7024404992ba91031ac422b8880a6cf0acc062935d85d2041405a535982520d7a9a9c3110d3148b628f92a88fab48b43ea4143828601ba9a2c4831b414ca625a8696a64f1c54389827d0d05477632f86828287045c8ee8142a63b03e407b8df4a627045c0a1530f830e3762986c4e3020e144c2b6530985664e7a983c28b08114c1617e82f11bf109be11182f104dd4bf614c8ccea4bb497403a446189ce118297bc4ed20412026079846b09a22022977c1c90bc94b8608782ea94331c5437f87170e7e024400c802d011a024c06680db280a1a7422f8a190ad54b6638a871724f92bc6578813115754b5e38b87191dca) (ReplayFast.packedGroup 6 0x3af202cc9e501ba264c067821d12e607b40b089ef00b2056c24e8fca82c325cc4f281ed01ba264c067821d00b201a403181611d623afa0b0c9732b0a018c3978875100621cc42587a113ca07b406e8993019e08740b0805902c63b0c0b2811727f220348c994ff095e47da0b1c03f082625ccac2872f10e6212c4f281ed00024c443034161932600044b980dd019e01a403380632b02279410e81ed21523ad40b090ab02c6429c01f953082c712744f7416193ca561405fc52926950166033806500b227bc4c980dd019e134c0b1902280b325cc4f7843d0a0202fc06483dd0dd20164ac287270862264c45f80010a8e21cc3d08161007601cc3b691ed04e20db41d7895b0ed60d241e18fb11399151e39495848a030f7402c95851326000406e80cf00d201942699581043a40a43a8872d246225ca269c973087a27ba1eec97313de10f44f7899301ba033c03280631d12058e2d9821c80b327bc4b9843d2b0a25cc3968875100621cc3d088710ece10c40cd899300020374067806900ca016400b816102c600ec1ee9029043a485c30685fb20c2418c07c850327da151c3b6876f0eee13343bd88310a9a3bc404d86b71ea248141bc901c87bb03744c980cf117e561439688730f42058c0b0803b0f0a0874306921713de0004032849d07ba419c82d850d053a41148f5876d100e4b121eec0dd1326033c45f958512e61cb443987a102c6058401d86470f0a08742fd860d07ba485c43a880310e21d9c218819b0dd20004032801701f214049f685470eda1dbc3bb84cd0f9e1dec418854d0da63bc404d86b70b92134c1bc88d30d96481a469c08b010e407a365d58512e60194a7b901a8b933c7c03286cb1aa63d5c2e4903e8d97019436586c71a761d023c2c9ef00020194251849d205654c4813443d83da16cc4f2443193de264c000897301ba033c0348063042a16e42d685b313ca234c0f48785117a27040978e711f9a19e4251849d13ea3f3c7e58431087a4c423c2c9ef0b662794469897303d203740678993042a0004487872d10d621cc43a87ad1096200c98c8b930c0e0fbc28180ff05e607343c248d393de16b42dc899311a623946c28895268d361645f88cb198b0a649b7478580d2018c6c28785198956363878594a89b1ac4a5a49b78bd651324d1c25106d125464db80c512a125364d180c51299562e05895838d660baa45fd58313de16ec45f55898e1e1c249dd558786923ec2ac1d58304d15616abd8a12ab0703740678157043a56062d989eeaaff16543878366aafb0194031817321c23c8aabdc68113dd55e62948752aaef25a4385934e9fc308247f055758e1e29f4ab9c2b9077d55c61599355077a1c341a781df240646e2ab7c711076e4b2aab6c28523b955ae34b869d06164b2aab4c0e707cd559e2a9856127b550161719405045d19d60478674a0e71cec2074f63810a022c7b15065a2ba16527a4cf4920e53d4e3888a7d8b0a160c01a44d389a629f47a984d520c9559608783f906894a5630e929529cd54f6a3c851f237144e630e953c82ef05dc89c954c891f123c9c455638d4e18ac15886989ed33da47835271856649c2ab0c15b1ee5131628f84c4aabf063caaec585024d1e7e048879ea40b021c90245c98b921d02aadc1d907664f628f7c0f700b60bd428791eeaab3034407285709e5f4684797934ea663062c2fb9330aaaf18a4260869e8d171c2c34585deaaab0f7c7748f3eaaa7036c25f85dd0bbe4624385869eaaa307740aa554f8c462a72aa6c03b01ea057c037554b82aa074485e554981120bbc9065547822615c2aa2c089010a3e221cac395237d550e38785790af63e441b4458f8872163ca10554189ee54fe02484f2aa7b0954a3f5145856218ac8a2526986a649a2a9dc62b0469065e0cb8195132e049401880e508f616a2a9cc1db032954de29c86daaa6b053c1ce935ea403010c90087c2aa6714642b8553188264c42a8fd51f032a07649ab552fa05e00d4315884694372d6c2dd8a1a8897112ca034a818f2a1ae2516c51f098525ae4b58a2d15022bcaa96c2ad0d354c2e0a88126a52b1b149854b8796c22b440998bd095e3015c32092948fcb0914129803483eb03ec18f87e503e92a060968b8894832904578812f025a2e1a520ca81144a04cc520552b8432447aa94cb03283631ba545cae528363112525c57d1126086c2fb85da9437292c56581311435292e099812d1495282e5058c0515f20794545430fa2b209fc18791f0aa4f43942f592090c3554962d09523a5fe4cc2a90cc6d28362c02a8fc123032d54269499508a95b0d4ca565239837a48e2753c7171d4d4e4e25b939299d71a84675508d805e42329fbc11327ed54763a594cea7f314049fc549d8d665022182c11306094ff60e893fca5130e94a16506f8d5641ba90cc3392511479e18191e68a27144c90c487d8a3e21f2365d49d0d950c1e0338306a4b30e6492c4021805a00827e2c6a11f8930260428c088333075c0cc52f7820e4bda866c51d219944762be911ca0d31a8483450f18d5a43c24a2c4211289423600d908ca51f006c947402180320082873c6a121cd1ee639287b88c4f0d4431354558e9a5152447c6ab111d0de60818378aa3751c42d89384aa3301740e48788aa2f015420d84e708b954560ec93c8aa270fec3a053ab8baa)) (q (ReplayFast.packedGroup 6 0x1aee6199465184d0cee61385eb0d760cec613857d187230cc5e08c27170630849a685d915ba13043a293468ecb0e948c84745800226545e0813316de45bc9b746bb8002309c6198995178230c435d84bb0d4a4d3c2ee870b0b06063496e82b702761ba6a7891a08d77308419d8c1b19ae30e2329c6bb076a4a122e0c5c10b5e194a346c52524e917062e086770ca5170634685c11866309c5e0806909761aec1da92728d771a9425d94730d36188c95e468d8ca616bc2e08bc1184e30cc2a686530cee01a22a6d34f259e1c2c2a64069986230846168c37183615a422c80688b83309c2f586530b82194c19dcc211782309c3a28c3306762b7438989dd25261a8c3538c1b186211645928439013233fca6c86c90c35194e61c83c3186e30cc5e0868d185a194c5b786bb0bc61ba461087170eca2b743b58c310d4618744438bf10f061d04a8983f7238635fc11b87990346501c42e80c5286e33ea3b5cc270aee3a8c61c4765984e30b42f186e9184215dc6198bc1030e4a1479d8c1a8dd3309c5e0934702662b74799948a8d77194c5b78c39184e2f0435d8c210eca2b748d286e88d77194c5b7868d187230cc6138bc1268e04cc56e833b29160ff43a746538d1a30dc35d86528dd316c453446bb83be178c5e08c2d187230cc613886d0cd22124618878d0c3a306c25d896928e614941da92748d1b309c2f5868c854b025415282d08d1b30e46138bc10ca62dbc3468c210eca2b748d285c314d11a366138bc1268e04cc0988add14d2081ca4546538ca62f044ca8c27186630e43348c3123e20ed434685da8ca72f044ca8c2718660d2438c8c390cd230c430e868d0bb21c4425f865325511a36000946926dd19a68b3823726dd01a629c80688a9b12eca3992b50bb9140660f8b37185d0ffe0008a7d249e00d219dc7c11ce61a343df42fb80021174942818f28ed0b7e3888269800249fa108c7711035038612e806481bf029493840cf854a51ea034c4391c59019e353874080cb00043df934d055e29f2031d10f036d009600086ad01620ba4ac5832906764e740da86750aa6400c25a851d09660094878936f0045009601782af221d0006abd8000802f46f442a4001802e12740004017804a0a74012801700b30a541b540178002009402c833101be19e400b88991166226c11d8068802f00042518679004a0a540678059066201940318269293e08344f2806729761ca443587e9126e005c012805906620cfc06f86e90476242c29c878511e1019e032806700b2009413483f9070e40b43b5894680d3037c45e91c31135005e2d68001800216ac1084001819e084438b899100b20094198801700d20e7c1ff8a05000223bc3348e7513021abc16f81b680d326440128059067e037c18a806911762294a53875280d30004012805900d20fe4134406980ca018c0348f69208d01a64c8806500ce009402c833f131a0384aa3831500d2018c280904b20663a4482782fb01f21aec9ef450193ca01940338387127a009402c833f131a0384aa382110e2e033c031836f214a43bc202853912ee54244a5421181be173c06f8f23019e26442a68059041a09a2067c025052a016406780dd873e0daa067c0df004a016410888bd11ca24cc0968991019e0ffc2d989e503ce3442067c0dd019e09a42d982168423140406f8f230b5a140406f82111135140649b85010b5a1e82280c0df042322543cc40df8b6e01641d485b101be16ec48040df81be16c42dd89e50e5221ac41985010b15037e2dd8990804b009402c84a30422037c4038547213e173a403c025094626442a685ab213d037e10880250946037c4c88f230cd21e868d288b684230094251852900b21e840f0821113ca4d2c4c847a18f42019403181728f430ea402c44318d5e45d206fc02500b20e7c06f874d0c2a103a06fc0251426128c4f280590a52038406785711fa207849a5402581be10c4012477784be0baa218c0590e9a01a4032839f081e56241b340df942600944f291e100b2037c2f184311f25037e02c872910e6212c30081e12996016406f80dd07ce0e7c2034025942627bc012872b10d620cc2d689210b1210b433c892b087224745cc91a1124d1dae8b389408ea308dca5c46e98f4226ca012c9ef14261ba4395886b0b5a1fa4427849d004a26cc72a863311ea08dc4a840258e5621ac3a887e9109e01640338063002e00943b587770cc2099415183a90f0a1e867bb88b28f0b395447c91a1120d1dde4cf86331caa08dc4a688f08ed71fa4742876b046e0d8409885bb11651dae02c806700c60a8c1d4941f11651d46395886b0fd21d4433c872b10d61fa446d8e551186459c11b88df018a232a3a8c35d11ae3b5411b85ad00b2019c03188a907520a8a374c67913dd1b2e09888a28b931aaca5a454d80b200041d4839f1e4624648d2897d116e252c5cd85ce8a8f1d34907450180020164abe81e1040a1e9c4c285e30cd210c41b344d3ab1a0da2257ceb91e2217f4787443d9cf23a9472e8f090f6e3c42218c06900ca531a1eec13d039a1daa138d38d004d0596353869882c71aaca3e41618902432a02cc0591326228406e8993019e27bc2d9821d00b25234218405993de16cc02c40bfa3da1db48f5405992e656144f281ed017e05844b989e503da03744c980cf043a27bc0318059093a) (q (ReplayFast.packedGroup 6 0x417e6378b991daa2c0a7efc18d1e7a177438790c69e7b06342ef41a18d5a3f7c90c419d9e7a06740d0906a9eeb063c7ba505daab60d9a767c36b04ae2402614cf570afa3aec7674a6591763ec24c5c02717d1261e069821687fb262c4c38c2917de06ac5324127830623e40da83bf0362049c052861707fa51ac454505b9fbe0b9282ad2f705d5093e127883e835305d40d4454184b252fa297c6070a8214bc8e74c2f8e2e30ba7a4c5750bb2177c7a485f727b1411e8c183e6831727340c585dea08b0e94851503f841a009a819c0a909ed40be19391a2a05b23c40db50298662151a813c25b049200d23bbc6b10eed408e3a794aa9dd31114774501fa76254ca80ec7150c3a402280dca83234a2bca805cf3900453f7e69782e69fa315842a980e89f7f4e2497184f49d530354072821a8f4b46c480441ab8e5a21d44018873109621ac3d681ed2392181c48783ef0a0603fc0e682f3239e493491980991d521e940d5811902f53e9e19a80c49f270f3c7d34f91803602da7b4c5750b513d5e2be90829ea707ec20542bf857e1a6a7a8c57d0bee3fc27a4c7170aee1c4279dca8b16f13cce15782e49e470f641ed80e8870b1c3c1c285a89e4313cc95f84f693530d3c1e789a91bb13c7e1e7840a9e070d4c8a64cdb8bda17649c18769097a12fc66d4da5879e0e5c6d24f01843235fa77dc3d701d13ba645f89c28c4b15fc3124ebd8426420275ac23724a13ac6055845c87bb0f748ec4ead8752173a751c8d312313a261d48d849ce3188c75340e1830e0d24ac380e103be3cfa732c1d310c6085a723c4c10d2d26ce77289b29c7f0cc494688909c5b1d349134e21873e50b26c2c74d284535ee36186c501d134ee9ff82c099ff09ec1894271a99e1c5c1384c398786515a618c315018930be2ba8624985b049c5018034983f034c9784c1b864a0ccc0744bf181a645f210ac0d501ca08520fbc1f704352e4e0bf832690130104404406380c606d20f5c1eb23a12cdea86866095bb0d7411b8ab493470d244d14ad995b2117255ad39d1cca562a54ec3152b1529f60ee85a894d3042c0404a5ba142296a514d18528e206da4bec0d701c603940ec81d30ed625f427781b2942707647804921867a24824fac10501710006000957493df0004832479f80021e7a33ac0010ce927960008f52939b000453e49c380023d224e0c0012a5d26ce00095428fcb00043f2499f8002554a4cac0012aa9264e00094ea93230004a8a434180020d024c6c00121a12616000900a93030004a66497d80022ad22a1c0010a851896000862492ef00049614973800250624adc00123fd25460009434929b00049db494b800248a203ac00100e91f6600087d8928f0004a314941800228a249ec001272124de000938e8e470004391493380024e2a495c0012669249e00093da92430004930491d80023efa48cc0011e410c9e0008326921700048d64907800249ea480c00124cd23e600090fa91eb000487a48f18002270a477c001223923960008f0291bf000484d48db80024302469c0011fbd232e000905e9187000482e413b800204ea45fc001205d22f60008f909177000477448b780023bea2a2c0010a8922ce000943891530004a2348a580024952450c0012791226e00092529133000482a489580024cb2443c00124c521b6000918890930004932432f80020cba074c00101d115560008554806b000401a483f80024572418c719295d204611b8764901b08fc5d48fc2900f10e452e47c986920e949ca47c1a2c24a4c7e147a18e324e323c2d2f30bb91dae00080e525322ad23a2c00101624e74330888323fa06d238dd3bf0361052e30e871512d21b84949406980d219cc0a5446388a60bea0a5c069184e052c61986a10e2e15dc6188ea308c630e2153c70d069e207c34c414b984e15f46198069184e0a9c6188995178219a4216867d029519a60009285031a4d3c25d86a120de46842b0956725860adc34d465b80024a140c7934f09761a841da90d10d3646242b085d3814613da2e0c2b31d5a51e2153cc211862306c21c8c3300d21a84486814b9d0e30e2034c0011782309c61985c100d215dc0a5833b132a19a415384c10baa3bea153c0010aee187419d86bb054e1c5c95d87b10bbe0ae415b85d30a4a063c01a86cf0cb6111c21546bb8002061c7aa84c11df519a60348c270aee052c619833b0b8226545e08b8307fe0d5415c83b88677115c2ca414b80d216bc6188c39184e01a42bb8ea280d300042e08c33184e26545e080690c3a052c25d92dd0ed60ae473b8455088a29f401a818f2509052e034833b185a30dc60d8539029619dc2f18c2d233e30e20a5c5c1067615a46168c37183614e471080691c8e073433b8c2d183614e46198c21184e2f0461c85cf26662b7433484c1268e1d141ab814b2abd19a6723861d0e2a4aec71f9277076e142454e85e91c6e204441f4069984e15f4610833b186201a435d8bc11866170461384bb0ed60a9c5928add0cd22dbc0998b8e8cd32f046138c33067601a461b8c2d18621aec2f186690b8212ec3b582a70e361c149428b2515ba1c4c35287c924be174c5f894b103d20c748c094871af51c6e942871309764b744b482b72ade149438d86ce8ed746cc7eb4669985a30846138bc1187219a43d3934716de0784099948b15b9) (ReplayFast.packedGroup 6 0x97c070824b0eca2fa2125c72b10d61fa41e98be901c2092c103948b1901092e1258aed04bd092e125872b0f92097c5dd88710ece2c545ee867317ce456c29f8679177d1f26125872b10d61fa401383d3a0be16c4070425f992a038412f8be90e5621ac408939884bf1cac43587e9049603845cc87c904be0f4c57f8ed50b8631a21e9c72b10d61fa473a8aa71daa16ac597425f84be081ca4583d318f11f26070824b1732097c395886b0fd2009c3e48aff1daa16c463447c99cea2a9ca0d85b1165d097e395886b0fd2288c58a424b81c21f2412580e10b620976395886b0fd2417a125c0e118221cac43588750fd2200c4188add1732097c9ce820703c221cc425886b109e092c5f18bdd0c0e27249bc424b84be4e7410381e1016206d412e818326de08dc1258a390a52181c3198c86906320c44d349bb886601a24d3c9bb134e2ffa4ddc9bb01c216c4637872b10d620cc60249bb937603842d88a57187d26ee07085b10e5621ac42789bb190e508463149bb81c21cac439884b1376335c4f68c02937716c44dd8bfe983b061c2144c058b1210cc33c806894af31344d3872b10e6212c52b9081178d300e5f1908118f12ffe395887310962fa464090811915261629c94b727961e3436d929105ea07048f1486f81220234174425f84be1acc1b489850e1a21ba4c2c25f285e0da44c2870d10c12fe697d836697e71ab4048808d25b20b9a3b2c2590ec9293e47c8a4f00692fbe1a086fa972f10b49ba4981a85e097c4c0937121aa115c4654b378e1a53ca57cc033066a1f943568f3295db15040704a6594ca0d9a570c577212215ca56dd0f506d52b560f38b1c952746340114a4f8306284c4ca4a398cc2237c8014a1f8cca0954358867914e5282e59b958a93473bc458b40e1a14e0384394886b0fd21c9c1d78b9906be29fc2d58a0b1e010386070859090633f045f445919f862fa2070d0fb01c21ca443587e9173231bc7bb8a9687fb129c24c84a319a238147068413231103862ba80e10e4e16ac2ca842d07fa13763a7944c87fb1ca4435884f0c6232520d3c09909b903861fe8591034e03843398be910622b6c9b7823722ce31a4a7d8a928ddf19fc2e741a78b5603863398be9192a1ca443a8803182203842c88a0b07de0f0c1f983fd10d61bbc0ba8b03168a1eb49cc82cd034d1646339872910d6213c07083fd0b22262c4d18be3173631e24d1c7191f8652bc56a8bcc8b23093c2d5802717c64cdc4d943fd81c21ca4439884b10d61fa45cc835f07fa16445cb8a7f13fe16b450f85ab134516462c88a391caa300c38a86a9066e293c7bb8bcc947328c47bb8b2e944739545f145918b5616b40138b151caa2f8c5278bdd177e27fc0f69011178d0ff65cc8b1f1caa19cc60540e18d5a16440708a390e32094433983fd144619fca57872910d62b6c62a8ae118d22a4c0f291aa95c3213c7428c3f2896307256dcaed15fd288e12886ad141631bc5818a97025e39b21feca3904a20cd492d83fd21520da21fec59101c2447433986d30e5221cc425886b0cfe268c1fe8c952a1e31524d1cadb14462be48098ae081c30cd492d867314720944ac589a318de03845f18ad599ae2f1a070c0e114af31e466b8c46934726cc4d1842d210528e6394886b0fd21c9c5cc835d046e199c8d145918e5221ac4198a5714722b543398c0b17e62fe40978591086e19fc5f74bf3866a1ab452b872910d61fa451c8ad511ae2e6412882eb012a1eb488e8c05141654442f181a702ea15cc5ff4a398cce19cc60583350e5221ac42791ad04a2562c5f98e850c6228e45fc51ad8e4e2e644c491a289bb14dc26e51ab9cda04bc54a51a3875e429633f83350d5a29ca72dc4330b11300e6348f7715252a268ac82a2947b28f444c4a859f8e26ca51cc42d136726cc2ca4879947221e23b5c0e30ed5093e12c824e94e70b9417591592519287e39383af1732396c5cb91c3234a08dc0658a1f013233ec542943726e9287e53991a515c12606a1e898128fe1c34a36489f943e2a2444f8c0294cb1c3c85248c39dee29921c2c70907090196a158064800703d4001424f91863b94127508d860655927d6c03121193d8e0438f629a9315e47d64ba7974e1a621cdc39b1a91070e27f81c28f97017c3e54907a2a6241a8c9c0f729ad24f6046893c932715f44c9518989064c42235c03f08d545f601e92f8a2df03ec9f9515d83824b7a499cef712652ace35393668deb1a9c37a4981a85e260249bcef7126d246677b8918943f2b4c50f81ed15ed21e643c8ab2a29b14dc8ad4b978e5e21ac3f48e5b1cea2e5c57f4e5b9cb62a9a461cee511852bb65708cd715d9447635694f48f931f245f4488b8d6602a4445510f862a55e287dc25126de2fa274bcab71d2d43c6390870d21e2232a854c70f215129ae21b843514d5432e1f990cb14a143d68d5957ea1e311dc32f50d1952a303ca518b00a197079456850c198de2c0ca7d8a96a14f429c5f450ab84ae0daa854cfad2149429e9b782992145429650188caa13f0e94480509b8e9e52d2841c72f10d6213c3188be2a103522c9b481e1015618042f1806484c71cf4172424f89a61654131824ea0d717ac6144e6d8e5a243c43583150f5a39b4175506784ae4db2832c3311d11418e0f38606a0c30bc4937482983b2480a08dc11b1051)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe4c1b390a310b2232c1a6863708e219b45f4870d0d9a038c073832b02aa528421e88df29cd1b3615d8605180a1cf4a508f0518ba0cf40fd899307c118de38484710e1a1c3c31b91a7144619b49548be91446555c37685cd0e7a29f44c3463797d21b34238866d0c6d1b361958c628c6f0aec602873d29423c1419e919724f249ac2d446259f76270a30cc6290dda463c367460589724b72299c51d0d351266314869e8847127487c43a3897e4c0a1b1c40503650d1e5f28237273221ac3948bec865f12642d442e3809e0daa00bc39f002d084e17182eb0d4e4fd200bc01705360daa02cc67d0b9d005e1c98059002e0e7c9a885470e9a22b438c9175065e25f402c839f002e151c9a883030b6e22b47678a57042600c42bf80e9233205542f884752985084e02c839f002e151c9a883030b6e16ac4568ecf14ae00c42bf80e902aa17c423a87690b5204ec4ad870508b243e200bce210fba005c33e839f00b230ac00b874b081e081403485cf06ce1c24387820503f639440f088590e9655fc2e487a1068e16a42f1821319121e9c64d421395b62154422884b10e2084c302853518a9084e3948c90802f0e7c1b38c2b10b201641cf8349002e08141b58173080e06dc0a685a100a606c41f388cb206e034c98084b7016d005e1b1834b06920d3438687090e1e30ac42c8059073e1c64767801f084608dc2e78747074610240f081fb0412394495389a70a6610b41a38c110b52178c6458c33002e18dc1098c988a671d1c204870d144610f421087d917d110f600f870d0e121c3c87c85a905c217e425b8c5c88472c542e7436398560e7c42c957f068e0d242d78a8d06d61c34384956d0d06429c3628e6c842714fc706420198c210cc62541a1886a10dc61d40b9a1ca2f6a02cc393073e0d9c1cf805908460dac12b82510e9a103c1098719017252bc6978d850402394442c84090da60fa438787090692556c46583632776288c03484190342186493c8c7888470cfc05cc0dd00b21d341cf88591856361420782011ca20d9c3878709069a4eec2da8259117a11dc3414059873e46fc1cf80b921461d1c2de84231cca0164204442380b20e8a14ad2c70c4902e61c980b882c71a94792826881730a540b180b8852b2f8c42c8295073e11dc76743658cb20a8a14ac0b902c610f442c82950172173c833909f17760e7c1b28682852b199c05c839f01ba095c1b3870d1196532c12894c90cca1c8414a956d08464b7480f8bbf27625284aa04423a9964e4c211443d817216c41cf885914ca3eca211c4b917a902e61c980b90d9a315c06e8747073e16742d2871d0b5e16f42b487190cee19ac14a825108b20e8c2048e57232e11ec211955b00d2383421e8a6f0a664f921b7d04f225a0dbc8774c578d9a16bc05c85690cee11641cf8c688d9b1b34615c29501b91b3605c86cd17c71f743414bbb84b21a0a366c8590d9a02e42b4839f06d60d9c3ee825708b201a4465847712fd1b3605c839f0b62428c3ee8bbb0d9a1a0a5ddd1971446101a366c36b04ae21641238e21050a0d9c1a6870d0e12428c1b585750b621c648788fe712963d245dd94a1080e55ac5f186cc9777232c1a69551185502e619f80b88f6f1c842a1865e8343475421081a1232a4a9a1a3d0ab1701068628d8f59271102e61cf8f01017249241a3814f1d5d02e63a5839f081e3c042d8840903a6428c1f38a23062247cc37d86a908b20e7c78090a30e96103c204820f144647cc0e983e706221bec03486a10612068405c830d05da41740ab86d307d205a4793897f0b3a146c76d8f9518ae2eec8aa87b7236e41d23dbcfab206a40e43db90189e4f3c9c93a843c9e4f1a8428d897e9e030e4c3a5839f081e2f8c20481d329960f9a63cc43d1db631e48764edb965e3834a6093e505e214cc191443d887a3832757c7251f6d39468d78154865f1bc43b485f30be20cba4a1c4e705ce1a544f146258c4618920cfceaf1ca212047af8ce51db6067c7de46259286189401a4ee7a8ce539a76dcfcb09023f3275ec03108bd30ae38490f108ee184c7b4497d83be25f260ccee514c9299e61a8c190a7230aa530c5c908b929765338a5d0a722982736d3e30d3a1cf491094a0951b42ac049841b120129d632b82a294df29d4546853714dd381621586870cbd321e0ad904a86c70d8c123866729bd31e687490ef0a923b6a62bcc5721fd31a64bf806898c72f8c2034a758a6a14fc53a4c579dce121487b4c4d812612e484f47d991a6469c34e869f0e7a1f642074c3f88b2117c20d86a5048218a434e830b187d311e3538890987f428c15d4b158e8e19ac58a4c1188b2237c96e4c05a84e1a62601c30b05752ffe376917b284e18a48c746ed8d321a6c049826887470e8c3a3840e8c331bb430c924697cf03b407a8f6e864703dc191924300dd218e431856c97c7034c071821686cb1abc222836497bb1454aa34bbf8622411a5ddcf81090a3df2597c03b0072339258ad4e10811295e3a68ebc92ff25fc52b8f271e1d29962218a64930f4e6c1f38987081d2bfe386842a95db32440f38b0495bb14d462b4a57a96611fc7844a2381ce48524f6c1110add272629b84332599269eab485709063414482786d52081204649587c9917e211a3b2c89503610f4e2bb8ae10836177a12fc23705a5092e0df91e481c3) (ReplayFast.packedGroup 6 0xd1c097804f074a037414e8299051a4dbc1b485ab0e121c3c1ef871908b202ec69d834d0e1a1c243878ee506262e0432f918302aa41ac9dd871a86273b947a180551ef2428403181fd04164e0c07483130caa4eea05dc34d06961c347728a57097602ea263c12f1366013c1d3829926de0d9a097c12f0b560d1a097c04f074e0e9414c812e893302bc01a412fa6de04ba1a3c04f074e0d1c341447788fe01a2059c0b3144902ee05d805500c50d2602783a711950d1e02783a7074a173c027829901ba0e9c4658349068e134a1a4c3491ce10d9e1b3806888e300cc5464347885a0d1a1b5ca5f100e298a1b3cbd117ca10dc1a3cbed1d0e2f9210ec0510101067e315819e825f01a45688bd1025e261a0cfc2690c320244376412f825e2942027c04f043a067c1a3871910190d1e06e821d0b6a1c640cf8ba91179067e10e85b3068e46440cf821d04b216d43414347843a16d41a38367009e067c3868fbb1d9e007c384870f043a11c41b5825101770d3403180bb18ba02dc06883e0833f428c0cf836688e3454c97a85eb1d9e10842db8c28833f067c06e821d0b6a11c4767937b01c22822238c19f043a16d4332866d0e1a1c8423b956d06d5067e33686650e42087402786550cae1f740cf85b720d5067e2db801f005a16d41a6870f0e4216ac38c8471033e4eec2d4860b0be650241f081b309e213a442c419f869a1c3c38c90a1033e05540d980e3230602c4965863688e31164034870d0e1e1c8401685b90a3e131c3628e05112a534c3a0860b0b5242840d9947112fd108e0c385830982177a171c0e7141d0876851804f043a3b9476742bb809a451a10ec2e3043a013c2118be9003e00c401982410d422a3437684c10575108e333847085770aec06980b700c50b8e10e82e304822fa2171c04f043a0b8c2118be9084a007c018802d00661a5c24c86a70576034c05b80630b3a0ffa2dcc70f15fd0b8e1718be8868f037446542e3803e00c4019821d009e18a453287b10d2e126435382bb01a602dc031858308560b8c2dc8a6685c708743148a650d2e1a9c24c8761006642c402787b10576034c00f80b705c600c40318583085612841a382a285c71a0c00f8031005a1eda10ec04f05c6108c10e8ee51d9e106456d8b150d56502437384f2843b08743eec9671d9d087617184230066109410e87dd0cfa037445e47dd9f8a1f74238c2512512429210ec2e3009e11c410e8655018d0876212801f0846148c06e84770d0a1b3ca7380e30d4e16f405b821d036d11c61718471162b11dc063447185c61064238854184b2501a238c2e30caa11c434144238126108476742e3809e108c17185410d56502437384f709e602340568ecf162a2fa22a0c2e30846013c2a08bbb0cd6031a5ddc67715b642ac60c8b150d02117a58ac0330062107c21f8a5704a228e49fb958a95b71a948b488831d9e2a3e3148a7da99218122a0c0dd08461c643a7929311790b8e21182e31eda037421180931d9e12e407084b718fd0b8e02780931d9e12e425b8031018e150433582e28a8313a40314423884619f42118681084619dc2a08a678b5e11622a0c4230cd6299c2a0468581a603543674541818e15041b34619818e09a4348868501b218622a0c70f0e1a2b6a211c0dd08460d9c386928914ce0d2c2a087dd1179150621185bb08460dac2a08a8f14f92b6e2158fbb1d9d2a3e2d88458951b18a43ee442392ce3b3c38c84230dbb1b8436e442394ce2a3406386290846013c2e7824f0d052a36336804f0b9e093cabf836b085a08dc5f2916517d92a2617085a894fb15a4034829b12fd299e0498ecf17d229962608bda848f16ec341404f809e4114123425797da40145e84247809e16f406e88cb009e091c9ca86a7278a42ac1a5825717b5269e9ae82e4930f2f945f68bd1086e4012480c987134e31aa1c9c59715110b8e06e874f2811095e84f89cd0725091e12385bd009d091e06e88cb05c6013c1b58257048e31344808a5685c72fb4171836b04b22f945e88cd71791240631489671201295e35292dd18061a5a4d3c433086e31424c3c435086e310a4becc4f14cd256ea0386a311be55aa25ecd4907263d6c25e87d085c716c4027c04f0b66037410c8a271afd02e60f381e5180d02ce54781e914b1013e05982e301a2013c8518bf9017102ce85180b290b310ac2a18682816750b402780b306ce1834387834d2412176c5ed419f83a23942059c04f0b6a0d9c1a6836b048e095c386870904b22164027871900d2447c2d281550166116461f94af230655b2059d0a10b4a055406880b3033d232e0708c9e917b03845f648598b56013e42c90a317d250b402747d98b4a31a2027c36b04ae013c1b380bb8692232ca648636809f0dac12c80dd04ae02ec3ec8247187e013c06e90a3053654aa027c21921420d9c94785a506920554068804f033e2f0242ac6e10d2d1f7635090690d2d0e4e01883928fb30dac12b90a312020d9c3848bdb0c5213047a4419f833e2b423d0c5af0d051b362b4897e8c6f1c3430288ca887b4e4c85f803481bb03742dd8016873f0aec602439389823d6a06ec0dd0b66005a06ec0170cfe0e7c1b3834d01ba09441c9885904ae232c8518247002e11c431b86cd14461e840aa849d08791e86384870f03be29f2366c39f002e0374123825104ae)) (q (ReplayFast.packedGroup 6 0x435881a70ce6501c30e8663295619e43328ee701ca185c0d883e10b564672220c001034e1ac438a917501c21bd415694ab2772185c4218992800300046408001034e03842208be88003000435181a70e2a45d433987b717b6501c22b844726e622ec52788818c3a538c33282748f6f00042f7c619280d00062d581a70e4e19cc02787150d464dcca03800122ea187433c866504ea4674258839f01a6039c85a92952806237c02882a3075e081c0db4589809e2d82000d175030e108c7a188b7000217bc4ca44e197a60e045e2444f9eae22e41d18993064e0ab41724441804e0834a4540659f5a42fc0c3842928fe113c22088b300ca24dc45d82af03be0f44270438190e21d9c4358821070114d6395886b0fd22e1c1af410b82160baa26bc53520223adc24592cd0382057c91742578d620baa0d3c257034e1ac4448859706621994567915909ae013c15183a917322c0c8d28a96817702ec39744d784ae069c35886651122025456786730c3a501c159902101aa10b4a7384a90e5e21ac41084db17910c4e3588784834f069c189825d809e0972189c673034e32742d581a718aa1cbc581886b190220845a28c8b0a722e5c96641a78ce6501c26b842d0e5221ac41983130cf2501c26b872910d610b4419882100d216245998af3034e311226bc7b70cca19e4339888107461a8c30e94e70952501c216872910d6208426b8c59191e330403444d78b621ca44359407085a013c26b42758d4618748ac830f04ea301226bc82100d2135c5bc8a77234a2b92440c5b1009e1f5657a8b8d234a2a1a3dbc6a304ae1e1638a91748c3310b479a45e196e64694536425781c21a8c3328673280e095c3db861d0b3e0dbc5ed459f897625a4a3c94e70a4a03943c2436f85662e9a1acc7d525b507d617983eb03e9095e070804f0f6e19e4a03888109621c5430c857d0c3a259c8ce83590e221c8418786a3085a19cc05a82eb062a0a7414f895b0ad215f438887270e5221ac41083df2086167c2e7817303c2482448785e109522e8c1b78bd115a22f045f08257026614fc5b4495ba1ca16dc97f9209223d02d602a80b50d0a0942440c7b70c321c9c02780e1280e1a8c30e93731102111c4d383a3056216c401a83af2662256a30cc0e1280e1edc4b38727009e19e44bf919d0c3a1a8c30c83590e2a19cc3328ee701aa4084175829d053e408c82185b7042a447a4bfc0e10d461c9c38a86730b561d3c3a0496795660154a5e495b9836287a3dbc6650ce61eda3eecee709e2039c1188c048f6f0384a03842d0d4618743ee8f3510b21eda45ec86b10660d2a42cc4bb12d2539c34285192a811ede3ee80e1280e19e438dc72910e21d9c4358833085a162438d4381870252dc25487b6900f0b347cc47dd81c21a8c39385ab21351ef60b685a88f6f1ad43d847778e8206dc103874e8e372ff46398b33188a453461046c589461da232fd523065d18de6218099166118661588ba68c0348f429d45f384d21a948b445b9a71251bc34d458f896a03a22a0c2b701d114ee11692ea882f105c9eb81368177079c05d43958e161a5a027c395009d14be22a86428a5b0334040450192021402278c39f01ce3b9a274c27704f60e7a269c70b0c520e9e22e8594874b5214a4c436794de29721a6c9770d310d1e1348a7d006906ae0d593cc863700d4260898c84a31bb404882691c8e00d20f7cbc90b1e2f4206ec1ed01b9079629294e683571c2c8a940dd83ca2a9205dc53903dd013e05d867301ba0d1c05d81ab009e0e9c5f680e10d4219fca7a83668357013c1d380dd068e02ec36983a50636094419a834d17da29445de8be103da0b144b2896317420f141e3872d121e21cc42581ab15a2562c5e486070a7614b48e741ab83da14bc0d543698cfe01a218dc04f074e03741a383a5069a2c5c5f08a5117da2ef40f68ba112ca258c1e3872d121e21cc42586010c0e140c3de831a869b013c1d3834717da013c06e8347074a2ef45f0872d10ea200c1f781ed14a10d2625d9149132502e605c834903da2bea1a5c58918bd0d2652c80b915ad058673e90c3090a058212cc6ab0ab2112427d424f81c60af455b40bb81ba0d2405d84d317d502ee269804f074e2fb426980bb0cf219942a0861d0d4604bc0278259053a0e9427484f1049e0d2c3bb94812b164e14055845b0f62539c20e80e50a4a0554a61937086971cac43a88030c3a1c641b4870f0e120d2c1a6895b00aa06dc0f089a289e313a402780bb0e5621d440184d3074a16e44c084f08b7313a402780bb0cca1cac43a880309a60a7430e86a30cf215041d284f10eee4e143d894e701ca14943c28bda89d303745de84d3817609649b740bb81ba013c1d388cb009e0e9c1a38bed09a602ec02783a701ba13a435394b50b7e1d3a278cb17063a432a274c34717d6037402783a5068e134c395887510062c5c5de8be51d0e0c7421689b32195134e1a3804f074e2fb42698251009e0d1c1d28beb0e5621c43b38a5117a22f947438cd7085a2f2450594fb15a1134e02783a7068e2fb41a380dd0e5621ac438884f0ece2f6c58b8beb17a22ef45f28e8722b65084216852923422f22263d0a11e7e07741dd4347998a013a189c58918e504be9c4929f0d2d02ee02783a70d060d1c09780bb04a2013c263829d2b1616ac22c40bb898e) (q (ReplayFast.packedGroup 6 0x22de45b81ef01c23e9c02789bd8cfe22ce4599340916f2f2433f8f7b00d1038e35080e306120d32454cbd326ea2f2a3eac5c5115107be0f780510faa26f45808051009e2e546298c89234a2a541d488b7193214e451448b78e9622da505ce75167d1f564de8a0b0faa2f243fb8c548fab26f450f87d4944b1fdc64047d5809e1cbca29842d26ea1f52505ca0b0cbe07bc5058a2522ce08ec5a48b3f155614e48d28a35075228a682c8e0c944b459c11d867f1ef62c922f0c5e115bd282e4de804f03de2e445bc8abd14162e7450781e71486287e394886b2a1e17140344a0fa6924f2a505c04f0e2e08045cc49bd80a226f4a908a09809e2e524dec98d08520cc42148a8b19ae31bc0628bd0915322a45ad49b7809e25ac3cc49b394e229ec2198a6286d729ac1b549a792d634720f7c5ab03dd26760278b8c93031caca298b79086a26020f7c05103de41944ce9521134739d44cfc799166604cc555499d809e261c5ca41efa182013c02881ef14761e649a38b7e83df2634027842912d60cc406281ee931b013c4c3cb8919ae2de24c0c5bf00d125fe73a8b8c92b700ac57c418b8036062a487c6a3121d24f638b92928c0b18a430249379a9230b232dc0cd205d127e772902c882b013c95143b1893e28a20e1c4150385062e06b818a854f0ec415343ffa8560ffa329c65b0a9b194c2a6490f81ce4a52483c0d5133d230e07b93ac917b041449e48b3909e22f495c88b2917b2de4a258068916f1c5c9c68c9491672c94a258b289153335c5ac46a98d522dd2440cb0719ae2c22411ccd718dd1c6e35380c5297a22e404680ab0e36234ca9e870d04d2060c9aa47f785662acc4b3801b003e4dd43ee870d10ca4d523eed4792a7a130a3e4cc312a6d1ede4119491232e040c454478588722e2238dc2b30b820ef48e0851f17251bd635382b323722adc6bd8c048d53335c5c2465f9cea2ca2214ce750851186621c8b5a8bdf31b4a0f8a9489e31d2c13844dd8fe23952214cb2919ae2cca1a5ce75171109d621a806884031d2c9c641a183420802105c4330375014633280018e4e000402884290ce6082c3a794ab1315082e39386730d46014413a800180022fa42148b9b190200060008381280e10b426e8429280e198c278820b28061cbc4358833085a4da41a544f18d4610a4331861d0ce6501ca458ee71dd606da26ec1bb17a110a626e85ad085231542f78051085213742d8872f10e6212c0348a2709e117be2d584dc89e340446454429885213721c0d373280e187422b838089d309dca7144dd809e13c4274867309ba0144393902300024074a0384dd12ce17bc39285eb25ea43942be865f27121ee40c844f189ba014439386730b6e408a274cb9914fe1e6226ec25d0cf21372270c0e70fed137602886730e36501a26bc34f2a6912c6102840e80a319e4028444f88ae111c40841a78036018a05acf91224d019610681b080a3019419880b500a22fa205ac0511cce0002032c66500a2000403281a7016a1ac4172804705d608bc1cb82a30b6251c2032c0510002069c05a86b105ca0bac1cb80652496101ca3881ad05463764117406587aa0f3c03240b5816a01444c581a687f70f3c84b4251872e0a8a0d3c001016a01445f4834f079e376473386b105d60e5c9ab84070206523a05ac001016a0e5c2a340b58e9a014400087850d5202d45ea8725034e05444db40b5879e0e5ca504051800218740289407088e4dcc22b87c880a3501c00080510c324dcca038679233a12c435186650ce6187405a8c4701564e1412881e507fd02d698787150d461d0433286730c3a13a41fd4051a80e19e433284b10ce6000405a805106621a8c30e90b50e2a0e7c1a7883a816b1a8c33286790ce61874a0380b5188e408406a8ee6816b501c8ce84b10c3a1a8c77384f101ca113a028c7270cf20c3c38a80010d46501c30e86730cca04bc8ce84b1072e20ec2be834f1fe617d4a7380b511be224402884e90545113e0c98dd888531874a03845726e600041c0c4470f910c3e3518784834f4394a9392990321049e5678331143e0814a0581b0808f1ac438a804680cb0b0c33c84b11e31011ea5a93b9238e111c22b8047055e0b94a89891880030c3c0008c80808f22ec41f81270069000602381a7061e03840008be90d6222e40c38065085251fc7a183d308b6107448343638ce61372187c1a7008e198c18794070ce610b40008bd709c21caa187c04700020c3c393867320450c3e0d3804726e61ac42274047834e011c000898a852b0ae447240478d4600043938673008e09d63a791f8808f069c33994070c3a1a8c02382950cf2199413a8ee70fba13c407380d501ca3b8c25889bd280652d478b81b306c601141874295808e069c339872b280e10b430e93730d46199477380e7180a0ae445e8457088e00d40c18f46808f013c0d3867300020fa4a0382950cf21cac21686f5133a011c3958be107022f22023cbdf0e5621cc4258871102621ac41087e906ba011c5a48c5909ae30da37ac72b173a2de41c08b9087f71a8c33286790c3a501c8ce84b1073e034c073832b252a504c46f8051036e0c3e20182a2852b1c543518741280e4dcc0c384231e8622ec4618881052a4ab43c183fb061e06cc02682a288832de48a68b6e80031c5400086b1088245d407044418882) (ReplayFast.packedGroup 6 0x197c395887110e61d9c425875706ee009c278876b1cea244c5a48915165228d4a5b85392a6e0bd494885ff07ba181a3b5c97f16190dde1bb8b608eaf282c5c846bb8eae23e2278c1870d763d0c9ba43398b6616ac1008069012e13c41988e2d06720f44397886b0ed61f36a228c6e8ed722b43538fdd05661c0c37f8fd90de909ae13581b08673080404b83390bd62f6a278c5b3116502d603280b507c10ce651188ad0e9a1da43b588628403025c19c87cd09e21c5c1008be88cbf197c5aa47cd8b560ce619c882318a90ce63178097137a2fcc19c86038cfe025c7d284638e4e173a19cc3390e960834716823f0dfe33ac421842981c6284c074434b8852261a04bc04f012d062e6a4857708c64dd204bc18b012e03842df8603069639d48e182370f520ddc4cf47a985660314a5e8605011a02bc45d891905c622f21a5cb9d12762db43d4834b16191ea639588710ece21ac42786a512fe456c25d8529266e13ca3adc237085d180e5b087990c062e1a0bdc17b16c1062e0c5875b171a1ea404b80e127c2470a3e5d4bd085e02bc45d47a997b61d6e04b875b01c216fc0c587a90f9312ec85f86a50afa5164939934f03b61f2427b80a9124e25dca9647c98d4a1b9ca968fd08f53025c3ad80e10b7e062c85f867a8ebb468427b80af08bd1d6e2df875b03161d24a7e475b812e16fc070818b0eb61d745c6478585663a5a3aec7990b6e25aa3adc8c90e9219ea2adc72f10d65114595418b8316156c1bb8b0c8ab71cac435884f0ab625fa32dc4630cd1062e04b80e10b7e062c2ac865b1f8e46823abc2b912311c8e555941b16191aa64bf8b388cb71cac43587e912fe2ccc5558ed51619062e034872b10d6062c4cf8b0c831739d4a228b88812f013c0c5809717322c0c8d28eca812f025c32d8eb522cd196e0c586039d0e2e5c5ed418b812e180ca94818b1d6a470a21ed0bf0c31062e2df86b30cb62f6c85f84bb22ce08dc1988c4705ca222c05782ad056210f44e6818b269e03a47e38f288cb71aa42df941d17b61acc8ba86ff0e9a458c25d8f5b250a4e0c2cf896928e600bc0c593150cb635ea354c5bf124a0ce435482b324e218149d780af1d461afc2a984008d5316fc3a5892517b619ee35984bb25261c0437f85d90bbe25a40ed86c112ee3f448194603812e2e642df893b16c20d2e30c8b8c812f0d2c1bb80970695156e99b93748697268c1a5867b17321aa42df86a517222e2449d872b1d0e10dc439842d00d22e344258603097646844b488591fbe156c6bd46a98b7e3a1c216872b10e62d744258b5f097646840088f2f28861c2c00e8a5686970d2c4cf8e7506971d342df867b17324a4c58686ff0b7e1a941a58e87086e2e34034866d10b119ee4d18b891d0e10dc1b4465f9cea2c42326d39916ba08ec589464b8d6a47a230cc4bb28f2170438586528c071c2c314862b1e5e194c22689328bc34aac93645bfa5a6005602785bf0bc200540288b01234a16c454a45e180a200545ca45bf80a2005429a453d869e10ba29acb01172a506c6364015809e005462a8535002a16fc3fb853c8b7f00545e4453d8cbe2de229ac04f002a3cea217d3250cf603121e3c3c31d310056027801480e314e43a94015802a01c404b8e87085a4dd451283779d0e10b49ba81299cea2ce204bce87085a4dd45c6407181761e641e38e86802b025c1bb80151d0e10e421a842f00d214d4743842d0f3216fc9ba9167047208f429e812d025229345e9895512ae3acc1ce807f0eaa33443b780f700e114f69ba8acc8a6b01a450d87988877188c39143c784ea0f162dd896a86ef0ddc743842d26ea2d721bbc6191d0d05ee73a8b1681771e14743409783de2d5c5648e870f3210d40968bb30b76292200ac5e103de14d445b804f01c23a1c8b3842d087610e421a842f00d20054395887110d21d9c3f98377017639d411c864b0a7a025c326937515461fdc56640978e5621d44018873109621c43b3886b0fd21eb49ac8eb303d24c648dd875d0eb61d5c1e383c50fce1ea40bd9317012e1f0c26a920d296e1444301464d95422b2c3e48aee8a7b39d4395886b0fd222a429e93750fee2cd229ecc6515ce26c45969359018a1d5c18a93df0ea6099c29e83c70f99192e325864d26ea2edc3fb8b1a8c9b2fec5da87c91631192e5fb8bb90fee2c7205dc1ef0e4e1cac43a880301c202ec32587d50c9a1f2c0f483f3062a03142e286a91de222023e5c5c5156119362e28b7c8c9708641d788791afd02ee5b48b6516c62abc2e280bb146d005645b81ef0a6a3a1c21a806922ce10bc21c843b085a013c4c08a0f0f320054325812d0cda2ebc2d88a468c9719b45634015847239d40f780e10e5621ac43888750f5a214c4018a1f145204a498c91bb0f96193432580610a1e4ba400a4a2995824dd45614a1f961e2eac3fb88a8941f013c5a98b4f155a07a45074981969a2afc5d28799025a16c452245e1809e2de450f8a8a8a6b22dc29a804f0bc2260250fc1ef01c22f243fb865e9303260429ac5351d0e19b413a45358a6a013c50f85e19d0e10b49ba85c30bc1287e29a89819516013c5bc4535809e07bc070872b1d0e21d421c843500d2200c4c086a7143e16fc5fe85350566031418a832507da0f0c2e091c115d2509a50fc5bf009e2e224c0c9810b7e268a4c0c9811711)))) (q (q (ReplayFast.packedGroup 6 0x1f404b83352b1608dc202866080eb029c03e807b0e4e01d42ac855d0de617242e74075812e0114010807d00f603842b0855d0dc64abc37f807503f212c2053c04501c201f403d85ff0dc625a437f92ae80f701f403d804501c21a94a7a8045009e029c393809701c201f403d83af0cfe18bc3a486a50cce038c9ad87030dfe439c74b9159057205ac00f824109720994372906f07620a8a0b5c6a526b61c0c26387010e9223f40b580ad036e4e8c9dd416b8d4a4d6c37f88c908be1aec8e282e30851038e317804501c201f4027867f151e15441fb40a78b6e01ee02280e100fa025c352807b1d92029c5ed81ab09760d2493986c1030a09a44b440a784e20084370824111ca0a5431593c680f7180c231807d00f6199c02280e100fa025c2dd816f02e2080c0fc804f0d4a3b944bb80a7003a006c0568f610b2213dc25a84bb01d20f841968b370961029e02280e100fa25dc12086a5012e18bc22f8fa109e606b425a80e3132a15041de407b80fa180c0278667014e01ec03c816b00fa025c02280e10c5e06dc0d88ee50be6546c22f8471048205fc4bb45f380fa011407086a5012e468427984b927120b841f892930dc20fdc1b888f505721bb2071c0450e5621ac07091a10c99029e04b8ee5012e3de403e8667008a038402786a50c5e038c22f927d00662a3c12084b90c0a15fc13286e50dc213dc8ac88fd0f82029c151870312ee431c3de40e3812e3de4022872b10d601f407086a5234213cc8e284b90c9a0dc435d88bb11ea0ae42f980e31d2d180e33f807c8b2302b444241fda83a400c25a939d03fa16422ffc04f07ef0fdc39544a18e4e163a03ec097094202c403e804501c21a942ff94b50c2e06da2ffc097094201f402280e1283a4e740fe8615200612d42c8c8951836156e156943a894301f42d58045009e156c03480e100fa4dfc250458f8c5e1a0a2adc5b300f9155e35284f70d2e4b74053879e8aa312ec35286e883cb079434b407d809e01f21ffc4b900690ff6116803482f71d3c8b0407d80fa011439380e10e9e24f203ec0450e4e01f41d785cf0e5e21ac9cc8e8700960ff203ec157008a025c0cd87270e9e05ec16280b122c201f41ff8cf9071e333c03c855082f7011407080970d5205ec1e5c54d0e160f2a2a8d3b527391286397886b288a156c73a8b7a87ff05c49ce40759ef20dc403a43f78c9a21aa022c04f00890f9e75d83fe86e3060c0d840458e5621ac42793371fce011219ccfb51731070e41f82de827b3fdc7f58ffd1ff6400409e86d5038504f607f80f71e1d01163178097027a0ce4022837107ce081435980b106622244a1d82370e5621ac1fb92130e8a1016216916487ef2e64a1888d517990f9e772820903f61acc0588331112250ec15680e9096a220c801854f121609047454371812e04f49ce804480fb12742518660808b0ce404b8045131501d612093c7057200d2022c72706720dc409e86a5012e18bc0bd807d1dca011437f86290c56188c3c188f90aa211343414045840a3b9410481fb096235ec03a83f5211a48b402240759dca07ec10484b11af61a941fb868309421014195892100ea46d425a83e6894308140fd82091af61a9402284b9096a1b1c75180ad089a128c27d40458d4a4b7415c891d22b213cc936804487ef07ec352840325261c0ca2f83bb123a21f41f3c1ad09ed01f60bd8371027a1a9404b87270c5e0f9c38686ff235218ac31194f30b1e0fdca89807d0b220a8c03f930680fb1a9437f858f2a2646a41fb870d219e18ac2c882a3260e128403e8557096a234a2c8c77d036d011615180450aad163e315862912e606da2abc4f909e61294a3845518c5618a438686a5077225cc34a84f88a9b12ec7eb43e78672025c09e817b07960f9c59c44b18d4a4f1c34b92130b1d0f9e19c813d012e05ec1e5897e87bb1a942fc921d26510f2e25d8969259e061c7ef868c86ef12ec0c085dc86e3180c19cc097027a0ce4058912686972e2473a8b328673025c2c88339012e1d3409e86a522da0d2c397886b25720dc41bb854d16710dc6397886b2572025c3a686a523520f2c1b8837687971d34352916d269e2c4a1a5c0970e9a04f4352916d23520ce439488710ece0d2c1bb83710a9a2e321bbd351053a38b21b8c1df07ce0c2418893c68697025c3a6813d0d4a45b48d48339041a1da4a2a934f0a52155c2a88b8b0ea61b5c18a86b51c5a4f1c34b8991261a06ca19cc097027a0834734855d0d5622b419f8e6b1c5a21b405381b685fb3f644694201875212c209ec13d012e1cbc435884f04022f2417e8c548403080419c872f10e6212c43487f310e21d9c4358821027a0b141f4834b06ee0f743c693cb2a6e4c84a5b851103820bd407d831f23a21f7c02e805f12921fe41e5837087bb025c397886b109e0bf46454377840204f41a5872f10e6212c438876710d6208416283e906ee1e349e59537264252dc28881c105ea03ec4b191d086ef0ce45f0434b8e5e21ac427809717d6327417ed4330e3507ae439884b10e21d9c43588212642261209ec20106720fa404b83dd0786197c3ab872b10e221a443987670fe6212c1a585b106ee17fc73a837312262d2448a8b29146a0dd4a5b85392a6e04f494882fd03d6181a2ffcb79173a14e43b5950b0bfd0f761a585b10696080419c809707d2) (ReplayFast.packedGroup 6 0xe45f2413da58e35ea097c64108b102d62c9845e80273cc43954007809e2e62002c50f0c8e001c0078013000a49742364047853e0ea410285a102e5000605a86730cca09549b9802b072e011c0978000816b19e433b86a30c3a4dcc38a802b07360b54392901d016a04f4813857f03de55aa05ac39726e640743928715003a00cc2c0859b01690b56351861d072e0e6c33994d5065a19941cf41ef8cf219dc015813d129600ac33b85950b9d04f61c085ce816b00d445f8fd2805711cc1eb802b0b6a04f419f833d124211e405a85b30d0502d623983d7005604f419e892108f20e5c19880b5067e0f543a6839b0d460cac99f871b05aa07ba23cc7250c4609f423c413d872e16dc02785470b56269a015c473009e0e6c0158019115a4dcc29193bd04ca04f433e84d0827b0e6c23988ad26e6006402785b70a46024c048802b011e0f541cb82650a4e1a9400a854f0d3e1a2c09e8681122219c44fb413d8126024434f801926e6036c066802d0a5a11742b684d3112e04f22a7c0db072e1b3c336852d14e9149e06d809301224b2415f4523811a023c1cb91e7126a23a2268c8c9002a2582239c5b7072e4d442d5804f134d0e6e1e78397116e0e6c9a8872525ea26a21cdc4d108e61a946ec88b7072e36947c9939f056e0f3c1cd88f5080e08240d6867509ee14842a787b10d0511ce23983cf072e22cc20344739f2641641cb84d10eb237640d6819b079e0fa4239912d1f3a0a1414590df20da4462239c34f072e0f3c268820526be4e7c15b8dd9041219d40d6819b116e36947c99309073611cc3c88523108e410c2e78e0719f2380c68d847d101111ce3d885a10a4e11cc34144d1869e3e4c45b83971b4a37641e784d12942101c40588bd03de235434b828527d123561cb8407039e1a147778216917b0e6c9848397079e134420394a11016536447c480b916e0e5c1a790cf1b4a3e4c9cf82b7261222f434b88d5110e13dc081880a917b1484342880a89a30e5c2688e11069e433c1cb8dd9079e431ca4983a31241202e352954089a30e5c45e834f1bb20f3c2688eef101523e667d8b051696026462d44d18bc60cf445b83971b4a3e4c9cf82b726120f3c1cd840b0e7a235434b85212a8227d40f78e091c1a33ec2688c5a91ab1c2c38285d9135122de46a8dd9069e22dc39d939f0d2a0e5c1e7930f2086525247ac397116523561a78397079e4d7c45b873b273e1a541a78dd91076265a45ec2810eb122de1cb83cf081222ce14587588727082407441278cca2b3c455833104aa049c1c9445588aa501c79b48a98d62187433182b3280e0dbca398966911f08647e4452d803214b2442ce591f12120c7c6488384c2093401a4649822e1922440c8bb078121e6597806e90d30bc4a6d4863808a0382430c08d012613da42cc717140610ea338d1671909113635585590ce2214c226805309f5214e114804f04c9208e352859f10b1155e9aa870d28f1153635284bb0a9a4b3c7ef87010e1645dc2ab47f3a576243c9f147d58e9a4cfa3e0c2ad05d11ca60db872903691e3687583ba8f07006c75e44c3a8b6130a3becfed131d093e12781931d891dae7e78ec302b640aa3abc0e924d6074c8a547458a22143c89e459192e23faa290c5190d9d116e19882552b151116065800084f71494290413d92de04f213bd34324220b9a097c3f7025d079612a86790d620cc445580af03ca38fc2ff82a3065a24ac22241e5915602bc56787150e4a09dc13d812f0b220b0c495834f107626a2097c7150c3a44e44308ee8808f1ac43328725159e22ac3a28679008e053c19694d529ba16c4161861d203a44e4097805508b6237c2bf81e50b51011e12a8acf0cee1ac471f827704f61d5c2e78381008e0b0a3abc6b104aa38fc13d82770cee173c56782550e4a0e042c882c3089e4dd44d4474591562b3c38a80af0eae0cb4a6a94dd0e8a0b0a3abc8ab015e095433c86770d621c5471f8277193e1d1630e8ee922711ca60e794e48bff1c942ff4591959e52b4161416b86a605aa222c6af00f200d4222834d8536190a195c5b50d5102d63a6820d0a8e541c2c88f1f065624841a685f1016a04ec3b4471b8c3a3012374cfd109ed1b9606580508d531c545f68c85193e0d3c30e883a8d1b18744b4467b9fa23e8232fcb010cbe2e52330c44508aa22fa32fc13318d9193685a8bfe87b302a408a40df869e4c949aa83d90c9a1bd419980de8c9b18a40c182690fca02aca5e4603955204b451945ff86a6453a0a9c15303aa4d821cdc34f079e0e6a2f9cb3d1466079c55443f786a20fda2e4cf430b2911e66bd8478869b1d342a38591069a2482056c44d015a00422c8c3d71ea516061a88277045a4ffca9d4551951e15422a0c7c90cf513a61a79324898f014ca2144b180d211c64d78e8c88c71aac7e88463206239aa231c6ab1fa203a44479540885325f46468add186910164ad803487ef09148a243b18d4a4d3c25d81e4869b15f466d434984fa39fa196c351200d0b8e1a784e8852b1a841a642718de213da0b5c58126150406048808d05cd038e1578100814f02ac0d3407d803200b422f916880f7454c9c180e880eb32049848bda8073025c03a80b1058a01f402280e103360cd4ac5927107be01ec36986e3255e0a6414d8e131bc6333c67c8dfd05fe00e489d407b80ea)) (q (ReplayFast.packedGroup 6 0x8a002c005006e1aac37984f2835700dc0028749217e15f4334414b800a1d0c3a588ca801f013c01b8271000a1d24239800f28a1028e029936e806f00143a490bf006e110c2bb84510892196c22982710e9611cc0518035085a1d0c4658eab0b6208cc48c83c3193e1cbc4358a27109e4cbc3188c0e806f00143a490bf035600dc15c814b00aa273432989330dc209020d5c0050e861d2c3a490bf0d5606ac7ef8211052e015413c84f6852f001433987430e961cec33f845f083e327c88180e084f31d647e84211800a06ac3a482710ce611cc10886ab0de619fcaa08e8308bd084635580550de613da0d5c04f04e200143a1874b096e003c011801d275609e4762414b800a1d2485f86ab097600dc7ef84f7056e3f42051c02f1ee9003e00287490e961cec1388023217e15f42fb84bb096e4eac45d8f670e4a3cfa002c2710d5600140078473030e1534108400f800a1aaca048271014612ec01b814b10a611343d88e9d001d028e3558271000a502433987b1014606ac9d5821084f30d3c46542118e821c0c8cd41ab84e219cc00286ab28121ec433f94b5001f1aac0078e8b09e5028e3559409004645b42ec400f8d56156474584c709f100163398005001e00de35584bb03564364a62869b0636063436089771fa2174a007c6ab04e2001405180370cce19fc0078ec1267a0cfc7ef807d0e060ee41e88462801f001401b800f0cce1aac13880a3042215742a985610dee1b8c85f8f231d26063467f8fd084231aac27b82112a81028e0c380a3066d084608290f2806f00143559409012612cc25b80230baa028c99e8297006e00741aa827911021b440ef834104210a5e01180930d561c241e081df0682199c36882118df619f42b08f23119500de35580052812008c2ea80a30cce00da051c703077d00de68286ab2812008c2e8933d0e220d3c007c0e11ad100163558005097609c400787411ca612cc3818ec5056a02448638fd10d5622245f7400f8baa1d0438c8022800b1aac3a080910d5613343808f3d0bb2001427b84f90aa615847e88307114a1e7c17686d30cce123401b8d951bf237c46d98ded0446149c0074037806e36fc6788dbd1b2204dc7bf8042806f00dc05192011a01028e11180a30f8a1f8400787c31a15028e40c877b026e010c68140379b5a368c6d0850f0e0d001638085df076a17647eb8f3d04e21d8c051855d0aa61584a2192f7060e22943cf801f006e001410d9287042d00163e980051b1e36046ba8d83101e35da002c6d30fa6084414b8deb1bf233346d98ded0902057c0024297852e386466c8e3b1c6636f40df815f0116142c8c9429781f60aac14b8cc708d6368a155ccd51c6238a470b8dbb02be143c04581bf23250a5e07d82971c8611ac671429780c2203c2878dbf1b72022c34f42119a6234846898d23101e3452051c7011fae177c0c782710ec60ed404886ab0da61334aa084f301a603ac082810301461bec2488297057200d4208821105560cf402d954d1a32349c68f8d291a46120c179808b09fe06fc926433d99be33346698cdd19b2022c27f80610d3d0aae3b68775100a1f9c2568df1106a386a108cd0f1986361c6c48d830076503c10884ac852f1c5c15e80330cfe117a138c6ab067a0a5c7ef8271224252745f98335080a0bac17280a905561e7c7e886fa880b0a5c35582710e824484a4e8bf30c323f7c19e8f6d080a0aac16c86e8880b0cd43818bf30d560b9c1dc80a910da1bec2a98f2311a6232a138c4050e760a5c3a490bf04e23f7c19e8583087a3db43a580a90e92249c3accea1119519ee6098c9103d22c122c1c2972605101614b8749217e1cec1388fdf01520aac98180e8852f0cf435585d509660a5c2c184050e81160e3818335218e0eec1df88a10152158445e4405866a0a5c25b80930d561f941758263015e0abc01a4297a6d612ec19e85d1096e12cc2ea80930d5600bc00d83571266431c1df88a111360aac054856105d619ec202873b0e9626542c188db0e4a054408a863d0a760a5c1418e808b070d5c863801b005e24cc3a589950e9249a410c44058036448433f8758867b50ac45b8b8328561764380858304e202bc20242719fbe1aac27b8271067a3f4245ec6ab05ce0bac7d082af129522de30c804f004522ce2fa9332912f35ec8f44849948233922ebc5d722bd210e0bd84d088970954454426188960142126c61d28f209341309381098200d2405c2ab07a20ef2404c6af0e2a05ec239917501c20d3c78d92568fbf1874755402b80562e623dfc7fb07991ec6019801f04c91d665308e8a8e37473478946d18a4a1b42367c3b5212d184630890168d3f20d48b787de8d171a4c8b546718a4a03a230bc2cd06b1184e26680148b27016c0e085032a921dc4920448faa9e123a2a7ca7903d22872296c3b10e024a4a293d071026d116e058801108f212ec35989692ac61a6c385870d0dfe1c14156928508b6253410943d7830e0acc1eb4523939a403c01a44d184aa014223cc1850b0a4a12239c3cb004d091612283e6882f0184045841688db056c1ac445ba00621242ec417ba73a05ec38a8617250505ee339845b0e2a19dc0bd43d7aae21efa1cfc613219a1a6a1c0c73d014a4b84421433d85560b9a18dc18f0635079e09681e71da50cae1cb939685ab03d48f241ef97da) (q (ReplayFast.packedGroup 6 0x39ca08900285d716b4738868281c707bc04785750e2e060c07186b3140602c49ce894725ca0a2a071c0e30cc60c9a071c18303de16ac04785ad0aea1c5c17580ab06a200d43588883055e038ca8982e485d707bc1988183011e0cec3f282ea867706dc0f085af0b5616b405c86b1193e218c397806910e6212c6299011191107be05c81ef06750cf62d785ab06c50cee2d788ca83df16bc2ba85950b5616b438b80670e9e19cc0f78327003e106c37092b2864f15d42ca85ad08ba0d440858e9b297907be2d785ab0e2e019c3a786730b6202e4058872924e207ba183c0b3012e227a174c5090bd10a2e91a82ea842700cc080c6a70c560ac40be40b98b5a084c14c87170aea1c9400c80b90516084c0808601108e16bc29d842505361a0c9578c688203084c1298213020209f414c85fe82030ba435980b90e2e30bc43081010de216ac79242e98aea02e438b93b305160e9a109c5b10b5a084a128c33104a1084e19385ab051602e439285750e2e4ecc174873d0d661ab42ca84eb08ba01541838331056a0cf41ea8212860f15d42ca80b9064e1c5c9d9828b08ba01542d585af00321c9418381b7036a22bc7f681cf0fa253941098f5519010c1e10c8015016610a46c542e9864e02e42ba871727660a2c2d7801910de0cec17482e5020a0d0418383519d6216521a0c0b9108e194439285750e2e3f9c5018545053a17fa183c01520420c1a19dc86f064e02e442386510aea1c5c31393b300320cec617834114060d443678ae119010d46392829d07110d062d7801905d6015405580af26ea005463f433b8e4a05440b586cf07210c9e05c828b0b5e006434186ad066a0b9439285750e2e211c9ff862d247a1652183d37518fd0a2e2d5828b0b5e52ac1cb8f2a851715d419d80b9108e187c358825510de20442d5815126be17fc2d7801929560a2c12a862104c619cc1fd874e834f0d745ce40b9869e00645f4406381260ffa00cc0b906a60d441a7870d0d4e1c942d58063021600647a485af26ea52d474e895113b2311c3a7401980321a9c05c870d0aea018c50191790d2e007ca82401980c6094c00c417d8d3228b434e401980c615d450180b9069e042c00a85af17b202e42d7834f00c6042c00c85ab06a60d4438686a70e4a3d247a89375296a0e8c74e895105d60c9c44d874e8217006435394b50156069c74e838103a6264a031c5ab01720d4c1a8834f0e1a1a9c2ba817d10de00d42d68fe711be106434b869d0b620ab4040810b296a0e04477806305ae0c1c0d8834103aa100c1c282a286833f8c7f88ede860f0d4c1a794971fe20f82085c0b906a20d4c353817d10de00d47f384190b5e16c438688df0d2e16b46a485ab069e00541a0830704323094059810a860f02e41a883530d4e05f443780351fce16c438688df0d3a1a5c2d68d490b560c1a085c6a70216005404090930e722f62085d3f720a90206a38810b01010c1e1838c47072e40843db8684873f0d745c8417d817208dc1a7804f0b5e2fb4397886b0fd20d745b040b98d4e1c942ba88471ce218ac31485ab07c616b41cf817d219e0acc27485b91d3600d40a880b9127d05f61cf85af0b5a16c41f185ab108e18a430e862b1ce2013c35387250aea1c5c2ca806700ae0f042e6817d032e05ac01a8bf302c505f62ba85950b5602c477a939d128e05f490b94e5081213da1cfc5af0b5a16c41f185ab108e18a430e8e710d4e1c942ba871710de0e7c16f816b1fce1174033843d0b9a065c9ce958b02fa53922e6c7c90e9d10f67d3874e873f211c2ba85950d4e16bc2d68055073e0baa1f1ce71108e18742d785ad0d4e5404341439f866a4c1a13bc28d072102e635385750e2e02e4867935505660e7c0c3818f087a4dd416f80570fed02e60ef86a707c64d0c13b9077242203640738311252e173434d87e52aba0614a7640b3817202ca31ec7150cc218f44e1465b8c3e43e2071c0e3004d194e68d87408c23180c58541d583aa19c22e9c8d3077517460699236886710cca54459f88b2117c02a958280bf017c9504583a14205547c881ae89d713ac2b445618532501a2a1c57726ea545c2ef427b81b6150c13d40dd81ba285c51581e9145d037606e8ad5153d153e2a78a528483060c30282690d4a24644148698842b09040d68214875f013c1d745598b5a01a22a9c2370421149e11b82b489a715dc7aa934d030e134c20d8f392ae23d1a269d36b08e50aae9b982aa8483073c12041ab8356402a20ec4ad101103ce07993d4816b107405a41d38d4e1f020a9c1d302a5131e1cd8c2285c718ac1714295a79a0a521a0c577068112f60888610895b15341e5432d873a0cb2235c39929b9118e3619414889b1ef42e744098d66250a203c6a70b3d10160ab85ce879f00f491d43c18c3a134a0cbd539032d0dbe353836e833f188c0cf4341806212f205fc03d017e21a219ec397263d0cdea0d8c6686373c8c27440cfa2ae033c3c34307872e09f43538e3e856b0cc46ec83cf072e5284204840711221d340d68103039e537410b42ab849a22a214bc6150ef909e67bb87ef10723a3a138ca41012e28ea120c1ad147908ce0968afa8423217402841ab800a2a4a0a5c39b008900de4698f2301c1008e0118ebf01f63bfa011c0f701ea42ca002c271009e06ac007814b003a0d3c76280050baa) (ReplayFast.packedGroup 6 0x3f947fd82d705b221f400a84e30b2101ee09c815b018601ec0608ea481874384060c4a728e101ee0e7810329de48240ca8217003604941bc878100f60e34186838a817b021c0428ce51eba4bfc7a6815b02b239747b781092412129c43d400992ea06cc0f3836d10e21d9c05e80090182030c0428157055e4bfc0c88f4d027e1e743f38331063e3e3a0c8c331055e022c04492591b0a06540c8858505ee0d0c17386d5222e440417082da86871b4c04580890a26041c883895d0bb20ab428b892685ef064401781950b0a4f6405286d30116022417b8e07220e450c16c8f411ee20054348840685ef06440ca858527b24bfc369808905c20b6c6e7910b1e821a149168e4c85b7029436982d910fa0b6a173c0a50116022436b910922821ad416c82e105b70054abb895c855f1b4c043808b010a022484290791eba21f416b908920fe361436a8513210d0aae15882af12b9098ea19924883cf0294484814b11d906ce0f381b2848b095415a42138e2a05ec8ba894f26422f820f3c1e7000225720f3c39b141906ce4ac839b13d5067e39580a4830b013c47540a5830a029450a835312ea06cc0cf89e68367021498c81e70f5e23041a18ed50b8e271a0cfc35b070a2852052c0a511cd06660278922830b013c49c4181929e0aac4d040a5942a0d4c1c480a513a9039689590bb07d6445a052c04f12ca029401384ad12ea279c07289148203061c211857709e217247ab899481cb022c04280890456243450882d10fb6209c0cc40ab89c64e1a052c9d5014a4da405580a5141a1acc9d080830116021404484bb08b613dc7c5830b0cd61482055d3a1014a279c05581b3142226ac7b18087010a257429c84bf13da3d92055c95d01561754052871300ce022c04287371f3502ae35380a5010603944c982ad0b7a02aa072d30109821c4c033818501061f941c040ab8e520b9a052d3a113aa02944f380ab142202c40728539135503963898087011241f416d87410e6a421a055c51324e502961b1873d0e8603944ea8181030a040405280ab033e1a5c34e82b10f3e0f9a0ccd31b135505f60cf947881cb02c417080e5074504060c3895c81cb040417080ab048a0b84058817d05c206648bc87130e3a531c2d484c301ca0bda0bec0b1042602ac041817f0306251401a410186c61d0c39e8083074a0404091c0a5015602c41eb817f03060acc06288970426067c326410186c60e940808731098206642108427151104060418363074a0b843a1873d035a02ac058812304c604041f3803522f206640be85651fb5040605280b10202558c0c084bf027a45ea091c1ad01561c4c1588695006a159409187310e210e9617080b1074725740bf8187128a13221c4c04f070b08ac4ee42fd8d4e0acc17e435386a628521b1c7130e82013c1154105830e020c043808b010a02243a5933d1ce61c0c6ae8d6b19d214742e984c5020a041c2954353809e08ac4584351924a07ba19ec3510679029e385857b0aee15e410987dd014e00d205dc0390176319c0388c171d0d02ee03880692a0600e443182eb06a20d4c1b18237238602ea1b1cb271f4e2f0a1a9c2eb06a201c401c8c1506a61914250435380721cb44388767164e218c61e8353188214fc36b864b17850d4ea528bc286a33dec03880688177013c5b84071867a16b433f886300e2013c05d407185d6335c6338b3318e601c48e1831527ba2f421a0cb3317a20f5c62f433d808a218c01c809705d62ca4183cbc907ae3122175c33d1cea0c1c0278b911d0e10b4175433d8b7e0c1c5428e75060e2de474384350ab10cee2699374860f0c1c73a804f130e2af45cc8b8d095a2d82193d167007208ec4c643079cea459c11b804f1722066c743842d002a0bac5c48437268e0f1403442eb971a15dc39788731732212c79742c39a52346436a8d3085171c5c2e7427b87aa3bea12bc6ab244907be048809301b2036c7fa41278cce4e22071c081017216ac2d88219075e0c1c6bf40818b5a02e42ba85b1010216ac2ca81b50162038c390812714b63f8c2d4833d08320d42093c081036a02c405c81ef024e02042d6801701c61c840da80b10aea17242ca80b90e2e0d44a8b8543083e2b64a3c8c8083df16b400b80e30e4202040da80a5016206c42ba85950b9216c405c8717197a100c33294b515b20b6c1de40e381c615d42ca8081036a02c41e98c8081c702040da80b10b5a15d42e485950b5616bc38b86a700ce0f04071833d0e9e545c42a40e38b5a0204353871700ce16c40d880b925ca100c53985ad010206d405881b10e2e019c20186a70aea16542e483c101720b6434e81272a2d02060f7951d0aea1654040841f0832111c6a4801f006216b40f780170b5616c405c90a10e2e038c12b87211ed2076c7538ad90766061c1db85f904f60cc41468263263d095e2d680810aea165422387a081c715d42ca8081083e10642238d49003e16b40f780170b5e16ac05c86830b62428438b87211ed2076c56c8187243a55b2040c5ad03de15d42ca85af0b5616c405c828b0662038c22e867304aa15a435890a104ae014404081ad08522a6c085c3a50ed5038e071810b17d10a2e0f7833103de4e742ba8a0301621acc07185af011e02e4a1d958b05164c5401a81850246233c2d6817b01621acc145943b04121c5c17582c313c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1652004c7d7141a029404280890f1e02f44ac82370c3a0842001c7e919ea01ec0018063014a00dc3eb808501120144004407b8006018c05288210fae022c0428089085a1d44028807b0f1e136c479407b9042022c04284db1341000e3f48cf5006e2834031800308a6501c22987d7010a0224004d37513961e3c47d4003810600dc03d8a0d0e2e000c01980310af212e431484430856168c0e14003806e283404180cb000620fc17181090149000e01b8009014a032c041807b00c61eb450683e90e4e165400182b9006a03042738087013e24dc0b6816b075d027e0418a0d057200d42738087056e1a9438b83b50306047402481050876027c3828276813f03545068fa90d2d021e004808701164214a2e83b50306027c07240c1941a0294045808501823e6c34a8eab021300e44fd40c18106283415c80350012029403d871707d21c9c06089371ec605b434a8383075d03060418a0d057200d403d87ad076a060c08e8105018209da082c00907d202943938039075e23742e1931913b503063828eaa800700dc00485950892020c03d80630e2e28341f48085011203047c28c090006060c12086bb06fe0b7a001ca0d0e2e021404580891f1600242ca808300f6123c065844905f645c46048f85000609a401a8193046a07640e782871f0e3dac1f58f82800702240428c09132e3d2caa28f8d00120fa40c480031ed607dc084888500d1000e04480851f0a0214044800305423962060ca0d0d4a020c043808b0112139c82b907b25ba4444a2e862304d242b42dc8183023a44343b1903d00063bca03dc70f1a92280c45d4063801221d440187e9141a020c15980630c0a33d43e54063941a1fa400480a507d2018c1eb8cf50029018e004803710ea200c50694b9046e10bc387870d06de165201bca0d0106018c03d80371332254c30c89ad006f018c03d887510061eb45068087010a022401b80c1020a04fc027892912ae4cac15988d9016250ec14e8f84827f08dc50680830c3252e40278916820b021c3d68a0d00120fa4042899b009e247c995894f07ae2342060ca0d00120fa405280c1002a266c1eb894e818303044e58a0d014a00244ab853d0071030650680830116021425d8619009e245c06080b125ce562a01bc07b006e18bc5068181133500de04387ad010a05ec082803726562362082c17b009e28340418619018224e203dc10500f6056409f8087010a00243eb808905a2013c3d6825b030a247c4cd932b018653a446841858492096c0438a0d0c3a1eb404180850ce6274449884bb139a4cac52b8fd711c5056608287d70012021404488f705a20562082c7d7010a02244fd810513f61f5c5068009014a0214044813f05d61e3c168804f123e24a45ce80050aba19fc2a8413f91e6061404388fb0f5a2834042932b11da12b4462407b8f5a0294043808500a2013c09f807a82b319cc4df413f810a00243eb808905a219cc5084063814a1334031813f02b201444fd41598fd21f5c11b80bd009e0d74475413f899a056411b813e82b3283400483e9014a014400a89cb07ae256209fc4cd0fd2013c1ae8a0d010624b4494824d122d041647b878f0331018e4108191138d00de02789288013067c4ba886b0012018c09f8159009e00dc38b822b267900de3d68037020a25920c8c08b010a4dda060c7ad010e02140604105814a01140438085261e052c4708b99265626e201bc74b014a020c043808b010a02244968959136a001499588dd030e08ac99e8ce91ce604143818d6b1aba14742118fb109b200dc16c88b882b3255c05289cb1f26011209fc0a513e2281c0a5895e80c7013c031886b0fd21eb433980a5010e0214498835d140e08dc3328051088a1f544df932b13a20f2c47140c391da1f5c042808904bd018e339895e801325d400480a5008a27ec027893901861c54052804500c60b14435877f1042022c042813f02f6084c8ba866313be4c6c4d2413f90d61fa43d680a5010e021409f88e126560d742a989b8827f21ac09f87e919ea22a209fc7e90f5a02940438085119a0d7499582370422254a061c61d1419030699588cc817b021404482d280c70294022886b0fae0214044806313d6242402782d3046e014405e80cb137102f604389cf0f5a02940428b9912ba4cac20e88e080c7018c48a407b91d623dc99588ed118a107447d406380f6013c031407b814a011443587d7010a0224169823700f602f43eb8089010a0b4c11b80a5008a208400a805112b226840c39321036208344ed40bd90d61f5c044808505a608dc05280450fd21eb40418087017a25641af84ad11ba4cac09689b5116a17140c540bd8d4a0294435861d0422190c2168141138d01ee05289cb0d4618741088643135a10b40dd4063814a011443587d7010a0224496825f0c3a1b4c4388767014a01443328261123624a434686b50dae14fc5c8874d0a5900260528975036600241758e75009e00aa004c975001225941cd930f139d00264ba81b303ce018c1cb800880c702942939166801325d443581b303ce213c13180a5010e002452880bd018201ec06182d705b204fc0318014827f021c045908525fe4132061c087011241e497f903a80c7294405e84e309ce02bc06086d30106021c155887d13de20c451f92ff0d2a018c6b2900881831b4c052808b0112) (ReplayFast.packedGroup 6 0x54620bfc003232505de001879a82c7000c8ae415980063ee20aac003247504fe001827280db000c036412980064052090c0030ebd04260019460820b000ca3a40ef8006217a072c0030ea90376001878a8197000c91940c980062132063c0032419030e00187888183000c8e740ab800621da053d0e102e62a6a052c0b90b9d022e06e82eb113d022621b8470810f02644c140838d0201a203ac02d190a020c3408c26805b26740168c7b010619e4613402d825200b463d807518be021c0bd941b15e9021e01684d118f501d604185ad184d00b60418c2700ea300401685ad18bd01d603a80448107020c64285bd0115020e0418c83011602946008673010d020e640808b014a30040418665010f021c63d4083809e2e340458c7d01122bd4a0d808281131b4c044872f10ea200c4388767014a3004045815713a6275c0cd80ab014e2ce2055c00301550226001804f171a1cbc43a880310e21d9c0528c010e4e022c0ab89d30112470c63d82370cca1b943398c7d18be320ca0d8af510862ce4055c31d1dc2456c77886b704ce03f4298824a814b022c055872f10d6029406182371066275c0228c7b0dca014422a8c5f17b60144357820506e224ac36c8642814b1cbc43587e9009e2e34052835c81572f6c1cd8c80814b013c5c68af52836317c11b86e5002a31ec01c823b00ea2ce2045c04f171a2a1c0458c85018202ac60080a5011632140278b8d018e08dc3728c7b1cea1cbc59c886b0662562ca878c48818f022c64280c3809e446a055c0a5011632140278a87171a02ac63b80c113121b9463d8e750e5e2ce443588752a1e200c6248a9d1dad03068d28af48157013c5c6808b190a2a1c396886b0fd202ac46b8af48157022c642804f014a2e340558c7b017b262437240ab81163214396886b109e0294055944b189102ae396886b009e2e3495c8b3913ae00e43598c8129ea029e06f8bda814b022c642804f150e2e34a0f8c5e81172a1c2d7867718f6013c5c68c5f086e26bca544089805a317c64285c30679021e01680838b62317a016c04f010632142c38b8d005a39d48b38b39046e3a1c3d58439156a3122041c681184e10dc258402d98be2bd45c681330f32321200fc01f05960b346e5401f9b260b246ca400f8a12143427e82c5003e1694007802d1bae37b404382c701063682016c50d09fa142400f85a5005a022c1bd80890d1e410a045c50d09fa142400f85a5005a05b4162800f01121a3c2d3808b24360554940809f0d0e534c05286e709465562052c741013f1cec206929a81170b1400d811f024202ac04387108113169c27e850d0a12007c2d2802d058a003ca2080870dc6022432780c68113024c044802f003600c408f89e509950226371918320a5021e6808dd7059237b2007c30b0d261a2c15e801d0066132c262800f10f900b61629115005a1a4c9919441100e4372016d115058a441478e82c70106437200fd2b70b4a448c00f801b023e04842d38e33058a1c443c8910d058e438c31d8414803f1694891801f0b4a448c71982c50b36169c016910d05920b1c7d190e3011a014c1fe402d8b4e166c2d28e330f220c2c043956f211e4324420900c803f022c016801f006620fc2d28e33058a169c2d585ad011244343c8905321f2110c7a7408b80661694719816d058a166c2d38089221a1e4418582bd20a643e434480d10936534c2b585cf0e6e4a4a044c01f1c660b1416482c71f46438c82b865b0829021e0e8891c810b1954341408380a602aa020c15f010607040d180ef2a9a1dcc3dd81f10bfa1db441e87f90f9e010491783e90ee20e3c162805b02ee021c97c8089013e029404580a7010a0f2434982e91be5029e001805f03c614346a085a51bdd022e0018305050e370c02f81e30a1a022c2d28e36814b070407781a3071e55343b68041245e0fa43b987bb03e217f40418177010e4be404482c51c1a0c146f2409f858a0294182809f1c1902966e682f927de0f34154850d06da08841138def0cba021204fc2c5060a376c16582911b5102263e782c51c2a37ec6b980891bc20b2c17c8daf05520a041138dc88113000c0478e4902260c041438dc900be078c27e808b03ae03a2043c1770106068caa681c101de1db43ca838f058a0104917805b01120b34164831728021ae404f80a7010e02941148d73274a3892043cdd51abe021c69e40a79b3a35640438d36814b08a49918e1d274a35b204fce151b3237449918e088113020c0e081a301de55343b987bb03e217f41c78041245e0fa416280891c1a37941828e14811307040d180ef2a9a1dcc3dd81f1071e010491783ed10021fd43ff87d702ee020c2fe876d107a47b43ca83e901122a041ba91d3059e476c06485e8811735541828d4e81130b141b98649010a0a1c6a08de91ac6021e1be816d03ba4272042cdb51b860c146e44083838255343b6883d10cd01ee027896a80c707b46334037a5c604349fd401982fe06c2004c6a5097616b49ba84790aee50342218163076230bc291823128e5000e0529341033e013c49c80370fae283405280850112000c00488ed0f1e256430e80c3042100260048003006e2834a5c8237003225642289406803300dc0048a0d014a006401c40098fd20d740018037129e002447680a510422834041808b010a08dc00a80a726fa)) (q (ReplayFast.packedGroup 6 0x1c64178809b019233bc68980f3020602348f687a3033606b46ab8119027a364c18586c703aa368c6d581c727e104f638991d325a20db46cd83f5075d03261788249263a016c38980bf06da0ebc76c83e907ea0c7c16282c7027a08240fd8cab06161e7c07484fd019232c40ac81c51a1206b46b8413d8e2a1c4c38b873f0e3209c46728d1702065364363953e81370bc403987750fce1dbc3bd8713013602fc078836d07d20eba04dc7150e261c5c38c8d130136066c079ca3b22ce290204dc095013603cc00f86c71b450426651804300d204d40888109027a04fc8308ca8827f1274126413d827a1c645ce87151cea3262084c299021104f638a8713192e1c647318b9c82131c4c38c8b9d04920034651931d008604d40888715054608dc6db82f10212055c03b87750fce0c848e18e63192d042638c8b9d0e761c5c39f8653153204c4639404399460034659847d026a044438a8717090a120c0218dbb1b7a11645758af1092213346788d911b8e0bd436a92008087120c2428043053237fc38b8af11c05010e09a82f1090a11f4088800d04921c5438982a30d06010c0428d9f15d612442ce85a519de36b46d58d351a2614140e59560808719141788483090a092498e847d04de1f143e391ed23ae1dec3b6923f0086520c32a85a51c6216746a28505021238ba021c1570e2a1c5c22c8783099a010c09e8d231a02056c2308d471c66168490d84ff1c7203bc70c413d95d633942d2815b19cd04d61248cac82370a347054111851a32ba082c7150e261c641338c0c810b4d146d3405f845601a201ec6930791008e6d68d9b257a36aa00fc249003e33dc67782c719e5003625187150e261a0c011813d0bc60034651811104be0924322805f20e60a8c6cb8d7d1bc60d947099327061a00f407a81c105ea1d1409a824102a9017e088824900be0a342d280851b2a35e46fc8db31a7e144498280aa810b016c07b80851aea36b46c88d35038214440bb810502ba4a2a042c0850a2232da042c0f7010a35dc69981cb027d021607b81c1027e371c69c82f50155008e09e800d1946097c1248519255229d428c92a90bc6044438a86fd0e261c5c38c8701010a195c22681c9004605b413582711949008e28c92a90c8a0c4408882490e06008c0ab8e8907be0f9474b83b5037221f40ef811b1b42360c6de8e330a12061208dc0f70a1a046c69a813f1a71046e28681291b7e046c6ad41df849237b469f8d61023637c20e4c39d06fa008a09ec00d1946097c0e481df0279017e37e8713051a017a0efc0d301ce15c43048cb48393044412f82490e261c5c1b6932705460e741be85cf0c1237dc6c68dc510b6354209ec11104921c54389813d039236ac6fb8d8d0d060a343228dc504de47b43b6954d1a590726389871703be182475683e4827b09248398e0f03be0f92088c7130e2e185408881690b9d00360068ca281d70a34667400d89460724139864504be0924006811101d617ec304813d02e60d94011413d84921cec20686fd0e060a341c8929b02ae098409e80f725aa1db43b991ed0f7609bc6e28d771b72073490f413d8492379c6bc8db30dd634fa075c1110e261c5c2b485cf080a13340b9828d04c203ac2b8917f027903ae01e824901d6041c037876d0ede1e548f6877b03ea379c9778d3e83eb09bc0218cf0822304448c086150ae204f628a83f080471c4c38b85cf0c120fc2007c2491bda38646c190d31a0100363898717050e16942e786150c1217ec03481c904921bf400684811bda386470180231b06348c71c82f3051a06fc1f5815f03ea017c0078192801b1c4c38b82870b4a173c30a860904e6191412486fd0e0209dc146809f00be1ee409e8e271c2e37ac6c08e2f1b760bcc07b81bf0a1a003209ec7150e2e1cfc22c84df0abe4bd409e8c8084ef09cc12f824914ea09dc6ff428780d2072401e827304be09240ab816d02d20d9453a82771c06120470b8deb1c6236040df819084ef1c5437f87170e7e1c0422c84df0b421a5c2ec8c80839309cc12f82490e2a1c5c6ca8d9b09460bcc03482771b4212046cf845909be13b46d18cef0a0e072469a8d13050e055c0b48f73037e35d2143c7130e2e173c2d086151b5601046ba41c98492365417981c92ac2344a13bc4a30492365407b87130e2e19646c885a51a6a078c0ae81571c9e35d2076c24901ee03b467b42738e2a1c4c251868284cf08ec5b540cba9a2032a131c24d19aa012c663426182ae09240b68cbb1a32345468f8e951a19097e14c8cae810b1c5438984950109096e6ff84ed19f1093601f803d1b3d092ea0d8a7a848309046a14249853a32ba120cccf02ba35f211ac50b1ee508ce6648cd90c8e338a114c22900d108ae70582298906380a113c6b3016212dc21f84f884430ca42ad421b84b609244f74217a6fe1502078c0f1059a0c7a041c0890105084e5c8833715ed074612d81d084230d54ab9420184662e420fbc11700d907c6351834c83cf3a2c2cf4047808e08020ebcbf11d5219d410d878d07b60eea061c0ff0a06030a0e8c52f00a1073e5cc8fb51929070e4c48050837711045b640fd837e141407e83cd0ff6030a0d9cc8905d62cfa0cfc1ad102d017e37f871523b9000e001805e8333000c34f419580060b520c9c003079d064600191ee830b000c74f41818006) (q (ReplayFast.packedGroup 6 0x68c6978d00817f00fc05f85110a12049c72140bf838205fc05f82f5051a371a05fc1c101ea055205dc1c101ea09246f686e30b4a37e469f851102ba05541249305051a36ca02fc09b00460034001808d00e6223437e87130e2e1c0422685cf0b4a055c02f805b049235e46998d0f01ee1b8c0e585e51b1e47ec17a8511018d017e046809b0e261c5c2e78157004600340018073013e00fc12480f50382017c68c86e31a620bd4288815480bf01cc0e0809b0e261c5c2e78157011a1c0437e844d0b4a008c006800300b60924aa6876d0ee21e542f28d3f0dc6017c6a9409f911a092437e87130e2e1c046f58d8101ee027c2ae844d0b9e16940ab8d451cde348204fc88d1b021bf438987170e02027c22692b1020e34840208cfc813f17ec04f80bb0a2214247188e2927121af428d40bb911a36042fd809f01761b8c71840bb8b4a35140ae81c1049237ac07b82f503260a646cf409f911a36040e082491bd603dc02d8e270dc6143471882f501ba1ff42f38d8080e7026c034808d0046000c00687150dfa1c4c38b8701013e35442d2844d00e638e204fc88d1b1a05740de82491bee1b8c72582f501ee01a404f8e2f007e12040aa8e390a16049c720409f849237dc17a87150e2e116426f84ed1c8208d4684409b8946000a046c0030946026c6be8e0f011a008c001800d0e2a1c5c034809f0aba11646ff84810b4a380a04fc069038209246f180f700b61c5439d87130e2e1cfc14585a5029a28643298e03090237fc22c84df099a096c7e88e07103a0bb49f887788137000c04693fd09460924839871301361854145409b849205a4839408d80060fc42498023011a00fc0068e0f04921c4c38b8d431bc6072c3718e1305ea144404d81571c9e090204dc2491bc603dc0aa408d80060fc4249802304921c5439d87170e7e350c6f18dff15d6106422c8e8b19f213346cb8653059a11b2039c4810aba11647174023804633840018529001a1c54389871707e21194249806900e6157422c8cd50a021cac40a848880e7124c65f87130e2e173c66781570926072c02e8249199a00344468cc3197617948fd86e319c6017e28881768047338400187130e2e333c01185a5254a336428680610492333400687150e2e158c2ae861508b2330c66a81c108261b8c6718177241611bc1468232804705b4667400380be333c02f8023197e169466c8cdf001a000c66a847f06d1000e02f8023197e05b466f8ce10a06004c00686d30e2a1cec3898717093a173c22c87830bf6186c266921b0a96059c669882b19920734001405f80460034124873b0e7e1bec36987150e261c5c02d931d011a017c04f836908fa120c242809b08b21e0c24884cd045638e46f685cf2436140c2fd8e1900e6152a04fc5a51c6a0da4722850d1c1609246fa931d0e2a1cec389871708fa12042e78e2b0c361e0c0b3921b2502370470f836d01de1f1c43482991b4d017e124800d0e761cfc37d8023011a16ec2d2816d00bd026e2d28042811b1bf43808d4d065e0fc40348491090a3512039c82b05e60562021ce271c56120c66a4023801a199c33f81390da60fc49c4802300e6010c0e58e4519c215247204073801a1b4c1248df5199a15246f840438e7e0924006867f0cce04e41f893890e761bec0118469082201a402e804319be338466e8013099e01cc03bc2f101d63322039c5030195010e2428e451c7a142408d8dc10252056c69440238492003439d873f0df604e41f884911c5633546f58e2f0a06072c01181291b760a346ff402382b63482009c249263a03fc666400d995e004c0b8804319460924006931d0026055c03b87750fce32bc1d4839d00d204d408885cb00460234039809b063e0bc4654409b8e2e1c540828327181d02360068cb3026a042436a800d008601a40098ca304924c740ab807700b61db43368319194e0fac0b18cb719624af465a40738e2a1c4c38c8073181a51245b540738e2e1c5405d8c0e804732bc14c800d008601a40098ca3195e0ea41ce8109026a04443368073194e01a42e580230e2e02ec38a871918f62f94a45865e804701a42e580230e2619ea011c6d504924c740ab80770eda2014034819b03621be401193a71c461b1c70d84ab093a385a011c6d50046371c6dc8db1257a164c6e240238daa016c1788163011a230c011408d9ba6377c95e8ddc80e700346594013995e328c00980730532329c38a871302be2a6c395886b109e2a5438b871315361c6452182491cea25ac5418a352842562c53b4073995e0a640098caf02120034651804300d204d4088866d195234a4124931d00b60bc41618d0f1a264bb405f876d06da058c04f92bd1a59004e00680131a5204d40068111002637041788caf0492328c98e80430e2a1c4c38b8719007601cc3b6877505321e8c3f38da7017e0db41d7827107d20fd40cd80f11c3e341c0d68d6f02324b42009c04300d219b409a81090daa32bc124800d19464c7402d804300d204443898299027e01cc3b691ed0026371c6d682f1017e0db41d783f51c4605641368e4b0b42354a009c249263a01cc3b7877b0eda1e8c0468d151b224b5c009819b245633c408181ad1ab6046404d88c31b61026e18581d51b8a071c0bc40138e261c5c38c8a4100262882046c249263a01cc3ba87e70eda016c38a87130e2e) (ReplayFast.packedGroup 6 0x1847a38187008a2f92004c045113a00240c58c948013016c0229375085a00fc2d5889d00da3b04004908280c315dc00a85e10b2900fe2d8805b002e011401f865f0f3100fe030805f008a3e9464c803f18f611cc5f24061808a01a42d88c53041631b202fc05f008a016c030806d9602469454a406180be016c02285b12a41017e02d833100be2624ac5405f80b6017c0cd804507d232244fc8c530e5a21ac419806102ae3e940f58c9880c3314c0348a9508660204636405f800601147ee8c9480b7005c0228b9480ab000c11f4043800602c412c938d044243f424f8ba90149004e11b80c5078e004a01fc3a90e9a151c023910f29f100f629b8068806710dc034402f800652ba016c0c505661ea455c8c1a804718ac01782b906aa0844a398864803b0db404b801d15a6008c5fe804f28362d9a011c72b10d61fa4011804f16cd008e46b85b114a900761b68097003a005411b801fa386282200ec04f26820db404b8b95003a03843f4835d046e1ea45f2401d805a0db404b80e1168600740028be4803b1a9464c831d0e561d4c9ef886b0a521ad43eb802d09761a6c15284f68027038415986a7077a1ea4a5e81230029003e1789200800732bc1508002801b043428c94288007000c33f800c8007003c667800f00061c5c389801d19b201a40098cd508fe337c30485a1197e00343718ce30a1e092466682f50b9e055c4468cc303ee32ea009c00f0006004c2d08cbe80271c5438b8459001e007466c806104923334006873b0e7e007c01184ed00aa118437d8cdf08be004c97e8077198e337427f8249199a000c00686d30dfe1cfc01e803319961a749f586d10fce060466940338066000c29284cd001a1b4c37f870329920c2c00290c7057a22641ee8cc30bf606f4090403d8006003436982490e7e0b1444582e5018206e43cf4023801e1c5438b8459099a0924666800d0da632e40118ce305ea480497e8cc6804732e438a871708b213341248ccd001a1b4c39f86e309ee106c74581e7198e480417882ef199200f4665401f8cce003200ec59d0005003e001859d00d2000c2f187150e261c5c007801d090a12044808e350c12467c0d0401d80d21c5438b8459000600341248713008637ac71384bd0c121b8c6c085cf1c6216840ab82f50a1e351403681171a41003e0348003001a1b4c12484cd001e007424284811c6a37b43718e3b0b420bd46a3801f1b42480468084e31c66380c285888d0156360a00fc4810532380a00ec0690e2e000c00682490e26010c6f58e270c1203dc37185cf1c6216840ab82f50a1e35148db8d671a8a09246f5800d0dc638c417a8157099a000c369801d04c6367c19180ab24020fa46c0819f19f900761248deb001a1b8c71882f502ae03dc00186d3003a33f400f82c506421f8c69087710289007e029945d1df9007639f809505c213e2007c4cd0006092438a87130e2e1c6400e8ded001e182427685cf1a02055c1ac82c5059a4f3c6d0400f849237b407b87170e2a1cfc03e8003001a1cec38986fb1c6a007c2e785a102ae351c00784f71c6613fc0118dbd03c604a470c81bd10da040c6c14023851a380a007c7171c6a0034124873b0e7e1bec03480030e2a106c23082291d1634048c58d23010a360c08a800e803f0034124873b0e7e1bec38b871500fa01a4001860d1b06007c719841b08c23a2c08a8d011a460214007c86d0346003a00fc5fb1c6a0034124873f1bda03dc38a8717099a1b4c25484ff230e53c4416841129a1007638a87170e7e01f402d806900060034124873b090600742ae860d04ae362400f94f11c7a1044283803f1b4e008c0ae85a11a9900fe0198d89049237d4001800d0da61c5438c926d07b206644368e1e804709246fa84cd043e4b5200fcd89049237d400187150e2e106c2308e8b1a0e04546948da710da057c0d1917d1c3d007638b871500d2120c266800304921c4c2e785a102ae00746fa8d4d003e38f420d84611d16341c30b8da6803f01a42418249001a1cec39f86fb0e2a1c5c03e80030a0e09246fa931d02ae1c0c08d8dc11e5a078c0948e1f037a207c436820f1b1100760018517001a1c0c00e8005218e17e200ec00d0dc613b407684df0006145c38987170b9e055c2d087150f06092400e85f9292e45cc0dc81b502e62cbc00f8023260a0a340ce8ad08047141c0aa401f849237c47218d4b1ad60bd428791b6803b13b407684df0e261c5c2e781570e2a1e0c26687011eb6066c00e8ec71a0500760768157026e206c3b888788007026c38b8715007e023438086fd0e26000c00684590aba113420c8e8b09da137c2468fc524fa007412481e70f061764381888d036e093c160801f00462cbc2e781570b4a03b4266807300be070403783590eda339c67287950bc9017e1ac8cec807f000c046809b111a01cc0348023001a092404f848100be00fc6c18d790b4a03dc3718d331b1e072c17a8511053235d40c9815b1a1d00fe01f806909021c5438987170aba240405d85fb111a1b4c37180c7017e055c0af8299002a066c0f980c90b4a3432064cd4704d6386205fc1c10e2a1c4c0348717120217ec240805b0e3202fc71d8d4705ea14440b6819514860dac12540c78dc600fc03484810aba02ec0e080f50ace17ec02d815d017e38ec17a8511032606546918da10336)))) (q (q (ReplayFast.packedGroup 6 0x260128009010200aa012c073007e025c0048863067a015435381ef004a00e45e44073807e025c0048863067a015435381ef0072335c5e8403f80e6335c051808f0e5621d44018025179200fc1a780090eb6459a051c073004a335c62a408f80e6335c047802500124b4c15a8bc6811f01cc395886b004a052c7428bc8807f01cc012803e80e700940158bd100e60d3c03a8c1d017501ce0048f450073044403a402b8b7e00960158025011e01a439587cd10d500b68b489ee804b4b4c012802b807202e4004402580121c9c015802500121acc05181ef015a023c317872700e600b4231868280e700ac0ab8039017a0e745e88529011e01a4039872b10e2204c43587e9099a002416284372972121c2458075047a08e41ac84bb0186105c095835e818744c42768f9a817b023c004862f17b61acc9c984bb0eb900ae05e80090d66028c0f780ad00721c9c058800301be074c3a7802b03fa04ec307837717ad028e0178009014601d2056c119001200e4198958b015a02e405e40ad80120cc43da82ad0d6600e4445835124b203a423187270b1e023e2dd808e80ff01fc1ce814902e6172c4498ea917e21d5c9344025a73a081405886b3004a0402047c009018602b404740dd896601d2056d36b00e9023e00480c31dca01d45f480ad044e12ec04785228187030c395886b074201ca061c5ad00e60d6c4b540bd80e60d6c4b58073268e406a051d0bf042d023e15894c480e7013c5cc8073011e024486c8074811718143f24073809e2d84004861900e9011623c807480571cac438876710d6213c3698009017a02c4359872703de1d3c31982372b16074c18a86db0a5250fc44a81b68023176403a400980e600240a58b170012013c022872b10d64ae401582ea8013002473a801080f315cc03a400980122c5a008c5890013030c03c833d0e5618bc175800928a6459c216823700ea004492b8a35167e30e4591401180ea022c10c801500224684a2180a326ea20bc68840c380f20cf43958875100621cc425836d0c5e0bac004802701162a9c5188b1f120a2cec1f783f32a224ce417981cd018501e608a8075001216ac2df937f218101de2d6818a8013002402785b1069501ce02783388013013c00485b705d61c8a004c62f00ea061c00481b080e31a9ca7340318b6e01c43958873109621ac3f4814f03c200c41ce834904fa16ec1a78fff00d2479c0b7827d009e0a8c3338237034e28041cf403180e2002403980311d5201e41a780771e5a0a14445801480f301d4004803100f201cc14280151116292a03cc03100122fc47f4912900e100c6038832d00e201cc004803108d6094c1988079002a094405794048063083c038846b073203740a78725001203840188f03128209ec0b5951f28b20a1400a40e180e203740398727006a15fc0ff820f0b765354074847526c6075444384010d050376039804f0e4e2fcc1234073809e01c403985e3289e01d2039c1e1001216c43d38b91066e084c1758aa480e316c40048097009e2e5400480972a410026102872700e6002410380e100e203ac33f874e80e301cc004820700e203743868be5040a01cc78a807481bb01cc004820700e22f9406e82050e4e01cc004820700e2038410181f903c200844789213052a1d3c2b780030366326408d8c5281bb081403980e10406036c073899300e901ce06e80ff00e622cc03a4073840a080c03980ff840e2f82039c02100e503760f082070b620814081872b10ea200c439884b0c0e1e9c281812113f2303c1f983ef01fe0bcc0e680dd0ffa17a2090c5bb01130224034410397fa319c3d3872b10e6212c303887510060db41f783f305e607344e280c38f7e030a02dc313205208341d5874d0656040c1f485b300b6327a08dc5391b1605c470641198d561d2c0464115973601d2088c18705660f5c1de8fe1120e234a033c0b1056652f493880df0c0a094c19288bb0f09000e0018066821b000c36e410980061602082c0030875040e0018fdc8203000c3bb40f780060b7a079c0031e4103c6001862481df000c82140ed80061e92075c0032525032e001880c8193000ca8440c780062ea2060c0030dbd02fe0018e7a817b000c8b040bb800620ea055c003140902960019174813f000c9d9409b80064aba04ac003045902360018740810b000c388407d8d4e3d1427482b3063621b429940779e8a01ce79184d680db0954009406188a24f0c10d405f8012004c3208fe68027004c004805100be05ec4c5800301c210c4028401380ea002430e801300a251cc25d805f02f612b452b82310afa000c4b48f410761017e00480510026017c30e80750cca208a02fc00904ba007602780bd1731004e3398009809e017c00e80130072002404b80e10e5e21ac0308b891cea0d02030c7e91d0a29dc7bb8b788027017c004801d00d2016c19e8097040e0384030939d0026335c18340138006025c19e8ee501c208fc5e8801322cd018619e8097040e00e47bd872b10d601d4a458b5925722ca202fc01d0b560cf202dc01d067a16ac00e800917fa00e401fccd717e90076004803f176227f400e80e117ca040403a403f801201a4027803f003a2b145a8941b175900fe0708be50e5a21ac4198c6d1cb6314c2568c7a8013016c01f8009008a17ba004c04518f6005c02f93750012) (ReplayFast.packedGroup 6 0x1d3402380df009e016c2d580eb1f8600140988028801308340d8809b03b600240659124801308340d8874d067e103c893805b1c5a00bc00d81830011026e106809b11fd01ce03b812d00e504fe002812d003d04f67ce9119059a437a09dd51d01c5019603292231c5902163928084827303fc008413581fe01d2034c48100d104ae2418068825314fc03440758bb601d2093c5dd00e9048e2ef8074824312ec03a411b897e01d208ac18d00e904462f68074821b17d403a41098bee01d2082c5eb00e9040e0c780748203061c03a40ff8afa01d200cc1fb003103f69d48896801b129400640f787f24f4a01bc497006d030e317836a815f1ce485c409f9a5e1fda016c023015e139c016405581fa1ab4692804f00aa0f0c00380f7046e027c00280490fd60f5c06140fd8566001a07bc74b0d5a0232000c001193503c60008aec81db000410040e180021842053c001014d037e0008a9a8167000405940cf80022122061c0010cf502fe0008636817b00042f940bb80022d1a05bc0010c0502d600086a8815b0004214409f80023212048c001188501de0008b7680e70004571406d80022aa2030c0011679017e0008b2080a300045a540498002304a022c0011941010e0008c5a807f00045f6403980023242018c00118e900a60008bce803f0004582401d80022c2a00ac0011575004e0008c70801f235c09681a4801302dc1cb91ca800f000464f4005973e000600e8673000216c40034001800e004c00f80150b5a01a400e86ab006200040048d4900da227c10c80050cce00a4229800f1d7200e4862929d274603540244039800e422c00e400f800e004c00f90990b5a184c00e86d300621d8c534828f1ede42bc0078db68053001c2d687271f6500160098007003e00542d68d49003a1aac00280290cce4542014c013000e0074002800100da0864004889f0b5a01a4150809b02c10016009806d000e007c00a85ad1a9200fc2298005012622fc01c828d016a1c9401484bb096a27040a8816b21ae06240cb40298026001c00f8015009e352400e81ab00ea001c009803f0e4a54941c883c3005100e6333801c800b007433380070026007c00a84530b5a0074355803f0062001404d810d2a82034c15f80b501da3d6c03a40058012004c00e801f002a001463d401f803a19cc00f401d8086011401c80070fbe00740214045800e19e402f4043808600e4000800900ea01440308c0b0072010c0288009008a324a030c0390086002403a805100622d02028c007113a01da022c007007e00244fc80bc8087004c0284039800e00e44ff809e807300245f2804f00e500a6009800100124342009c0070102013c0098061039d004e003801300be1c9400380a30072001c05d844300c2004c02f872700523b9442c80430d0500a6003801300be00e405d845300520114056402980721a94030872b10e21d9c0008009012200a44b6890310c21bb4294915b0dc627ca05dcfe7000d02b608480f7069e0d1a051c57700e9018601c800700c21b9204bc4c100e900e604b809f000e020404b80390026017c03486e526e6407430e8673089e1fcc813856103e216ac21086cc812f01d4003800117360cea01cc039003b00740034085869e0212009c5ad000d00060098001000e025c02f8397048a131a04bc6790027001c01f80130002013c04b839b039d025e01f800680a3005400fc2370012007a000c05100122fa40008be480db16ac0034051800e017c33c809e8063001c01f80138172001e0098097108600c44db80068063004c393803110860954a55806d0ce601449dc839d03ca16dc3a7403980123252009c0130e5621ac3f4800719ea025c05193730c3a0144a0386610071028e05680a3000e1e640998be9004e2c0a056cc6f1666028c633872b10ea200c04b800117fa02b457981e91de219cc63940ad800e025c8e18075046e2f4425680508027004c04b40a38176025c00380bf014601d40568051083a3b42009c013000d028e0038097017e262403a861d0ce619940518050817f025c0038013012e19cc5f58097017e00045f440bf977a258c05e8b168177001c59980970ce631cc4e280bb0d5e02945fe80bd0027262400940bd86da1cac43888750ece200c3c3915b1de23b7417f80fc8177025c02880ad846e470c00340a38a9a208a009c6790025025e004809718d9027e0048be4812f4d1c0038131013e00c600480970062028ca458be48147002463d409f80122a5204bc04f001214d2003c04f1732013c0048a09000e19cc5ce4007809e001c5c48abd0012282404b80010e5a21ac410806d161a050403a842d0cf239dc03489c916f1025e0048a090d4618740e8804f000e2e2449d8b6d012e02ec58682550cca44e41fb80510cc203c204bc04f001228243968097161a01b633c806c812f21c43b3886b009e0024504814100ea10b433c8e770375001e0278097173a027c0518007061e02b45b640bb8c3a1cac435887100ea1f5c3b380cf0f0e08dc35a896900a102b6351861d03a2013c4218b0d12761cb443a88031dba0f0c5b086bb084601d2051c04f013e2e6442186a30c3a0744027807516c20f2ca74409f8012282204bc0090ce62822047c0852a7a51e484a9479056602fa039c1c316c100fe2d6805e807302ec03a402ba8ca01d2012c09f0209)) (q (ReplayFast.packedGroup 6 0x8c092811d004a301438291df005202a479184b50d36146401680a7042a075c2e1807f01e500b61448283018900a62cb8379014d008e1a7935505663a8455c86a703de09a40be8c050bae009200fc007000a0d3c9aa86a703de040c1598003003e008c3028498803f000c1a782b309d20dfc353808f04d2028414e905a800b00e40168fd50006001c15986a703de0014062905b00a6008c30288bb006a040c9aa40058072000c01380070052000402782dd000a1ea400f8031114e010a01cc02d000e52f493880f7278207741498291014d00b60018007056617048e083bd0a3e00e415983bd0d4e07bc0158115056647042e0851f0d4e03f48bd812120b500ae15983b9008a1702014c2b30d4e07bc014870d0d3a00b41de803d005601160508097117500f6159870d02ca54f401cd27122f60ccc08a80fc805b00a4353955b054e01e2015c6a7005a027a014c2b30d4e1e149928ab701a64f04188905b24e200b434d40278896001a00ec01d00423f0a00ec00f00b60074014802b0aba1aac1ad8031002e228c2168027000d00ae00e86730002016c007802a8053007402d800f005219cc000802b808600c404d835b002e1632014c01d0232016c1ad800f002e016c007835f0fde1ecc0288031003e012401c808710fe03fc003804302ea0484091401d803a0112013c12109e50076028805b06b60074007801f004e00e400b8793000e03fc0828011024201d402681a8804f007c024892f0061007600e805b002a014401c800706b6003c018801f007a000433c81290b164cec41b85e3104a00ac02189bb2599007602d800f06b6005e0148030802b16dc004400f9fce003c21685af002a16b400b8005046e017c72f8000802b16bc00a805f01c5005600782370b5e017c000804f000a18cc42b84dd00a1003e027801d004e16bc00a800f0b5a01140948038804f170c004401d8b62017c2d780e300da16bc02f801d0002005400785ad016a16ac1d78061043202cc09480bb213100762168fe6802b16c4023805f0b5e028c01385ab0b5e01b403b400f809e16c4036800f0b5e005405a801d0b5a16ac1d7877d00e500562d780b5001e005400e806d0aba16c403bc219075e01ce0598d7e801f16c47f38009003a005426f85af01be02d42ba812302ea007c078800f0009011e2d7874b000e1a8404640158b5e017c2d6801d0b5615a409d8001016a010c13a85b100e6005200ec5b10b5e00fc2d7805f003a01dc7068da9000202943528047015608ec062805080ef16bc02f806d0146009c2d580b6803b013c00e406197223984030401d80be16bc04080ac802b037c049801d282e005403b407381be01cc07680e104ea398400ac015259a4d9483140818b5e020401f87f7000d02b60008da9000a026e11d805080bf16bc2d685ab13fe19cc056856900da15d42ca85b10c8218e406f809b016e0ebc04080b928e2461414f813d217a01840f6805e813716bc2d880df0aea165431f863908ae16b42d589ff0ce602b42b4806d013602047a382bb214202e4121810a813715d42ca863f017a026c201808c813716b42d885af00da02f42d589ff0ce615a405682a101be042c850809a817b16bc2d880df0aea165431c86410b5a16ac4ff8673015a15a403680b928e2461414f90bd115604f405e40b99ffa527c78780ef02be047caa540b7875e086405990bc816b16bc0528021014502962d78006814716bc01f409b8b4201e2036c06d0cee02d4036c04f00d9024e0309417172101b62ba85af0b62165400080df085a01b40498005047618d442b87f1027e5092049c5af004e00fa036c5af0172014200ec01d01be01b405b88c720c5008601386a30041016e0278004804f013c00080271cc60012023c5ad002e0012013c00300a1008608080270126033406b80d901b6008402380a5124d009e046802700b6026c38783bb077e0c243b2409b8c1601d202dc1110269009e0468003004e026c02d811b008e048c29283948137484c1df83bd0e1a4d4a02dc1b101361d3c00180270136016c47886ee813707ec1c9405b9dca040405181230422172404b88e48007040409a800300b655c40034003800e0404159855700060ef4049811b00aa0bf43a7409981fe01d4048c109021a249a023c101024d00262da800700121d340754009801216d404880190d92026c023804d808602640284047809e16d400c85ab019d00262d58091003216d4082809b008e53640278009019e001405f835f12f6010c26a8d2a808f1d3430d4019820a16d402680c7061e0004048874d01d6011c71687690a8e0e5c456804f0012030c00c83d10aaa0014028804304ea505a01ec03d0009030e71687692396288c362856c813716d400f40918b6a1d34001800680cb44dc034913e808f011c187804d8b6a001a023c5b50662013c0048005000200f65c78050805f030c4d940139cf201a47fc40098b6a004c004804f00530014099801e802716ac0184009a24e016c3a6820d0026186c08380090362029427785b30b6a16dc026930d183e4a640148583014e0a74080806480530e5c053801b8b360042009c20d0362076c00988ad072e151c2f8892080271d34023804f001208340d8805b224e16ac85085b501be006c0268609021616cc0148131012200f40094029973a00f403b401b8b6a) (q (ReplayFast.packedGroup 6 0x72c0a3850923f600045ee80550ba2148477c8eb902ee3c4a000c003005a0094002802700a200240008599012a002c784836d1cf2169474881170b3a3c440e581470f2e20649c48f0d09563832005c00f0832015c960863d1d1500260028025001e002c63480090c821e0a005c003005a39e4003802506da010c2b48eb9099a002c78484df09da007c72e91f51d21002e00180431d72001c01285d10ad24e7401f8ef901f6148478982f51e16143c0068005006a0a140648db70e3601249f38f07037e002a006c005000e0094007802d02d6002402181af020e174404c4009809e31a4097864100ae4f4451c8264800b000c6688027004a51c468e8005230a06dc0094005804e00941478db7053e004400280070012003488a911308ee383402185691ef2119a006c19b004e0094a38800d21ba436c23b8e0d008606da006c2f1004e0094a38802d06da536c3e2877b24563e647cb8477101e38340068f9e8013009c012800f002600a47fb80090099004e013800f00f500260198008800b00140038027004a109423d80d5002651c410e8fbf0039004e012842525c611ec01380470b3a000c00a40058b32000c0168085003600140098ecc803716742d28027005a14540238061070e0a3c00180250029004e2cc802d010a00949c4859d0b4a001c001836d253a11ec20880051e123a447888e79009601740e58117028e1e5c0728223044a36dc776822f00e21d82002c025004e4a749c4800728e200dc27a801c8007000c0128020800701ac0128003007600140118e0c800b001c01d80250ad200142768b2e800b01ac01280048007009400d8069025638340098e0100860094007800309be526c00fc5a10271004e012801b02563834021806b004e003c02780070ad21334017806f0ede1dec009802b09da3dbc7e4809d033625aa009c025003601a40958e0d0086001c2b4802f00de1dbc3bd876d0f2a007c01c85a1100a1744290804100ca44d40e080310322004c8894041804a006c034812b1c1a010c0038569005e01bc3b7877b0eda1e5400f80390b4200942b484df027100e62669025209213b47d7881d1e9900be0358be701ea13b4015401f805a0db498992391f91006e016836d00361684825801f008642e407a923902ba491200fc02d209600941b68e0d01f23fe400f81428037004489e806b004e0094007801b008642e40228005225e00d4020815f007200bc277808c808b010c85c8025001e11642768ff900823e62021c027005a054c022401b80d600940078c69003600d422c84e50119006e89e80251c1a006c0168ff901f20db4825801f248a192201ccf9700d23e62018c4cd00d23e5c9868137226100562578014805b004402c802d00a600640128015000e00e464c8129001e00c4636403980320094003801d005a005402c81ed02ae014c00780430072398c13c8b328073003c01c4043801e013c4b580288073005c00c86b3273a02c4021805f007213dc9e88783230a252c13f805b054501660128059004e2a5202cc027001e02245414053804a00b400c804f172a014c0138a4280a700540278157001e01645c48b9d006604a43188851267100b6012802c803b15a400e8e0c807f044c01f404380a64e7201cc6b309f500b60078043011200e200ec02d00290026004801c8027002400940618012138202fc009115d016e004872880ab002414b405380121df2028c0091de90136004889e809300244f0404780123fb2022c009242d000638f8000808700245fe403f80120d1201ec739000100e60048c0e806b1ccc0004031a9124ce2016c1291fdd00ae0008739015e25e403490b6802b000433e804f001e000433b80010012319c00a8b9113d2322401986cb1cbe322c548823b167e0eb4700845900ce2f8200acb9115fa003c00a81330022322401988a28053000400485b5111d005600a8c67003316d40004015801200045fe81e90bf616f4004804f043225ac688400980020eac0138009009e003c4d3400980120054104820d003240fc080880b01310066080809907a20adc1de4015802a0004007808317a10056000867717c9004633b8000801300043a3840f053e000400c80250012005400780270cee11642b480110fb24382008c569001e0d9c0179132801300043a39507004e0024772840b081e0c0c0d8809100021d1c205840f0606076407480ff01ba0042013c5bd000100667d28025001e006402c40258d020002011ce7902563fe2010c5990b3a4e2400840038002000c22c401d97fa018c2a740178cd60002003c67d0001000e33785688003003c02d803f003a0144003802106b6005c001823706c21fb4422844b0c66000200ec2c50039008601f8021000d007600e803e803f04ac6438ff8802715a426695470226039c1a282c506b100160098ff68007000c92880068007001c00280551dee000c15991c1264a0d5c00f802301a2022c356833520b5008e8e086bf1dee25dc44d802b24e1007e15980c1252d0016003801f24e252f41488007003e49c415980051d4252f4149834f0d4e07bc01180a7021e1bd414091de8047001c00f94bd000a0d3c9aa8003023a094c011401f800e00141a782b31d4213a435381ef003e0284791807d0dea046c3858010803f000c0038005003e0d3c9aa82b31d4213a435381ef004e) (ReplayFast.packedGroup 1 0x1e8019002e001414d8003004e003c0278e7912d6000c0168e79000e009c012836d001216942ce93891d223c44786805d022e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35704 : (runProg 6 (evenMask 217) (s35704,get4 s35704 0) p35704).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [57, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [30] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5943 := (m.poolC false [46] [57, 60] 1 0 (by decide))
  have Z5951 := (m.poolC false [54] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 23] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 30] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h74 h84 h94 h107 h108 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s35704 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,(R (R Z7136 u28 28) u74 74),(R u1 Z4 1)⟩,⟨Z794,Z4698,Z794,Z794⟩,⟨Z1650,(R (R (R Z5631 u45 45) u63 63) u127 127),Z1650,Z1650⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R u61 (R Z6539 u28 28) 61),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z189,Z3915,Z7346,Z189⟩,⟨(R u84 Z997 84),Z4866,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1822,(R (R (R (R Z5834 u45 45) u53 53) u63 63) u127 127),Z1822,Z1822⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6743 u74 74),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4231,(R Z7633 u28 28),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),(R (R Z5046 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1984 7),Z6074,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2952 121),Z6833,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z629,Z4490,Z629,Z629⟩,⟨Z1375,Z5377,Z1375,Z1375⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6318,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3382,Z6966,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3672,Z7185,(R u65 Z24 65)⟩,⟨Z811,Z4746,Z811,Z811⟩,⟨(R u65 Z1698 65),(R (R Z5671 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),(R u61 Z6583 61),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z285,(R Z3994 u29 29),Z7406,Z285⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4927,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u116 Z1860 116),(R (R Z5872 u63 63) u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 Z2800 126),Z6766,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4274,Z7709,(R u65 Z428 65)⟩,⟨(R Z1205 u20 20),Z5245,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2021 71),(R Z6138 u74 74),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6857,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z657,Z4531,Z657,Z657⟩,⟨Z1432,(R (R (R Z5430 u29 29) u63 63) u127 127),Z1432,Z1432⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6374,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3437,Z7009,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3754,(R Z7238 u28 28),(R u1 Z40 1)⟩,⟨(R Z887 u20 20),Z4797,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1741,Z5714,Z1741,Z1741⟩,⟨(R u116 Z2602 116),Z6662,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4047 u63 63) u127 127),Z7454,(R u7 Z308 7)⟩,⟨Z1074,Z4956,Z1074,Z1074⟩,⟨Z1914,(R u61 Z5963 61),Z1914,Z1914⟩,⟨Z2855,Z6787,Z2855,Z2855⟩⟩,⟨⟨(R Z515 u43 43),Z4346,(R Z7754 u28 28),(R Z515 u43 43)⟩,⟨(R u84 Z1227 84),(R Z5299 u53 53),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2048,(R u61 Z6191 61),Z2048,Z2048⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R (R Z6891 u28 28) u74 74),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4582,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1499 u125 125),(R (R (R Z5531 u29 29) u63 63) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 Z2280 108),Z6430,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3495,(R Z7063 u74 74),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3824,Z7273,(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,Z4842,Z909,Z909⟩,⟨Z1763,Z5768,Z1763,Z1763⟩,⟨(R u116 Z2693 116),Z6723,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4107 u53 53),Z7532,(R u71 Z329 71)⟩,⟨Z1121,(R Z5008 u53 53),Z1121,Z1121⟩,⟨Z1953,Z6018,Z1953,Z1953⟩,⟨(R u116 Z2909 116),Z6811,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4416 u29 29),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z5339 u29 29) u63 63) u127 127),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2072,Z6250,Z2072,Z2072⟩,⟨Z3327,Z6925,Z3327,Z3327⟩⟩,⟨⟨Z758,Z4662,Z758,Z758⟩,⟨(R Z1602 u127 127),(R (R (R Z5571 u29 29) u63 63) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2347 u125 125),(R u61 Z6491 61),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3546,(R Z7102 u74 74),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R Z7147 u74 74),(R u1 Z12 1)⟩,⟨Z798,(R Z4716 u53 53),Z798,Z798⟩,⟨(R Z1654 u94 94),(R (R Z5637 u63 63) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u108 Z2485 108),(R u61 (R Z6547 u28 28) 61),(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3935,(R Z7361 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1002 84),Z4883,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z5842 u63 63) u127 127),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2749,Z6749,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z365 71),(R Z4239 u53 53),(R Z7647 u28 28),(R u71 Z365 71)⟩,⟨(R u71 Z1169 71),Z5198,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1992 7),Z6090,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),(R Z6840 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z637,(R Z4498 u53 53),Z637,Z637⟩,⟨Z1389,(R (R Z5381 u63 63) u127 127),Z1389,Z1389⟩,⟨(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),Z6330,(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58)⟩,⟨Z3388,Z6975,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3679,Z7195,(R u65 Z28 65)⟩,⟨(R u65 Z843 65),Z4768,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),(R Z5689 u53 53),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2550 121),Z6606,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z289,Z4010,Z7416,Z289⟩,⟨(R (R Z1049 u29 29) u53 53),Z4935,(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1871,(R u61 Z5903 61),Z1871,Z1871⟩,⟨(R u126 Z2809 126),Z6772,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z446,(R Z4283 u45 45),(R Z7734 u28 28),Z446⟩,⟨Z1212,(R (R Z5267 u63 63) u127 127),Z1212,Z1212⟩,⟨Z2030,(R Z6150 u74 74),Z2030,Z2030⟩,⟨(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64),Z6864,(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4542,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u84 Z1437 84),Z5440,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u107 Z2241 107),(R u61 Z6383 61),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3446,(R Z7039 u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R Z7249 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z894 84),(R Z4813 u29 29),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1749,(R (R (R Z5731 u45 45) u63 63) u127 127),Z1749,Z1749⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),(R u61 Z6687 61),(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u7 Z316 7),Z4060,Z7468,(R u7 Z316 7)⟩,⟨Z1079,(R Z4966 u29 29),Z1079,Z1079⟩,⟨Z1922,Z5978,Z1922,Z1922⟩,⟨(R Z2873 u127 127),Z6793,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z522,(R (R Z4365 u63 63) u127 127),Z7776,Z522⟩,⟨(R u121 Z1268 121),(R (R Z5311 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2053,(R u61 Z6207 61),Z2053,Z2053⟩,⟨(R u126 Z3304 126),(R Z6896 u74 74),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4623 u45 45),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1574 u29 29),(R (R (R Z5541 u29 29) u63 63) u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u108 Z2285 108),(R u61 Z6447 61),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3503,(R (R Z7072 u28 28) u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3858,Z7293,(R u71 (R u65 Z127 65) 71)⟩,⟨Z932,(R (R Z4848 u63 63) u127 127),Z932,Z932⟩,⟨Z1771,(R Z5775 u53 53),Z1771,Z1771⟩,⟨(R u116 Z2700 116),Z6728,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4120 u63 63) u127 127),(R Z7589 u28 28),(R u71 Z333 71)⟩,⟨(R Z1127 u94 94),Z5015,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1960,Z6038,Z1960,Z1960⟩,⟨Z2913,Z6817,Z2913,Z2913⟩⟩,⟨⟨(R u108 Z579 108),Z4426,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R (R Z1339 u74 74) u94 94),Z5349,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2077,Z6266,Z2077,Z2077⟩,⟨Z3337,Z6933,Z3337,Z3337⟩⟩,⟨⟨Z774,(R (R Z4672 u63 63) u127 127),Z774,Z774⟩,⟨Z1606,(R (R (R (R Z5583 u29 29) u53 53) u63 63) u127 127),Z1606,Z1606⟩,⟨(R (R (R Z2427 u43 43) u45 45) u63 63),(R u61 Z6499 61),(R (R (R Z2427 u43 43) u45 45) u63 63),(R (R (R Z2427 u43 43) u45 45) u63 63)⟩,⟨Z3564,(R Z7113 u74 74),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R Z7155 u74 74),(R u1 Z16 1)⟩,⟨Z803,(R (R Z4727 u63 63) u127 127),Z803,Z803⟩,⟨Z1659,(R (R (R Z5649 u53 53) u63 63) u127 127),Z1659,Z1659⟩,⟨Z2489,(R u61 (R Z6559 u28 28) 61),Z2489,Z2489⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3959 u53 53),Z7378,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1007 84),(R (R Z4888 u63 63) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u116 Z1847 116),(R (R Z5852 u63 63) u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2758,(R Z6754 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z369 71),Z4248,Z7673,(R u71 Z369 71)⟩,⟨(R u71 Z1175 71),(R (R Z5221 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1997 7),(R (R u61 Z6111 61) u74 74),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6845 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z646,Z4506,Z646,Z646⟩,⟨Z1393,(R (R Z5402 u63 63) u127 127),Z1393,Z1393⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6350,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3415,Z6984,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3696,Z7210,(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R Z4780 u53 53),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1720,(R (R Z5697 u63 63) u127 127),Z1720,Z1720⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),Z6626,(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z293,Z4022,Z7436,Z293⟩,⟨Z1056,Z4942,Z1056,Z1056⟩,⟨Z1898,(R u61 Z5919 61),Z1898,Z1898⟩,⟨(R u126 Z2816 126),Z6778,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z456,Z4303,(R Z7742 u28 28),Z456⟩,⟨(R u84 Z1219 84),Z5275,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2036,(R Z6166 u74 74),Z2036,Z2036⟩,⟨(R u116 Z3102 116),Z6873,(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z4563,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨Z1484,(R (R Z5498 u63 63) u127 127),Z1484,Z1484⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6402,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3455,(R Z7045 u74 74),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3778,(R Z7256 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z901 84),(R (R (R Z4825 u29 29) u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1755,Z5741,Z1755,Z1755⟩,⟨(R u116 Z2643 116),Z6715,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4079,(R Z7491 u28 28),(R u71 Z320 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z4978 u29 29) u63 63) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1928,(R u61 (R Z5991 u28 28) 61),Z1928,Z1928⟩,⟨(R Z2877 u127 127),Z6798,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4382 u29 29),Z7820,(R u107 Z535 107)⟩,⟨(R u121 Z1276 121),Z5321,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2058,Z6222,Z2058,Z2058⟩,⟨Z3317,Z6910,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z736 71),(R Z4639 u45 45),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1581,(R (R (R Z5550 u29 29) u63 63) u127 127),Z1581,Z1581⟩,⟨Z2332,(R u61 (R Z6455 u28 28) 61),Z2332,Z2332⟩,⟨Z3519,(R Z7082 u74 74),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z163,Z3862,Z7300,Z163⟩,⟨(R Z942 u20 20),Z4853,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u107 Z1793 107),Z5786,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u116 Z2704 116),(R Z6733 u74 74),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4210,Z7598,(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),Z5019,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1969,Z6050,Z1969,Z1969⟩,⟨Z2920,Z6822,Z2920,Z2920⟩⟩,⟨⟨(R u108 Z591 108),(R Z4455 u53 53),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R (R Z1362 u25 25) u28 28),Z5363,(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨Z2081,Z6282,Z2081,Z2081⟩,⟨Z3353,Z6938,Z3353,Z3353⟩⟩,⟨⟨Z780,Z4683,Z780,Z780⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5597 u63 63) u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u107 Z2432 107),Z6510,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3570,(R Z7122 u74 74),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,Z7175,(R u65 Z20 65)⟩,⟨Z807,Z4735,Z807,Z807⟩,⟨(R u65 Z1689 65),Z5661,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2500,Z6574,Z2500,Z2500⟩⟩,⟨⟨Z267,Z3982,(R Z7401 u28 28),Z267⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z4902 u63 63) u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z5861 u63 63) u127 127),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R Z2767 u125 125),Z6759,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4266,(R Z7692 u28 28),(R u1 Z392 1)⟩,⟨Z1191,Z5237,Z1191,Z1191⟩,⟨(R u71 Z2013 71),(R Z6126 u74 74),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6850,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z651,Z4515,Z651,Z651⟩,⟨Z1426,(R (R (R Z5414 u53 53) u63 63) u127 127),Z1426,Z1426⟩,⟨(R u108 (R u107 Z2217 107) 108),(R u61 (R Z6363 u28 28) 61),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3425,(R Z6994 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3713,Z7222,(R u1 Z36 1)⟩,⟨Z873,Z4792,Z873,Z873⟩,⟨Z1729,(R (R Z5707 u63 63) u127 127),Z1729,Z1729⟩,⟨(R u116 Z2589 116),Z6642,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z297,(R Z4035 u53 53),(R Z7446 u28 28),Z297⟩,⟨Z1067,(R Z4948 u53 53),Z1067,Z1067⟩,⟨Z1903,Z5954,Z1903,Z1903⟩,⟨(R Z2848 u53 53),(R Z6783 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z493,(R (R Z4311 u63 63) u127 127),(R Z7748 u28 28),Z493⟩,⟨Z1223,(R (R (R Z5291 u45 45) u63 63) u127 127),Z1223,Z1223⟩,⟨Z2044,Z6182,Z2044,Z2044⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z6884 u74 74),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z705,(R Z4575 u53 53),Z705,Z705⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5514 u29 29),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6414,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3471,(R Z7055 u74 74),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z88,Z3784,Z7266,Z88⟩,⟨(R u84 Z905 84),Z4836,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1759,(R (R Z5751 u63 63) u127 127),Z1759,Z1759⟩,⟨(R u116 Z2649 116),Z6719,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4091 u45 45),(R Z7522 u28 28),(R u71 Z325 71)⟩,⟨Z1108,(R (R Z4990 u63 63) u127 127),Z1108,Z1108⟩,⟨(R (R Z1948 u46 46) u54 54),Z6002,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6807,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z547,(R Z4399 u29 29),Z547,Z547⟩,⟨Z1282,(R Z5329 u29 29),Z1282,Z1282⟩,⟨Z2068,(R u61 Z6239 61),Z2068,Z2068⟩,⟨Z3322,Z6919,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z745 71),Z4650,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1590,(R (R Z5564 u29 29) u45 45),Z1590,Z1590⟩,⟨(R (R Z2342 u110 110) u125 125),(R u61 Z6471 61),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3530,(R Z7096 u74 74),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3868,(R Z7333 u28 28),(R u84 Z181 84)⟩,⟨(R u84 Z947 84),Z4861,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u107 Z1808 107),(R (R Z5824 u45 45) u53 53),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R (R Z6738 u28 28) u74 74),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4222 u45 45),Z7612,(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),(R Z5038 u53 53),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1975 u110 110),(R Z6062 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2924,(R Z6829 u28 28),Z2924,Z2924⟩⟩,⟨⟨(R Z621 u45 45),Z4474,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1368,(R (R Z5372 u63 63) u127 127),Z1368,Z1368⟩,⟨(R u121 Z2117 121),Z6306,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3372,Z6943,Z3372,Z3372⟩⟩,⟨⟨Z785,(R (R Z4689 u63 63) u127 127),Z785,Z785⟩,⟨Z1640,(R Z5613 u53 53),Z1640,Z1640⟩,⟨(R Z2451 u127 127),Z6530,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3606,(R (R Z7130 u28 28) u74 74),Z3606,Z3606⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R Z7138 u74 74),(R u1 Z5 1)⟩,⟨Z795,Z4702,Z795,Z795⟩,⟨Z1651,Z5632,Z1651,Z1651⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6542 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z194,Z3923,(R Z7355 u28 28),Z194⟩,⟨(R u84 Z999 84),(R (R Z4867 u63 63) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1825,(R (R (R Z5836 u45 45) u63 63) u127 127),Z1825,Z1825⟩,⟨(R u116 Z2713 116),(R Z6745 u74 74),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4232,Z7636,(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5053 u53 53) u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1986 7),Z6078,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2953 121),Z6834,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z631,Z4491,Z631,Z631⟩,⟨Z1377,(R Z5378 u53 53),Z1377,Z1377⟩,⟨(R u121 Z2126 121),Z6322,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3384,Z6971,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3674,Z7189,(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R Z4747 u53 53),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R (R Z5683 u45 45) u53 53),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2544 121),Z6598,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z286,Z3998,Z7412,Z286⟩,⟨(R u84 Z1017 84),(R Z4929 u45 45),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R u61 Z5875 61),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u126 Z2803 126),Z6768,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4275,Z7712,(R u65 Z430 65)⟩,⟨(R Z1207 u20 20),(R (R Z5246 u63 63) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2022 71),(R Z6142 u74 74),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3059 121),Z6858,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z663,(R Z4538 u53 53),Z663,Z663⟩,⟨Z1433,Z5432,Z1433,Z1433⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6378,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3441,Z7016,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,Z7241,(R u1 Z41 1)⟩,⟨(R Z888 u20 20),(R (R Z4798 u63 63) u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1743,Z5715,Z1743,Z1743⟩,⟨Z2611,Z6670,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z309 7),Z4054,Z7461,(R u7 Z309 7)⟩,⟨Z1075,(R Z4958 u45 45),Z1075,Z1075⟩,⟨Z1919,Z5970,Z1919,Z1919⟩,⟨Z2863,Z6788,Z2863,Z2863⟩⟩,⟨⟨(R Z517 u43 43),Z4350,(R Z7758 u28 28),(R Z517 u43 43)⟩,⟨Z1228,(R (R Z5302 u63 63) u127 127),Z1228,Z1228⟩,⟨Z2049,(R Z6194 u28 28),Z2049,Z2049⟩,⟨(R u126 Z3301 126),(R Z6893 u74 74),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4583,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,(R Z5532 u29 29),Z1553,Z1553⟩,⟨(R u108 Z2281 108),(R u61 Z6431 61),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3498,(R Z7068 u74 74),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3829,Z7275,(R u71 (R u65 Z115 65) 71)⟩,⟨Z910,Z4843,Z910,Z910⟩,⟨Z1764,(R Z5770 u53 53),Z1764,Z1764⟩,⟨(R u116 Z2695 116),Z6724,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4111,Z7546,(R u71 Z330 71)⟩,⟨(R Z1123 u94 94),Z5010,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1954,Z6026,Z1954,Z1954⟩,⟨(R u116 Z2910 116),Z6812,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R (R Z4417 u29 29) u63 63) u127 127),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5342,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2073,(R u61 Z6251 61),Z2073,Z2073⟩,⟨Z3328,Z6926,Z3328,Z3328⟩⟩,⟨⟨Z761,Z4666,Z761,Z761⟩,⟨(R Z1603 u127 127),(R (R Z5573 u29 29) u53 53),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2401,(R Z6494 u28 28),Z2401,Z2401⟩,⟨Z3547,(R Z7106 u74 74),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3645,(R Z7149 u74 74),(R u1 Z13 1)⟩,⟨Z799,(R (R (R Z4718 u53 53) u63 63) u127 127),Z799,Z799⟩,⟨(R Z1655 u94 94),(R Z5639 u53 53),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u108 Z2486 108),(R Z6550 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3947,Z7367,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4885 u53 53),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R (R Z5849 u53 53) u63 63) u127 127),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2751,Z6750,Z2751,Z2751⟩⟩,⟨⟨(R u71 Z366 71),Z4242,(R Z7651 u28 28),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),Z5206,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1993 7),Z6098,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),(R Z6841 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z638,(R Z4499 u53 53),Z638,Z638⟩,⟨Z1390,(R Z5394 u45 45),Z1390,Z1390⟩,⟨(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),(R u61 Z6331 61),(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58)⟩,⟨Z3390,Z6976,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3689,Z7197,(R u65 Z29 65)⟩,⟨(R u65 Z845 65),Z4771,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,Z5691,Z1706,Z1706⟩,⟨(R u121 Z2551 121),Z6610,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z290,Z4011,Z7418,Z290⟩,⟨Z1051,(R (R Z4936 u63 63) u127 127),Z1051,Z1051⟩,⟨(R Z1893 u45 45),(R u61 Z5907 61),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u126 Z2812 126),Z6773,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z450,Z4290,(R Z7735 u28 28),Z450⟩,⟨(R u84 Z1213 84),(R Z5269 u45 45),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2031,(R (R u61 Z6151 61) u74 74),Z2031,Z2031⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),Z6866,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4551 u63 63) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 Z1438 84),Z5466,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6390,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3447,(R Z7040 u74 74),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R Z7250 u28 28),(R u1 Z45 1)⟩,⟨Z895,(R Z4816 u29 29),Z895,Z895⟩,⟨Z1750,Z5732,Z1750,Z1750⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),Z6706,(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4066 u29 29),Z7469,(R u7 Z317 7)⟩,⟨Z1082,(R Z4969 u29 29),Z1082,Z1082⟩,⟨Z1923,Z5982,Z1923,Z1923⟩,⟨Z2874,Z6795,Z2874,Z2874⟩⟩,⟨⟨(R u107 Z523 107),(R Z4374 u29 29),Z7777,(R u107 Z523 107)⟩,⟨(R u121 Z1270 121),(R (R Z5312 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2054,Z6210,Z2054,Z2054⟩,⟨(R u126 Z3305 126),Z6905,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4627 u45 45),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1577 u29 29) u63 63),(R Z5544 u29 29),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨(R u108 Z2286 108),Z6450,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3505,(R Z7074 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3859,Z7294,Z141⟩,⟨Z935,Z4849,Z935,Z935⟩,⟨(R Z1787 u43 43),Z5777,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6730,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z334,Z4191,(R Z7590 u28 28),Z334⟩,⟨(R Z1128 u94 94),Z5016,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1962,(R u61 Z6039 61),Z1962,Z1962⟩,⟨Z2914,Z6818,Z2914,Z2914⟩⟩,⟨⟨(R u108 Z581 108),Z4442,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R (R Z1340 u74 74) u94 94),Z5350,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2078,Z6270,Z2078,Z2078⟩,⟨Z3339,Z6934,Z3339,Z3339⟩⟩,⟨⟨Z776,(R Z4679 u53 53),Z776,Z776⟩,⟨Z1614,(R (R (R Z5585 u29 29) u63 63) u127 127),Z1614,Z1614⟩,⟨(R u107 Z2428 107),Z6502,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3566,(R (R Z7118 u28 28) u74 74),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3656,(R Z7157 u74 74),(R u1 Z17 1)⟩,⟨Z804,(R (R Z4730 u63 63) u127 127),Z804,Z804⟩,⟨(R u1 Z1663 1),(R (R Z5652 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 Z2497 108),(R Z6566 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z3971 u63 63) u127 127),Z7398,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1008 84),(R Z4890 u53 53),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u108 Z1849 108),(R Z5857 u53 53),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2761,Z6756,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4249 u63 63) u127 127),(R Z7689 u28 28),(R u71 Z370 71)⟩,⟨Z1177,(R (R Z5227 u29 29) u45 45),Z1177,Z1177⟩,⟨(R u71 Z2007 71),(R Z6114 u74 74),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6847 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z647,(R (R Z4510 u63 63) u127 127),Z647,Z647⟩,⟨Z1421,(R Z5404 u53 53),Z1421,Z1421⟩,⟨(R u108 Z2164 108),Z6354,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3418,Z6985,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3708,(R Z7217 u28 28),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),Z4782,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1723,(R (R (R Z5704 u53 53) u63 63) u127 127),Z1723,Z1723⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),Z6630,(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z294,Z4026,Z7437,Z294⟩,⟨Z1058,Z4945,Z1058,Z1058⟩,⟨Z1899,(R u61 Z5935 61),Z1899,Z1899⟩,⟨(R u126 Z2818 126),Z6779,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z459,Z4306,(R Z7743 u28 28),Z459⟩,⟨(R u84 Z1220 84),(R (R Z5276 u63 63) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2038,Z6174,Z2038,Z2038⟩,⟨(R u116 (R u108 Z3114 108) 116),Z6875,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4566,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1485,(R Z5509 u29 29),Z1485,Z1485⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6406,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3456,(R Z7046 u74 74),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3780,Z7258,(R u65 Z67 65)⟩,⟨(R u84 Z902 84),Z4828,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1756,(R (R Z5742 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u116 Z2644 116),Z6716,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4082,Z7494,(R u71 Z321 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4985,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1931,Z5994,Z1931,Z1931⟩,⟨Z2878,Z6800,Z2878,Z2878⟩⟩,⟨⟨(R u107 Z538 107),(R Z4383 u29 29),Z7822,(R u107 Z538 107)⟩,⟨(R u121 Z1277 121),Z5324,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2059,Z6230,Z2059,Z2059⟩,⟨Z3318,Z6911,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4645 u45 45) u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1582,(R (R Z5559 u29 29) u45 45),Z1582,Z1582⟩,⟨Z2334,Z6458,Z2334,Z2334⟩,⟨Z3521,(R Z7084 u74 74),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3863,Z7308,(R Z164 u20 20)⟩,⟨Z943,(R Z4855 u53 53),Z943,Z943⟩,⟨(R u107 Z1796 107),(R (R Z5787 u63 63) u127 127),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6734 u74 74),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4211,Z7605,(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),(R (R Z5020 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1971 u110 110),Z6054,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u116 Z2921 116),Z6823,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R Z593 u74 74),(R (R Z4466 u63 63) u127 127),(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z5365 u45 45),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2082,(R u61 Z6291 61),Z2082,Z2082⟩,⟨Z3355,Z6939,Z3355,Z3355⟩⟩,⟨⟨Z782,Z4684,Z782,Z782⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5604 u53 53),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2434 107),(R u61 Z6511 61),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3572,(R Z7123 u74 74),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,Z7179,(R u65 Z21 65)⟩,⟨Z808,(R Z4737 u29 29),Z808,Z808⟩,⟨(R u65 Z1692 65),(R (R Z5662 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2504 u110 110),Z6578,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨Z268,Z3986,Z7402,Z268⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z4903 u63 63) u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u108 Z1855 108),(R (R Z5862 u63 63) u127 127),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2769 u125 125),Z6761,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4267,Z7698,(R u1 Z398 1)⟩,⟨Z1196,(R Z5239 u45 45),Z1196,Z1196⟩,⟨(R u71 Z2016 71),(R (R Z6130 u28 28) u74 74),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3046 121),Z6851,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z652,(R Z4523 u45 45),Z652,Z652⟩,⟨Z1427,Z5415,Z1427,Z1427⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6366,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3427,(R Z6995 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3715,(R Z7228 u28 28),(R u1 Z37 1)⟩,⟨Z882,Z4793,Z882,Z882⟩,⟨Z1731,Z5710,Z1731,Z1731⟩,⟨(R u116 Z2590 116),Z6650,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z298,Z4038,(R Z7447 u28 28),Z298⟩,⟨Z1070,Z4950,Z1070,Z1070⟩,⟨Z1905,(R Z5958 u74 74),Z1905,Z1905⟩,⟨(R Z2850 u63 63),Z6784,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z496,(R (R Z4312 u63 63) u127 127),(R Z7749 u28 28),Z496⟩,⟨Z1224,(R Z5294 u53 53),Z1224,Z1224⟩,⟨Z2045,Z6186,Z2045,Z2045⟩,⟨(R u126 Z3200 126),(R Z6886 u74 74),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4576 u53 53),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5517 u29 29) u53 53),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6418,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3472,(R (R Z7058 u28 28) u74 74),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3789,Z7267,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z906 84),(R (R Z4837 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1760,(R (R Z5752 u63 63) u127 127),Z1760,Z1760⟩,⟨Z2656,Z6720,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z326 71),Z4098,(R Z7523 u28 28),(R u71 Z326 71)⟩,⟨Z1112,(R Z4998 u53 53),Z1112,Z1112⟩,⟨(R (R Z1949 u46 46) u54 54),(R u61 Z6003 61),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6808 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z548,(R Z4402 u29 29),Z548,Z548⟩,⟨Z1288,(R Z5330 u29 29),Z1288,Z1288⟩,⟨Z2069,Z6242,Z2069,Z2069⟩,⟨Z3323,Z6920,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z746 71),Z4651,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1591,(R (R (R (R Z5565 u29 29) u45 45) u63 63) u127 127),Z1591,Z1591⟩,⟨(R (R Z2344 u110 110) u125 125),(R u61 Z6475 61),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3533,(R (R Z7097 u28 28) u74 74),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3875,Z7337,(R u84 Z184 84)⟩,⟨(R u84 Z948 84),Z4862,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1814,(R (R (R Z5827 u45 45) u63 63) u127 127),Z1814,Z1814⟩,⟨(R u116 Z2709 116),(R Z6740 u74 74),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4223 u45 45),Z7613,(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),Z5040,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1976 u110 110),(R u61 (R Z6063 u28 28) 61),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2928,Z6830,Z2928,Z2928⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z4475,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1370,(R Z5374 u45 45),Z1370,Z1370⟩,⟨(R u121 Z2119 121),(R u61 Z6307 61),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3373,Z6952,Z3373,Z3373⟩⟩,⟨⟨Z787,(R (R Z4691 u63 63) u127 127),Z787,Z787⟩,⟨Z1641,Z5614,Z1641,Z1641⟩,⟨Z2454,(R u61 Z6531 61),Z2454,Z2454⟩,⟨Z3611,(R (R Z7131 u28 28) u74 74),Z3611,Z3611⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,(R Z7140 u74 74),(R u1 Z6 1)⟩,⟨Z796,(R Z4710 u53 53),Z796,Z796⟩,⟨Z1652,(R Z5634 u53 53),Z1652,Z1652⟩,⟨(R (R Z2479 u44 44) u64 64),(R u61 (R Z6543 u28 28) 61),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3927,(R Z7356 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z4879 u45 45) u53 53),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1831,(R (R (R Z5837 u45 45) u63 63) u127 127),Z1831,Z1831⟩,⟨Z2746,(R Z6747 u74 74),Z2746,Z2746⟩⟩,⟨⟨(R u71 Z363 71),(R Z4237 u53 53),(R Z7645 u28 28),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),(R (R Z5056 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1987 7),(R u61 Z6079 61),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),Z6838,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z632,Z4494,Z632,Z632⟩,⟨Z1381,Z5379,Z1381,Z1381⟩,⟨(R u121 Z2128 121),(R u61 Z6323 61),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3385,(R Z6972 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3675,(R Z7192 u28 28),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),Z4749,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1701 65),(R Z5685 u45 45),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),(R u61 Z6599 61),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z287,Z4002,(R Z7413 u28 28),Z287⟩,⟨Z1023,Z4930,Z1023,Z1023⟩,⟨(R u116 Z1863 116),(R (R u61 Z5883 61) u74 74),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u126 Z2806 126),(R Z6769 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4276,Z7713,(R u65 Z431 65)⟩,⟨(R u84 Z1209 84),(R (R Z5257 u63 63) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2023 71),(R (R u61 Z6143 61) u74 74),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6860,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4539 u53 53),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u84 Z1434 84),Z5433,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R u61 Z6379 61),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3443,Z7017,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3757,Z7243,(R u1 Z42 1)⟩,⟨(R u84 Z891 84),Z4800,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1744,(R (R Z5716 u63 63) u127 127),Z1744,Z1744⟩,⟨Z2613,Z6678,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z314 7),Z4055,Z7463,(R u7 Z314 7)⟩,⟨Z1076,Z4960,Z1076,Z1076⟩,⟨Z1920,(R u61 Z5971 61),Z1920,Z1920⟩,⟨Z2864,Z6790,Z2864,Z2864⟩⟩,⟨⟨(R Z518 u43 43),Z4358,(R Z7760 u28 28),(R Z518 u43 43)⟩,⟨Z1232,(R (R (R Z5309 u53 53) u63 63) u127 127),Z1232,Z1232⟩,⟨Z2050,Z6202,Z2050,Z2050⟩,⟨(R u126 Z3302 126),(R Z6894 u74 74),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4585 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1558,(R (R Z5534 u29 29) u45 45),Z1558,Z1558⟩,⟨(R u108 Z2283 108),Z6438,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3500,(R Z7069 u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,Z7278,(R u71 (R u65 Z125 65) 71)⟩,⟨Z915,(R Z4845 u53 53),Z915,Z915⟩,⟨Z1765,Z5771,Z1765,Z1765⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6725,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4114,Z7547,(R u71 Z331 71)⟩,⟨(R Z1124 u94 94),(R (R Z5011 u63 63) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1956,(R (R u61 Z6031 61) u74 74),Z1956,Z1956⟩,⟨(R u116 Z2911 116),Z6813,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R (R Z4419 u29 29) u63 63) u127 127),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1336 u94 94),Z5345,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2074,(R Z6254 u28 28),Z2074,Z2074⟩,⟨Z3333,Z6927,Z3333,Z3333⟩⟩,⟨⟨Z770,(R (R Z4670 u63 63) u127 127),Z770,Z770⟩,⟨(R Z1604 u127 127),(R (R (R Z5576 u29 29) u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2423 u43 43) u45 45),(R u61 (R Z6495 u28 28) 61),(R (R Z2423 u43 43) u45 45),(R (R Z2423 u43 43) u45 45)⟩,⟨Z3548,(R (R Z7108 u28 28) u74 74),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3647,(R Z7152 u74 74),(R u1 Z14 1)⟩,⟨Z800,(R (R (R Z4719 u53 53) u63 63) u127 127),Z800,Z800⟩,⟨(R Z1656 u94 94),Z5641,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u108 Z2487 108),(R u61 (R Z6551 u28 28) 61),(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3951,Z7370,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4886,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1845,Z5850,Z1845,Z1845⟩,⟨Z2755,Z6751,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z367 71),Z4243,Z7667,(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),(R (R Z5207 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1995 7),(R Z6102 u74 74),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),(R Z6842 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z641,Z4502,Z641,Z641⟩,⟨Z1391,(R (R (R Z5396 u45 45) u63 63) u127 127),Z1391,Z1391⟩,⟨(R (R (R Z2160 u41 41) u44 44) u58 58),Z6338,(R (R (R Z2160 u41 41) u44 44) u58 58),(R (R (R Z2160 u41 41) u44 44) u58 58)⟩,⟨Z3412,Z6977,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3690,(R Z7205 u28 28),(R u65 Z30 65)⟩,⟨(R u65 Z847 65),Z4774,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,(R (R Z5692 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2556,(R u61 Z6611 61),Z2556,Z2556⟩⟩,⟨⟨Z291,Z4012,Z7428,Z291⟩,⟨Z1053,Z4937,Z1053,Z1053⟩,⟨(R (R Z1896 u45 45) u53 53),(R u61 Z5911 61),(R (R Z1896 u45 45) u53 53),(R (R Z1896 u45 45) u53 53)⟩,⟨(R u126 Z2813 126),Z6774,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z452,Z4291,(R Z7736 u28 28),Z452⟩,⟨(R u84 Z1215 84),Z5270,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2032,(R Z6158 u74 74),Z2032,Z2032⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),Z6869,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z680,(R Z4559 u45 45),Z680,Z680⟩,⟨(R u84 Z1440 84),Z5467,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6398,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3452,(R Z7042 u74 74),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R Z7251 u28 28),(R u65 Z62 65)⟩,⟨Z897,(R (R Z4818 u29 29) u45 45),Z897,Z897⟩,⟨Z1751,(R Z5734 u53 53),Z1751,Z1751⟩,⟨(R (R (R Z2637 u49 49) u52 52) u59 59),(R Z6713 u74 74),(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R (R Z2637 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4067 u29 29),Z7471,(R u71 Z318 71)⟩,⟨Z1088,(R (R Z4971 u29 29) u45 45),Z1088,Z1088⟩,⟨Z1924,Z5986,Z1924,Z1924⟩,⟨(R Z2875 u127 127),(R Z6796 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4378 u29 29),Z7800,(R u107 Z526 107)⟩,⟨(R u121 Z1271 121),Z5314,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2055,Z6214,Z2055,Z2055⟩,⟨(R u126 Z3306 126),(R Z6907 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4630 u45 45),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R Z5547 u29 29) u53 53),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R u108 Z2287 108),(R u61 Z6451 61),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3506,(R Z7075 u74 74),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z159,Z3860,(R Z7297 u28 28),Z159⟩,⟨(R Z938 u20 20),(R Z4851 u45 45),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1788,(R (R Z5778 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6731 u74 74),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4199 u29 29),(R Z7591 u28 28),(R u7 Z335 7)⟩,⟨Z1129,(R Z5017 u53 53),Z1129,Z1129⟩,⟨Z1963,Z6042,Z1963,Z1963⟩,⟨(R u116 Z2916 116),(R Z6819 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u108 Z582 108),Z4448,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1341,(R (R Z5351 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2079,(R u61 Z6271 61),Z2079,Z2079⟩,⟨Z3351,Z6935,Z3351,Z3351⟩⟩,⟨⟨Z777,(R Z4680 u53 53),Z777,Z777⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5586 u29 29) u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2429,Z6506,Z2429,Z2429⟩,⟨Z3568,(R Z7120 u74 74),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3658,(R Z7164 u74 74),(R u1 Z18 1)⟩,⟨Z805,(R (R Z4731 u63 63) u127 127),Z805,Z805⟩,⟨(R u1 Z1666 1),Z5653,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 Z2498 108),(R u61 (R Z6567 u28 28) 61),(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨Z247,Z3974,Z7399,Z247⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z4893 u63 63) u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u116 Z1850 116),(R (R (R Z5859 u53 53) u63 63) u127 127),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2764,Z6757,Z2764,Z2764⟩⟩,⟨⟨Z386,(R (R Z4251 u63 63) u127 127),(R Z7690 u28 28),Z386⟩,⟨Z1182,(R (R Z5231 u29 29) u53 53),Z1182,Z1182⟩,⟨(R u71 Z2010 71),(R Z6118 u74 74),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6848,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z649,(R (R Z4512 u63 63) u127 127),Z649,Z649⟩,⟨(R u84 Z1422 84),(R (R Z5407 u63 63) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2187 u74 74) u110 110),Z6358,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3422,Z6987,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,Z7219,(R u65 Z34 65)⟩,⟨Z859,(R (R Z4783 u63 63) u127 127),Z859,Z859⟩,⟨Z1724,Z5705,Z1724,Z1724⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z6634,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩⟩,⟨⟨Z295,Z4027,Z7439,Z295⟩,⟨Z1060,Z4946,Z1060,Z1060⟩,⟨Z1900,(R u61 Z5943 61),Z1900,Z1900⟩,⟨Z2825,Z6780,Z2825,Z2825⟩⟩,⟨⟨Z462,Z4308,(R Z7745 u28 28),Z462⟩,⟨(R u84 Z1221 84),(R Z5285 u45 45),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2041,Z6178,Z2041,Z2041⟩,⟨(R u116 Z3115 116),Z6877,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z4567,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1487,(R Z5511 u29 29),Z1487,Z1487⟩,⟨(R u108 (R u107 Z2274 107) 108),(R u61 Z6407 61),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3469,(R Z7048 u74 74),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3782,Z7262,(R u65 Z68 65)⟩,⟨(R u84 Z903 84),Z4832,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1757,(R (R (R Z5749 u53 53) u63 63) u127 127),Z1757,Z1757⟩,⟨(R u116 Z2645 116),Z6717,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4083,Z7506,(R u71 Z322 71)⟩,⟨Z1103,(R Z4987 u53 53),Z1103,Z1103⟩,⟨Z1937,Z5998,Z1937,Z1937⟩,⟨Z2888,Z6801,Z2888,Z2888⟩⟩,⟨⟨Z540,(R (R Z4389 u29 29) u45 45),Z7836,Z540⟩,⟨(R u121 Z1279 121),(R (R Z5326 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2061,(R u61 Z6231 61),Z2061,Z2061⟩,⟨Z3319,Z6912,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4647 u45 45) u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1584,(R (R (R Z5562 u29 29) u45 45) u53 53),Z1584,Z1584⟩,⟨Z2336,(R u61 Z6459 61),Z2336,Z2336⟩,⟨Z3524,(R Z7088 u74 74),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3864,(R Z7322 u28 28),(R Z165 u20 20)⟩,⟨(R u84 Z944 84),Z4856,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u107 Z1802 107),(R (R Z5788 u63 63) u127 127),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u116 Z2706 116),(R Z6735 u74 74),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4214,Z7607,(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5035 u45 45) u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1972 u110 110),(R u61 Z6055 61),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u116 Z2922 116),Z6824,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z599,(R (R Z4467 u63 63) u127 127),Z599,Z599⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z5370,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6294,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3357,Z6940,Z3357,Z3357⟩⟩,⟨⟨Z783,Z4686,Z783,Z783⟩,⟨Z1638,(R (R Z5607 u63 63) u127 127),Z1638,Z1638⟩,⟨(R u107 Z2438 107),Z6514,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3575,(R (R Z7128 u28 28) u74 74),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,Z7181,(R u65 Z22 65)⟩,⟨Z809,Z4741,Z809,Z809⟩,⟨(R u65 Z1694 65),(R Z5668 u53 53),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2538 121),(R u61 Z6579 61),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z269,Z3988,Z7403,Z269⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4921,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R (R Z5870 u53 53) u63 63) u127 127),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R Z2770 u125 125),Z6763,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4270,Z7705,(R u65 Z424 65)⟩,⟨Z1197,Z5240,Z1197,Z1197⟩,⟨(R u71 Z2018 71),(R (R u61 (R Z6131 u28 28) 61) u74 74),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6853,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z653,Z4526,Z653,Z653⟩,⟨(R u84 Z1428 84),(R (R Z5416 u63 63) u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R u61 Z6367 61),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3428,(R Z6996 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3750,Z7232,(R u1 Z38 1)⟩,⟨Z884,Z4794,Z884,Z884⟩,⟨Z1732,Z5712,Z1732,Z1732⟩,⟨Z2596,Z6654,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z302 7),Z4042,(R Z7448 u28 28),(R u7 Z302 7)⟩,⟨Z1072,(R (R Z4951 u63 63) u127 127),Z1072,Z1072⟩,⟨Z1908,(R (R u61 Z5959 61) u74 74),Z1908,Z1908⟩,⟨Z2852,Z6785,Z2852,Z2852⟩⟩,⟨⟨Z499,Z4322,(R Z7751 u28 28),Z499⟩,⟨(R u84 Z1225 84),Z5296,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2046,(R u61 Z6187 61),Z2046,Z2046⟩,⟨(R u126 Z3201 126),(R Z6888 u74 74),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4578,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5520 u29 29) u63 63) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6422,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3489,(R Z7060 u74 74),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3818,Z7269,(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,Z4838,Z907,Z907⟩,⟨Z1761,(R (R Z5764 u45 45) u53 53),Z1761,Z1761⟩,⟨Z2658,(R Z6721 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z327 71),Z4099,(R Z7524 u28 28),(R u71 Z327 71)⟩,⟨Z1114,(R (R Z5001 u63 63) u127 127),Z1114,Z1114⟩,⟨(R (R Z1950 u46 46) u54 54),Z6006,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u116 Z2905 116),Z6809,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z551,(R (R Z4407 u29 29) u53 53),Z551,Z551⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R Z5332 u29 29) u45 45),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2070,Z6246,Z2070,Z2070⟩,⟨Z3325,(R Z6922 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z748 71),(R Z4658 u53 53),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1600,(R (R Z5568 u29 29) u53 53),Z1600,Z1600⟩,⟨(R (R Z2345 u110 110) u125 125),Z6482,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3534,(R Z7099 u74 74),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3881,Z7338,(R u84 Z186 84)⟩,⟨(R u84 Z952 84),Z4863,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1818,(R (R (R Z5831 u45 45) u63 63) u127 127),Z1818,Z1818⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6741 u74 74),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 Z343 7),Z4226,Z7615,(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),(R (R Z5041 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,Z6070,Z1977,Z1977⟩,⟨(R u121 Z2949 121),Z6831,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z626,(R Z4482 u45 45),Z626,Z626⟩,⟨Z1373,Z5375,Z1373,Z1373⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6310 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3375,Z6963,Z3375,Z3375⟩⟩,⟨⟨Z788,(R (R Z4692 u63 63) u127 127),Z788,Z788⟩,⟨Z1642,(R (R Z5616 u63 63) u127 127),Z1642,Z1642⟩,⟨Z2463,(R Z6534 u28 28),Z2463,Z2463⟩,⟨Z3613,(R (R Z7132 u28 28) u74 74),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R Z7145 u74 74),(R u1 Z7 1)⟩,⟨Z797,(R Z4711 u53 53),Z797,Z797⟩,⟨(R Z1653 u94 94),Z5636,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6546 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3931,(R Z7357 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1001 84),(R (R (R Z4882 u45 45) u63 63) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5839 u53 53),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2748,Z6748,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z364 71),(R Z4238 u53 53),(R Z7646 u28 28),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),Z5197,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1990 7),Z6082,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),(R Z6839 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z635,(R Z4497 u53 53),Z635,Z635⟩,⟨Z1388,Z5380,Z1388,Z1388⟩,⟨Z2136,Z6326,Z2136,Z2136⟩,⟨Z3386,Z6973,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3677,Z7194,(R u65 Z27 65)⟩,⟨(R u1 Z823 1),(R (R Z4750 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),(R (R (R Z5686 u45 45) u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),Z6602,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z288,Z4006,Z7415,Z288⟩,⟨(R Z1044 u29 29),(R Z4933 u53 53),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R u61 Z5895 61),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u126 Z2807 126),Z6771,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4282 u45 45),Z7715,(R Z436 u74 74)⟩,⟨Z1210,Z5258,Z1210,Z1210⟩,⟨Z2024,(R Z6146 u74 74),Z2024,Z2024⟩,⟨Z3071,Z6862,Z3071,Z3071⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4540 u53 53),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u84 Z1435 84),Z5436,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6382,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3445,(R Z7038 u74 74),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R Z7248 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z892 84),Z4808,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1746,(R (R Z5728 u45 45) u53 53),Z1746,Z1746⟩,⟨Z2632,(R u61 Z6679 61),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z315 7),Z4058,Z7465,(R u7 Z315 7)⟩,⟨Z1077,Z4961,Z1077,Z1077⟩,⟨Z1921,Z5974,Z1921,Z1921⟩,⟨(R Z2872 u127 127),Z6792,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R Z519 u43 43),Z4362,Z7769,(R Z519 u43 43)⟩,⟨(R u121 Z1265 121),Z5310,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2052,Z6206,Z2052,Z2052⟩,⟨(R u126 Z3303 126),(R Z6895 u74 74),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4587 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1559,(R (R Z5538 u29 29) u53 53),Z1559,Z1559⟩,⟨(R u108 Z2284 108),Z6446,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3501,(R Z7071 u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,Z7284,(R u71 (R u65 Z126 65) 71)⟩,⟨Z928,Z4846,Z928,Z928⟩,⟨Z1768,(R (R Z5773 u63 63) u127 127),Z1768,Z1768⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6726,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4119 u63 63) u127 127),Z7581,(R u71 Z332 71)⟩,⟨(R Z1126 u94 94),Z5014,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1957,Z6034,Z1957,Z1957⟩,⟨Z2912,Z6815,Z2912,Z2912⟩⟩,⟨⟨Z578,(R (R (R Z4420 u29 29) u63 63) u127 127),Z578,Z578⟩,⟨(R (R Z1337 u74 74) u94 94),Z5346,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2076,Z6262,Z2076,Z2076⟩,⟨Z3335,Z6932,Z3335,Z3335⟩⟩,⟨⟨Z771,(R (R Z4671 u63 63) u127 127),Z771,Z771⟩,⟨(R Z1605 u127 127),(R (R Z5581 u29 29) u53 53),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6498,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3550,(R Z7111 u74 74),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3649,(R Z7153 u74 74),(R u1 Z15 1)⟩,⟨Z801,(R (R Z4726 u63 63) u127 127),Z801,Z801⟩,⟨(R Z1658 u94 94),(R (R Z5642 u63 63) u127 127),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2488,(R Z6558 u28 28),Z2488,Z2488⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3955,Z7377,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4887,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u108 Z1846 108),(R (R Z5851 u63 63) u127 127),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2757,Z6753,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z368 71),Z4246,Z7668,(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),Z5215,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1996 7),(R Z6110 u74 74),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),(R Z6843 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z644,Z4503,Z644,Z644⟩,⟨Z1392,(R Z5399 u53 53),Z1392,Z1392⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z6346,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3413,(R Z6982 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,Z7208,(R u65 Z31 65)⟩,⟨(R u65 Z849 65),Z4777,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1718,Z5696,Z1718,Z1718⟩,⟨Z2560,Z6618,Z2560,Z2560⟩⟩,⟨⟨Z292,(R Z4018 u45 45),(R Z7434 u28 28),Z292⟩,⟨Z1054,Z4939,Z1054,Z1054⟩,⟨(R (R Z1897 u45 45) u53 53),(R u61 (R Z5915 u28 28) 61),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨(R u126 Z2815 126),Z6776,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z453,(R Z4298 u53 53),(R Z7741 u28 28),Z453⟩,⟨Z1217,(R Z5273 u53 53),Z1217,Z1217⟩,⟨Z2035,(R (R u61 Z6159 61) u74 74),Z2035,Z2035⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6871,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4562,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1443,Z5468,Z1443,Z1443⟩,⟨(R u108 (R u107 Z2271 107) 108),(R u61 Z6399 61),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3454,(R (R Z7043 u28 28) u74 74),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3776,(R Z7252 u28 28),(R u65 Z64 65)⟩,⟨Z899,(R (R Z4822 u29 29) u53 53),Z899,Z899⟩,⟨Z1754,Z5736,Z1754,Z1754⟩,⟨(R u116 Z2640 116),Z6714,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4074,Z7474,(R u71 Z319 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4975 u29 29) u53 53),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1925,(R Z5990 u28 28),Z1925,Z1925⟩,⟨(R Z2876 u127 127),Z6797,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4379 u29 29),Z7809,(R u107 Z529 107)⟩,⟨(R u121 Z1274 121),Z5320,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2057,(R u61 Z6215 61),Z2057,Z2057⟩,⟨(R Z3315 u127 127),Z6909,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4635 u45 45) u53 53),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1580,(R Z5549 u29 29),Z1580,Z1580⟩,⟨(R u108 Z2294 108),(R Z6454 u28 28),(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3517,(R Z7077 u74 74),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3861,Z7299,(R Z162 u20 20)⟩,⟨(R Z940 u20 20),Z4852,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1791 u43 43),(R (R (R Z5785 u53 53) u63 63) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 Z2703 116),(R Z6732 u74 74),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4206,(R Z7592 u28 28),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),Z5018,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1966,Z6046,Z1966,Z1966⟩,⟨(R u116 Z2917 116),Z6821,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u108 Z590 108),(R Z4454 u53 53),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1358,(R (R Z5362 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2080,Z6274,Z2080,Z2080⟩,⟨Z3352,(R Z6936 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z779,Z4682,Z779,Z779⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5594 u53 53),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2431,(R u61 Z6507 61),Z2431,Z2431⟩,⟨Z3569,(R Z7121 u74 74),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R Z7166 u74 74),(R u65 Z19 65)⟩,⟨Z806,Z4734,Z806,Z806⟩,⟨(R u1 Z1672 1),Z5656,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 Z2499 108),Z6570,(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨Z262,Z3976,Z7400,Z262⟩,⟨(R u84 Z1010 84),(R (R (R Z4900 u53 53) u63 63) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1851,Z5860,Z1851,Z1851⟩,⟨(R Z2766 u125 125),Z6758,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4259 u29 29),(R Z7691 u28 28),(R u1 Z389 1)⟩,⟨Z1184,(R (R (R Z5234 u29 29) u63 63) u127 127),Z1184,Z1184⟩,⟨(R u71 Z2012 71),(R Z6122 u74 74),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6849,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z650,Z4514,Z650,Z650⟩,⟨(R u84 Z1425 84),(R Z5413 u53 53),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6362 u28 28),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3424,(R Z6993 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z35,Z3712,Z7220,Z35⟩,⟨Z864,Z4786,Z864,Z864⟩,⟨Z1726,(R (R Z5706 u63 63) u127 127),Z1726,Z1726⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R u61 Z6635 61),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z296,(R Z4034 u53 53),(R Z7445 u28 28),Z296⟩,⟨Z1064,Z4947,Z1064,Z1064⟩,⟨Z1902,(R u61 Z5951 61),Z1902,Z1902⟩,⟨Z2832,Z6782,Z2832,Z2832⟩⟩,⟨⟨Z464,(R (R Z4310 u63 63) u127 127),(R Z7747 u28 28),Z464⟩,⟨Z1222,(R (R Z5288 u45 45) u53 53),Z1222,Z1222⟩,⟨Z2042,(R u61 Z6179 61),Z2042,Z2042⟩,⟨(R u108 Z3116 108),Z6882,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R Z4574 u53 53),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨Z1490,(R (R Z5513 u29 29) u45 45),Z1490,Z1490⟩,⟨(R u108 (R u107 Z2275 107) 108),(R u61 (R Z6411 u28 28) 61),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3470,(R Z7050 u74 74),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3783,Z7265,(R u65 Z71 65)⟩,⟨(R u84 Z904 84),(R Z4834 u53 53),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1758,Z5750,Z1758,Z1758⟩,⟨(R u116 Z2646 116),Z6718,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4084,Z7509,(R u71 Z324 71)⟩,⟨Z1105,Z4989,Z1105,Z1105⟩,⟨(R (R Z1945 u46 46) u54 54),(R u61 Z5999 61),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6806,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z546,(R (R Z4391 u29 29) u45 45),Z546,Z546⟩,⟨(R u121 Z1280 121),(R Z5327 u29 29),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2067,Z6238,Z2067,Z2067⟩,⟨Z3321,Z6916,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4648 u45 45) u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1585,(R (R Z5563 u29 29) u45 45),Z1585,Z1585⟩,⟨Z2339,Z6466,Z2339,Z2339⟩,⟨Z3528,(R Z7090 u74 74),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3866,Z7325,(R Z166 u20 20)⟩,⟨(R u84 Z945 84),(R (R Z4858 u63 63) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u107 Z1805 107),(R (R (R Z5822 u45 45) u63 63) u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6737 u74 74),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4215,Z7609,(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),Z5036,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1974 u110 110),Z6058,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u116 Z2923 116),Z6826,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R Z620 u29 29),Z4470,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z5371,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R u121 Z2115 121),Z6298,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3359,Z6941,Z3359,Z3359⟩⟩,⟨⟨Z784,Z4688,Z784,Z784⟩,⟨Z1639,Z5610,Z1639,Z1639⟩,⟨(R u107 Z2440 107),Z6522,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3579,(R (R Z7129 u28 28) u74 74),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,Z7182,(R u65 Z23 65)⟩,⟨Z810,Z4745,Z810,Z810⟩,⟨(R u65 Z1695 65),Z5670,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),Z6582,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z270,Z3990,Z7404,Z270⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4924,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u108 Z1859 108),(R (R (R Z5871 u53 53) u63 63) u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2771 u125 125),Z6764,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4271,Z7707,(R u65 Z427 65)⟩,⟨(R Z1203 u20 20),(R Z5243 u53 53),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2019 71),(R Z6134 u74 74),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),Z6856,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z654,Z4530,Z654,Z654⟩,⟨(R u84 Z1431 84),(R (R Z5417 u63 63) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6370,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3430,(R Z7000 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3753,Z7237,(R u1 Z39 1)⟩,⟨(R Z885 u20 20),(R Z4795 u53 53),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1739,(R Z5713 u53 53),Z1739,Z1739⟩,⟨(R u116 Z2598 116),(R u61 Z6655 61),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4046 u63 63) u127 127),(R Z7450 u28 28),(R u7 Z306 7)⟩,⟨Z1073,Z4953,Z1073,Z1073⟩,⟨Z1911,Z5962,Z1911,Z1911⟩,⟨Z2854,Z6786,Z2854,Z2854⟩⟩,⟨⟨Z514,Z4342,(R Z7753 u28 28),Z514⟩,⟨(R u84 Z1226 84),(R (R Z5297 u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2047,Z6190,Z2047,Z2047⟩,⟨(R u126 Z3204 126),(R Z6890 u74 74),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4579,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5528 u29 29) u53 53),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u108 Z2279 108),Z6426,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3491,(R Z7061 u74 74),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,Z7272,(R u7 (R u1 Z100 1) 7)⟩,⟨Z908,Z4839,Z908,Z908⟩,⟨Z1762,(R (R (R Z5767 u45 45) u63 63) u127 127),Z1762,Z1762⟩,⟨Z2665,Z6722,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z328 71),(R Z4106 u53 53),(R Z7526 u28 28),(R u71 Z328 71)⟩,⟨Z1118,(R Z5004 u45 45),Z1118,Z1118⟩,⟨Z1951,Z6010,Z1951,Z1951⟩,⟨Z2908,Z6810,Z2908,Z2908⟩⟩,⟨⟨Z557,(R Z4411 u29 29),Z557,Z557⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z5333 u29 29),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2071,(R u61 Z6247 61),Z2071,Z2071⟩,⟨Z3326,Z6924,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z751 71),(R Z4659 u53 53),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1601 u127 127),(R Z5569 u29 29),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6490,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3545,(R Z7100 u74 74),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3895,(R Z7343 u28 28),(R u84 Z187 84)⟩,⟨Z969,(R Z4864 u53 53),Z969,Z969⟩,⟨Z1819,(R (R Z5833 u45 45) u53 53),Z1819,Z1819⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6742 u74 74),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4227,Z7624,(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),(R Z5043 u53 53),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1981 7),(R u61 Z6071 61),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2951 121),Z6832,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z628,Z4486,Z628,Z628⟩,⟨Z1374,Z5376,Z1374,Z1374⟩,⟨(R u121 (R u107 Z2123 107) 121),(R u61 (R Z6311 u28 28) 61),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3380,Z6964,Z3380,Z3380⟩⟩,⟨⟨Z790,(R Z4694 u53 53),Z790,Z790⟩,⟨Z1649,(R (R Z5628 u45 45) u53 53),Z1649,Z1649⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6538 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3615,(R (R Z7134 u28 28) u74 74),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35704 ok35704)
