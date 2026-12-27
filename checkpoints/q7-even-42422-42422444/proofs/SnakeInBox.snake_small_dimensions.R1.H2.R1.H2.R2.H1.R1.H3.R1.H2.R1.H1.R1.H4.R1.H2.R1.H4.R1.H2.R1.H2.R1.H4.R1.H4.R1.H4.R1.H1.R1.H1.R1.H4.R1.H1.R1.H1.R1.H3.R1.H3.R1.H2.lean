import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s27696 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85770967367708) (lf 90117) (lf 90117)) (node (lf 6644080675) (lf 8855256909476329340980) (lf 6644080675) (lf 6644080675)) (node (lf 12175256455500821782538) (lf 1103478676735262756) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 202317723713584) (lf 8781623039076013375510) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 684626317392527492) (lf 9371648634557661675544) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3288719403) (lf 981884780365283382) (lf 3288719403) (lf 3288719403)) (node (lf 9003002017000365523092) (lf 6124985639985762959368) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310388927) (lf 828759099868315690) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1220629) (lf 8412724187497681911832) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 1116998268757917760) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101304989) (lf 7305793433487435923464) (lf 15101304989) (lf 15101304989)) (lf 3195179)) (node (node (lf 972878684850667668) (lf 1026919677798285356) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953567416) (lf 1144050653250650198) (lf 12953567416) (lf 12953567416)) (node (lf 13208400242012121219110) (lf 828747003763834900) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408231))) (node (node (node (lf 1597573) (lf 126450682658827) (lf 1597573) (lf 1597573)) (node (lf 12148056197) (lf 918833285130944564) (lf 12148056197) (lf 12148056197)) (node (lf 121509793849485) (lf 1103512761730449446) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007251) (lf 891803990382395424) (lf 2007251) (lf 2007251))) (node (node (lf 7526974222789667537028) (lf 7084360455804573614104) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 9371954895824997842998) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882133) (lf 7305586267904576503816) (lf 66526426882133) (lf 66526426882133)) (node (lf 3547567) (lf 891817192172601406) (lf 3547567) (lf 3547567))) (node (node (lf 99516339626117) (lf 8486313007608072929308) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416622745) (lf 1008922871206674504) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862815) (lf 828743704692031500) (lf 140202833862815) (lf 140202833862815)) (lf 3309887)) (node (node (lf 981871590588432522) (lf 116553870164012) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161633475) (lf 134702523547656) (lf 14161633475) (lf 14161633475)) (node (lf 16175128805) (lf 828759098391920660) (lf 16175128805) (lf 16175128805)) (lf 3506547))) (node (node (node (lf 2483134469) (lf 136348770959418) (lf 2483134469) (lf 2483134469)) (node (lf 11879637157) (lf 9150539922645040398388) (lf 11879637157) (lf 11879637157)) (node (lf 16174915729) (lf 1103489673596534846) (lf 16174915729) (lf 16174915729)) (node (lf 8121147479) (lf 909835981346619424) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302663) (lf 8855256894083166552088) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 5771952186) (lf 1466419) (lf 1466419)) (node (lf 66526963769369) (lf 999873890375434248) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260687) (lf 7969885260326791331908) (lf 3260687) (lf 3260687))) (node (node (lf 84022336846697872777953286) (lf 85767678803996) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 532509) (lf 1035951066443415624) (lf 532509) (lf 532509)) (node (lf 123709958095064) (lf 792710503452639244) (lf 123709958095064) (lf 123709958095064)) (lf 3195211)) (node (node (lf 120956816359564) (lf 1144019866924613676) (lf 120956816359564) (lf 120956816359564)) (node (lf 117111747289221) (lf 1103503963892465676) (lf 117111747289221) (lf 117111747289221)) (node (lf 15235375275) (lf 8781541973183208931348) (lf 15235375275) (lf 15235375275)) (lf 3473791))) (node (node (node (lf 73735) (lf 1026937272333533268) (lf 73735) (lf 73735)) (node (lf 1450121) (lf 100060390441014) (lf 1450121) (lf 1450121)) (node (lf 1744981) (lf 1103512765488545886) (lf 1744981) (lf 1744981)) (node (lf 25233924214) (lf 7231916401692590342182) (lf 25233924214) (lf 25233924214))) (node (node (lf 1204243) (lf 1116976278525247512) (lf 1204243) (lf 1204243)) (node (lf 1098979476296319124) (lf 1117019159478976570) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610379350171) (lf 7453250292487068925960) (lf 122610379350171) (lf 122610379350171)) (lf 3244315)) (node (node (lf 48929945346057) (lf 8265096193911231774748) (lf 48929945346057) (lf 48929945346057)) (node (lf 140200686117047) (lf 1144030862041071700) (lf 140200686117047) (lf 140200686117047)) (node (lf 195719848542244) (lf 8191147079233580695564) (lf 195719848542244) (lf 195719848542244)) (lf 3359067)) (node (node (lf 14966579351) (lf 1117009263874179116) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 134702523662358) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826572574767) (lf 7305658333195195957270) (lf 69826572574767) (lf 69826572574767)) (lf 83571944112152)))) (node (node (node (node (lf 155655) (lf 98959536521227) (lf 155655) (lf 155655)) (node (lf 11476967587) (lf 918833285130829876) (lf 11476967587) (lf 11476967587)) (node (lf 14698520779) (lf 1103490771363348516) (lf 14698520779) (lf 14698520779)) (node (lf 16175194289) (lf 828753601236353050) (lf 16175194289) (lf 16175194289))) (node (node (lf 614411) (lf 864774695634173976) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 1144014369366540342) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 7305577260705321746440) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204243271870) (lf 7969876238833885413418) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 46732801187861) (lf 9371981900930087698456) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 9371981922920320254016) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 7969885227341442498568) (lf 1826911) (lf 1826911)) (lf 3178801)) (node (node (lf 50031738724379) (lf 1144013269854748716) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 9372063002007264231514) (lf 4765294659) (lf 4765294659)) (node (lf 16577847527) (lf 882786895388737556) (lf 16577847527) (lf 16577847527)) (lf 3211631))) (node (node (node (lf 1204363) (lf 98965375107124) (lf 1204363) (lf 1204363)) (node (lf 1026919682161262724) (lf 1008905279020531764) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13758931085) (lf 1103486374122078256) (lf 13758931085) (lf 13758931085)) (node (lf 2023603) (lf 891809487940616224) (lf 2023603) (lf 2023603))) (node (node (lf 647185) (lf 8264952076524132401176) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 105557948629050) (lf 1450033) (lf 1450033)) (node (lf 53332287348761) (lf 693629111553441800) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227913) (lf 999906881764573252) (lf 3227913) (lf 3227913))) (node (node (lf 6641530511650192507012) (lf 819740897981153308) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16711688377) (lf 119852807929928) (lf 16711688377) (lf 16711688377)) (node (lf 1144037465621479582) (lf 7453151215494289850380) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3227973)) (node (node (lf 2214830107) (lf 126450682773548) (lf 2214830107) (lf 2214830107)) (node (lf 46734143692867) (lf 1103492968507588616) (lf 46734143692867) (lf 46734143692867)) (node (lf 1974503) (lf 891813891221798932) (lf 1974503) (lf 1974503)) (lf 3424633))) (node (node (node (lf 9463472261) (lf 112159246352456) (lf 9463472261) (lf 9463472261)) (node (lf 1450151) (lf 1026919677798563892) (lf 1450151) (lf 1450151)) (node (lf 16107798672) (lf 1103492972534120516) (lf 16107798672) (lf 16107798672)) (node (lf 8523800631) (lf 7305658340891777351716) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187857) (lf 954846689523875864) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 126450682888250) (lf 12148170915) (lf 12148170915)) (node (lf 136904298930329) (lf 7305649318299359805448) (lf 136904298930329) (lf 136904298930329)) (node (lf 3195157) (lf 8781623064364780814404) (lf 3195157) (lf 3195157))) (node (node (lf 100615985504407) (lf 7822284264148849655836) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564735) (lf 1117018059967332424) (lf 1564735) (lf 1564735)) (node (lf 6778806307) (lf 909804095509102604) (lf 6778806307) (lf 6778806307)) (lf 3342667)) (node (node (lf 4228128799) (lf 119852807815212) (lf 4228128799) (lf 4228128799)) (node (lf 954875284410613892) (lf 1103472078591655956) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 129757540335786) (lf 7231817313704694988822) (lf 129757540335786) (lf 129757540335786)) (lf 112159246352395))) (node (node (node (lf 1122439) (lf 131950455947350) (lf 1122439) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 1035927976698921014) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12544182333624451366932) (lf 630578716770140168) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16711884985) (lf 891813892429758502) (lf 16711884985) (lf 16711884985))) (node (node (lf 3422740499) (lf 8265096191712208519192) (lf 3422740499) (lf 3422740499)) (node (lf 1499191) (lf 954868679756546112) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 7305703361494888349704) (lf 120410684874907) (lf 120410684874907)) (lf 3211553)) (node (node (lf 48930482233353) (lf 9371900838335818137628) (lf 48930482233353) (lf 48930482233353)) (node (lf 140200551833759) (lf 9150593983432754987092) (lf 140200551833759) (lf 140200551833759)) (node (lf 130307497681061) (lf 7305793435686459179020) (lf 130307497681061) (lf 130307497681061)) (lf 3342687)) (node (node (lf 53328528777233) (lf 136347495612460) (lf 53328528777233) (lf 53328528777233)) (node (lf 126457193447558) (lf 1103503964563554326) (lf 126457193447558) (lf 126457193447558)) (node (lf 16175194343) (lf 855785094336987158) (lf 16175194343) (lf 16175194343)) (lf 1026904287253135384)))) (node (node (node (node (lf 286739) (lf 3892674571) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 1008905279020417076) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 1103512761596231716) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974449) (lf 792723697592205344) (lf 1974449) (lf 1974449))) (node (node (lf 1663115) (lf 981868287690637336) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 8855392018564662329398) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 8781316786604770230280) (lf 52232641372183) (lf 52232641372183)) (node (lf 3187075) (lf 972878686393663536) (lf 3187075) (lf 3187075))) (node (node (lf 99516339626131) (lf 864776894657429532) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526455) (lf 981896874993221704) (lf 12953526455) (lf 12953526455)) (node (lf 52232909938767) (lf 8781623031379431981064) (lf 52232909938767) (lf 52232909938767)) (lf 3309873)) (node (node (lf 85232590957989897477251082) (lf 954863182198259756) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 6644359235) (lf 1103458883646619656) (lf 6644359235) (lf 6644359235)) (node (lf 15503777959) (lf 828752501322055700) (lf 15503777959) (lf 15503777959)) (lf 3342703))) (node (node (node (lf 1597603) (lf 100064886849590) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 1144013269854912564) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302214727) (lf 1103503966308384816) (lf 5302214727) (lf 5302214727)) (node (lf 1108019663920054450) (lf 108863999754272) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 647215) (lf 9371756720948718764056) (lf 647215) (lf 647215)) (node (lf 11216124835161333678096) (lf 1008911876090232890) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53332287332425) (lf 747672307484590088) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195149) (lf 999907981276201030) (lf 3195149) (lf 3195149))) (node (node (lf 7822230220957683957892) (lf 819740899860201500) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638576050203) (lf 131948912230472) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018337) (lf 828744804203675660) (lf 53332690018337) (lf 53332690018337)) (lf 3211591)) (node (node (lf 2214830093) (lf 105557948629036) (lf 2214830093) (lf 2214830093)) (node (lf 55531042054213) (lf 1103463281961631756) (lf 55531042054213) (lf 55531042054213)) (node (lf 2040037) (lf 7305793440084505690132) (lf 2040037) (lf 2040037)) (lf 3539321))) (node (node (node (lf 10000375941) (lf 125353386082376) (lf 10000375941) (lf 10000375941)) (node (lf 12416589989) (lf 8265123228703135580212) (lf 12416589989) (lf 12416589989)) (node (lf 6107603027) (lf 1103500669249847366) (lf 6107603027) (lf 6107603027)) (node (lf 17114800375) (lf 7969849213937586257956) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214731785) (lf 7822284261949826400280) (lf 2214731785) (lf 2214731785)) (node (lf 819754100241744018) (lf 1008922871206674490) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 136354476007576) (lf 7231871349203642138632) (lf 136354476007576) (lf 136354476007576)) (node (lf 3211543) (lf 8191327257303536304202) (lf 3211543) (lf 3211543))) (node (node (lf 819742003801809030) (lf 954848888547246108) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 35738356211743) (lf 1144050653250650184) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892579) (lf 7305649320498383061004) (lf 1892579) (lf 1892579)) (lf 3375445)) (node (node (lf 6375596059) (lf 131948912115756) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 1103486372243030036) (lf 1630279) (lf 1630279)) (node (lf 1941709) (lf 101165136347158) (lf 1941709) (lf 1941709)) (lf 125353386082315))) (node (node (node (lf 1122313) (lf 1117015861950873696) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 7822284278442500816950) (lf 26941055131685) (lf 26941055131685)) (node (lf 117112149942421) (lf 7231754255613330292744) (lf 117112149942421) (lf 117112149942421)) (node (lf 1941725) (lf 1071957877524906022) (lf 1941725) (lf 1941725))) (node (node (lf 10403094675) (lf 9150539907251877609496) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 1035933474257174592) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 990912328639266970) (lf 882806691161735176) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227941)) (node (node (lf 119307280507029) (lf 98959939239980) (lf 119307280507029) (lf 119307280507029)) (node (lf 1144019871287591070) (lf 9371972926716181774420) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15369543845) (lf 8191327223218675843084) (lf 15369543845) (lf 15369543845)) (lf 3490145)) (node (node (lf 87046200935750735069642768) (lf 1080990361923141676) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 48933166948361) (lf 134701985955872) (lf 48933166948361) (lf 48933166948361)) (node (lf 140203907735727) (lf 7969849206241004863510) (lf 140203907735727) (lf 140203907735727)) (lf 1080947482781679640)))) (node (node (node (node (lf 1106053) (lf 116557561364524) (lf 1106053) (lf 1106053)) (node (lf 10773132750418740527108) (lf 1116991671687921716) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14832738507) (lf 1103489671985922086) (lf 14832738507) (lf 14832738507)) (node (lf 811059) (lf 972867685371379744) (lf 811059) (lf 811059))) (node (node (lf 81000834017446539126980612) (lf 1080947480969183256) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 1080963973643943990) (lf 12819243183) (lf 12819243183)) (node (lf 103367511432038389123694614) (lf 6124994647185017716744) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3318163) (lf 8191237171017337569328) (lf 3318163) (lf 3318163))) (node (node (lf 99516339658901) (lf 7084360458003596869660) (lf 99516339658901) (lf 99516339658901)) (node (lf 136901614297241) (lf 1080976068271767624) (lf 136901614297241) (lf 136901614297241)) (node (lf 105785658228184424395685918) (lf 6051198665889813790732) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3391803)) (node (node (lf 711654513434574986) (lf 1080963973643681836) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235326147) (lf 134699301470216) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941383) (lf 7231871355800711905300) (lf 135805726941383) (lf 135805726941383)) (lf 3457393))) (node (node (node (lf 1409359877) (lf 9328836666) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 8265096207105371308084) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731143) (lf 134703731900490) (lf 7449731143) (lf 7449731143)) (node (lf 2007221) (lf 891820483057057824) (lf 2007221) (lf 2007221))) (node (node (lf 1302673) (lf 819738700836945944) (lf 1302673) (lf 1302673)) (node (lf 12953460881) (lf 1116998268757737530) (lf 12953460881) (lf 12953460881)) (node (lf 48933972287513) (lf 882780298318970888) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326221) (lf 1071975470918910040) (lf 3326221) (lf 3326221))) (node (node (lf 30238650343447) (lf 9371765730346996776988) (lf 30238650343447) (lf 30238650343447)) (node (lf 483373) (lf 1035947767908483144) (lf 483373) (lf 483373)) (node (lf 193520556769312) (lf 828747003226963980) (lf 193520556769312) (lf 193520556769312)) (lf 3342663)) (node (node (lf 86321998758028) (lf 1026926274868150316) (lf 86321998758028) (lf 86321998758028)) (node (lf 97926681115941660810297348) (lf 1103486371706159116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040960171) (lf 8781532965983954173972) (lf 16040960171) (lf 16040960171)) (lf 3359103))) (node (node (node (lf 13221666949) (lf 1008918475777507404) (lf 13221666949) (lf 13221666949)) (node (lf 1515685) (lf 9371954894725486215220) (lf 1515685) (lf 1515685)) (node (lf 14295916691) (lf 1103503968053215306) (lf 14295916691) (lf 14295916691)) (node (lf 17114783927) (lf 8191246171619522560036) (lf 17114783927) (lf 17114783927))) (node (node (lf 11879456909) (lf 954846689523990552) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740181) (lf 126450683002938) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232909840411) (lf 8781397851398063046664) (lf 52232909840411) (lf 52232909840411)) (lf 3326231)) (node (node (lf 13745439023113) (lf 1035913683047874588) (lf 13745439023113) (lf 13745439023113)) (node (lf 96114251527134608588390430) (lf 1008922871206690900) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1859747) (lf 7453232280287582666764) (lf 1859747) (lf 1859747)) (lf 3490133)) (node (node (lf 10671579287) (lf 1144026463994478636) (lf 10671579287) (lf 10671579287)) (node (lf 56630151028807) (lf 134700240994326) (lf 56630151028807) (lf 56630151028807)) (node (lf 1957999) (lf 7231862349700968775702) (lf 1957999) (lf 1957999)) (lf 819738704125280280))) (node (node (node (lf 79791760533807327459983364) (lf 702645110525100056) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288703013) (lf 9150449851752004452406) (lf 3288703013) (lf 3288703013)) (node (lf 121510330671253) (lf 8190984947447971807240) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720444884563640414) (lf 8191237165519779430438) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12013723795) (lf 1080947480969527320) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 8265096213702441074752) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853197) (lf 1071957875511640072) (lf 14832853197) (lf 14832853197)) (lf 3260711)) (node (node (lf 119307280490633) (lf 954862082686615596) (lf 119307280490633) (lf 119307280490633)) (node (lf 35738356162593) (lf 1026943867054456918) (lf 35738356162593) (lf 35738356162593)) (node (lf 56631493189671) (lf 7231799298206673846292) (lf 56631493189671) (lf 56631493189671)) (lf 3424613)) (node (node (lf 1335331) (lf 7822239241346715402292) (lf 1335331) (lf 1335331)) (node (lf 1477229061188648968) (lf 134704670638112) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 1144046262788341934) (lf 8191237156723686408214) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 85771235459100))))) (node (node (node (node (node (lf 155653) (lf 1008892087498440732) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 9371765743541136310324) (lf 2886000675) (lf 2886000675)) (node (lf 12175256455500754599946) (lf 134702523777060) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 24696987696) (lf 738675003700281370) (lf 24696987696) (lf 24696987696))) (node (node (lf 106507) (lf 810731499300421656) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 1008906378532159542) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834291348) (lf 6493920521460625080328) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140204310257855) (lf 882806693443436586) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 29139004497941) (lf 8855446045267516456984) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 1144019866924793920) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832804045) (lf 7453367386077380771848) (lf 14832804045) (lf 14832804045)) (lf 3244331)) (node (node (lf 972878684850667656) (lf 1035926877187244076) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953567408) (lf 8412724223781565628506) (lf 12953567408) (lf 12953567408)) (node (lf 13208400242012120989734) (lf 7305604288900155785236) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3424615))) (node (node (node (lf 1204359) (lf 136348502523948) (lf 1204359) (lf 1204359)) (node (lf 15369412773) (lf 954862082686779444) (lf 15369412773) (lf 15369412773)) (node (lf 130305886871693) (lf 134702523826218) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007219) (lf 999890383049900064) (lf 2007219) (lf 2007219))) (node (node (lf 918813498284261508) (lf 810731500642664472) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819226791) (lf 9371972910223507357750) (lf 12819226791) (lf 12819226791)) (node (lf 48934106603545) (lf 7453160220494521352200) (lf 48934106603545) (lf 48934106603545)) (node (lf 3383707) (lf 972881985465417790) (lf 3383707) (lf 3383707))) (node (node (lf 117108525670533) (lf 8855247889082935050268) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622837) (lf 1035944469373550664) (lf 16711622837) (lf 16711622837)) (node (lf 140202699612319) (lf 7010429357724455305228) (lf 140202699612319) (lf 140202699612319)) (lf 3350935)) (node (node (lf 1286173) (lf 119852807700524) (lf 1286173) (lf 1286173)) (node (lf 15235375299) (lf 1103486371437723656) (lf 15235375299) (lf 15235375299)) (node (lf 16711999717) (lf 7231916391796985692180) (lf 16711999717) (lf 16711999717)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 954868679756480519) (lf 4630618117) (lf 4630618117)) (node (lf 12416508069) (lf 9371900851529957670964) (lf 12416508069) (lf 12416508069)) (node (lf 16175079569) (lf 1103490773108179006) (lf 16175079569) (lf 16175079569)) (node (lf 8121147447) (lf 972886377069330464) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433735) (lf 9371765728147973521432) (lf 1433735) (lf 1433735)) (node (lf 3691421747) (lf 119852807815226) (lf 3691421747) (lf 3691421747)) (node (lf 66526426767385) (lf 1071931485487104008) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293455) (lf 8191246189211708604484) (lf 3293455) (lf 3293455))) (node (node (lf 84023517438318590189256710) (lf 1116978477548388380) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 434221) (lf 1117015860944044104) (lf 434221) (lf 434221)) (node (lf 1859683) (lf 101164465258508) (lf 1859683) (lf 1859683)) (lf 3244363)) (node (node (lf 1302559) (lf 112155286896684) (lf 1302559) (lf 1302559)) (node (lf 125907840311429) (lf 1103512759985618956) (lf 125907840311429) (lf 125907840311429)) (node (lf 130857723248842) (lf 8191264177221939052564) (lf 130857723248842) (lf 130857723248842)) (lf 3506559))) (node (node (node (lf 188423) (lf 1080980466318344199) (lf 188423) (lf 188423)) (node (lf 1515657) (lf 954863182198292534) (lf 1515657) (lf 1515657)) (node (lf 48933972254741) (lf 5460866824533992112136) (lf 48933972254741) (lf 48933972254741)) (node (lf 206716307161176) (lf 7305703377987562766374) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1543675923) (lf 1143997876692123672) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 1144040757645852730) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510733373595) (lf 7969759126551875895304) (lf 121510733373595) (lf 121510733373595)) (lf 3277083)) (node (node (lf 18143619751945) (lf 8412670146501176623132) (lf 18143619751945) (lf 18143619751945)) (node (lf 140200686117039) (lf 8855419056655101018196) (lf 140200686117039) (lf 140200686117039)) (node (lf 1603336999258325028) (lf 882806691430170636) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391835)) (node (node (lf 14966841503) (lf 1144030862041055276) (lf 14966841503) (lf 14966841503)) (node (lf 13356253318) (lf 1103489670912180246) (lf 13356253318) (lf 13356253318)) (node (lf 13503521126143398363182) (lf 7969741119849947774998) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 981868290710913048)))) (node (node (node (node (lf 155659) (lf 98965375057964) (lf 155659) (lf 155659)) (node (lf 12013838499) (lf 954862082686664756) (lf 12013838499) (lf 12013838499)) (node (lf 14698504387) (lf 1103492970386636836) (lf 14698504387) (lf 14698504387)) (node (lf 16175194289) (lf 7305793443383040573466) (lf 16175194289) (lf 16175194289))) (node (node (lf 1155211) (lf 918817891967926296) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 954863182332723254) (lf 4228243499) (lf 4228243499)) (node (lf 52232641470535) (lf 7453151213295266594824) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204243140798) (lf 7969885246033140170794) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 83417800140907063963435012) (lf 810733698323677212) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106115288719541) (lf 9372062987713613070400) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332690034775) (lf 8191246156226359771144) (lf 53332690034775) (lf 53332690034775)) (lf 3211569)) (node (node (lf 50031738740763) (lf 100059450884140) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033730115) (lf 9150612004428334268512) (lf 5033730115) (lf 5033730115)) (node (lf 16040911047) (lf 891794094777696276) (lf 16040911047) (lf 16040911047)) (lf 3244399))) (node (node (node (lf 1597579) (lf 1008905281637974068) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 1026919677798449204) (lf 1368103) (lf 1368103)) (node (lf 14832738445) (lf 1103489672657010736) (lf 14832738445) (lf 14832738445)) (node (lf 1859795) (lf 999895880608120864) (lf 1859795) (lf 1859795))) (node (node (lf 253963) (lf 8412526029114077249560) (lf 253963) (lf 253963)) (node (lf 62126769446957) (lf 918839882200645690) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426882121) (lf 828747002958528520) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260681) (lf 1071964475802632260) (lf 3260681) (lf 3260681))) (node (node (lf 7822122132367603810436) (lf 7084369465202851627036) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 136902151184537) (lf 123151745466440) (lf 136902151184537) (lf 136902151184537)) (node (lf 139653010940062) (lf 7969660049559096819724) (lf 139653010940062) (lf 139653010940062)) (lf 3260741)) (node (node (lf 15944730714125) (lf 131948912001068) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530236715075) (lf 1103500665089097736) (lf 55530236715075) (lf 55530236715075)) (node (lf 2040039) (lf 972878684514615316) (lf 2040039) (lf 2040039)) (lf 3449251))) (node (node (node (lf 10000343173) (lf 116553870278663) (lf 10000343173) (lf 10000343173)) (node (lf 12416508041) (lf 1035926877187522612) (lf 12416508041) (lf 12416508041)) (node (lf 16107962512) (lf 1103500669115629636) (lf 16107962512) (lf 16107962512)) (node (lf 7986798679) (lf 828755800930730020) (lf 7986798679) (lf 7986798679))) (node (node (lf 1140957193) (lf 1008889885857628184) (lf 1140957193) (lf 1140957193)) (node (lf 12148170899) (lf 131948912115770) (lf 12148170899) (lf 12148170899)) (node (lf 136354476007636) (lf 7969732104954111623176) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227925) (lf 7969903275824812474438) (lf 3227925) (lf 3227925))) (node (node (lf 6715326495144419672198) (lf 864776896133988380) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356244535) (lf 1080990361923141704) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876195) (lf 972854491231813644) (lf 1876195) (lf 1876195)) (lf 3391821)) (node (node (lf 6375612447) (lf 123151745351724) (lf 6375612447) (lf 6375612447)) (node (lf 1026932878448541828) (lf 1103473178103300116) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130857051963562) (lf 7305604289999667413014) (lf 130857051963562) (lf 130857051963562)) (lf 116557292929035))) (node (node (node (lf 1237127) (lf 136348502523990) (lf 1237127) (lf 1237127)) (node (lf 10994466657705893576714) (lf 1116992771199549494) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1531272257522401300) (lf 6124949611188743929864) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1121531563521802424) (lf 909828290939273254) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5570224147) (lf 8412670144302153367576) (lf 5570224147) (lf 5570224147)) (node (lf 30239992635415) (lf 105558888218688) (lf 30239992635415) (lf 30239992635415)) (node (lf 999920078253867210) (lf 7453277314084833198088) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244321)) (node (node (lf 10330573015638421438472) (lf 981870486714236956) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 864796144030826654) (lf 9371954912317672259668) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 125909316706469) (lf 7969876222341210996748) (lf 125909316706469) (lf 125909316706469)) (lf 3408225)) (node (node (lf 53330676293661) (lf 139646433148972) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166964805) (lf 1103490770692259866) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114734831) (lf 882806692101259286) (lf 17114734831) (lf 17114734831)) (lf 1035911486239457304)))) (node (node (node (node (lf 548883) (lf 9328607276) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 1026919677798334516) (lf 15235113123) (lf 15235113123)) (node (lf 182524098199620) (lf 1103478676869480486) (lf 182524098199620) (lf 182524098199620)) (node (lf 974947) (lf 855774093314916384) (lf 974947) (lf 974947))) (node (node (lf 1155085) (lf 1008889885857513496) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 9150539923744552026166) (lf 7449600047) (lf 7449600047)) (node (lf 65426780905495) (lf 5682272789415183171592) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195139) (lf 7969849220534656024624) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670547) (lf 85766739165212) (lf 117108525670547) (lf 117108525670547)) (node (lf 136902151184567) (lf 1008918473160097864) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825364451415) (lf 5534689831825006821388) (lf 69825364451415) (lf 69825364451415)) (lf 3391797)) (node (node (lf 85232590957989897410068490) (lf 100061329932332) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13356277955) (lf 1103463281693196296) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526599) (lf 7305649324896429572116) (lf 131407143526599) (lf 131407143526599)) (lf 3375473))) (node (node (node (lf 7158066364012550996100) (lf 9060286522) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10846928735012479320070) (lf 7822338320538517733428) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6375989323) (lf 1103512762401538096) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 118759604551712) (lf 2040053) (lf 2040053))) (node (node (lf 81605370723245044590002182) (lf 819738698957897752) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460911) (lf 1026926274868150330) (lf 12953460911) (lf 12953460911)) (node (lf 66526963769429) (lf 792708304429383688) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244301) (lf 1071965575314260038) (lf 3244301) (lf 3244301))) (node (node (lf 7822230220957885309060) (lf 8412535038512355262492) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11584834533905444192282) (lf 136347495612488) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 193520556818520) (lf 7231799293808627335180) (lf 193520556818520) (lf 193520556818520)) (lf 3227975)) (node (node (lf 86322065875085) (lf 918839882200645676) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042086981) (lf 134699569905676) (lf 55531042086981) (lf 55531042086981)) (node (lf 2040049) (lf 7453367392674450538516) (lf 2040049) (lf 2040049)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 136348502523976) (lf 11074117765) (lf 11074117765)) (node (lf 11879620745) (lf 8855419039062914973748) (lf 11879620745) (lf 11879620745)) (node (lf 6107619411) (lf 1103503967784779846) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 7305793448880598712356) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473609) (lf 864774697110732824) (lf 3288473609) (lf 3288473609)) (node (lf 1482805) (lf 1144030862041055290) (lf 1482805) (lf 1482805)) (node (lf 1117015867454554264) (lf 7305658325498614562824) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3227927)) (node (node (lf 819742003734659206) (lf 85767678918684) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823350956087) (lf 9150539935839179931724) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007363) (lf 828753600296828940) (lf 15504007363) (lf 15504007363)) (lf 3391829)) (node (node (lf 4228112407) (lf 136347495497772) (lf 4228112407) (lf 4228112407)) (node (lf 47833655337027) (lf 1103489670777962516) (lf 47833655337027) (lf 47833655337027)) (node (lf 16175177957) (lf 882787994900365334) (lf 16175177957) (lf 16175177957)) (lf 702645106632753159))) (node (node (node (lf 40133852209157) (lf 1117019160485757030) (lf 40133852209157) (lf 40133852209157)) (node (lf 3288703019) (lf 864791189785149494) (lf 3288703019) (lf 3288703019)) (node (lf 121510599237829) (lf 7305541231908302716936) (lf 121510599237829) (lf 121510599237829)) (node (lf 16376496348) (lf 7969849215037097885734) (lf 16376496348) (lf 16376496348))) (node (node (lf 12013707411) (lf 9371900836136794882072) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 1116998268757803072) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999919527894007962) (lf 891813890416492552) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162407)) (node (node (lf 101715094462601) (lf 864790088797028396) (lf 101715094462601) (lf 101715094462601)) (node (lf 9371810785588483047582) (lf 9372062998708729348180) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 130307497435301) (lf 5682272796012252938260) (lf 130307497435301) (lf 130307497435301)) (lf 3514795)) (node (node (lf 87046201075363972919820304) (lf 1144040757645852716) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1477229061188665412) (lf 16443179040) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 17114718439) (lf 7305793441184017317910) (lf 17114718439) (lf 17114718439)) (lf 1116976279532273688)))) (node (node (node (node (lf 1138821) (lf 9328836652) (lf 1138821) (lf 1138821)) (node (lf 12148056227) (lf 1144013269854797876) (lf 12148056227) (lf 12148056227)) (node (lf 15906480331) (lf 1103490771497566246) (lf 15906480331) (lf 15906480331)) (node (lf 1666396739890462770) (lf 792724797103849504) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 112710479126669) (lf 1116976278525018136) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040468655) (lf 1144014369366655030) (lf 16040468655) (lf 16040468655)) (node (lf 1777753) (lf 6493929528659879837704) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 7969885249331675054128) (lf 3350935) (lf 3350935))) (node (node (lf 117108525703317) (lf 810733699665920028) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953526453) (lf 1117004865827602504) (lf 12953526453) (lf 12953526453)) (node (lf 105785658223678075989245982) (lf 6124985642184786214924) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3211583)) (node (node (lf 8043492070650799079562) (lf 105557411708972) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624729795) (lf 1103472077786349576) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941351) (lf 7305658332095684329492) (lf 135805726941351) (lf 135805726941351)) (lf 3482023))) (node (node (node (lf 2483101701) (lf 119856096297018) (lf 2483101701) (lf 2483101701)) (node (lf 12282290339) (lf 8412670159695316156468) (lf 12282290339) (lf 12282290339)) (node (lf 7449862223) (lf 134704671424600) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 909834881834975264) (lf 2023543) (lf 2023543))) (node (node (lf 1433745) (lf 8264961083723387158552) (lf 1433745) (lf 1433745)) (node (lf 16174817457) (lf 1144019866924613690) (lf 16174817457) (lf 16174817457)) (node (lf 66526426865689) (lf 891787497707929608) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162383) (lf 7305793463174249873470) (lf 3162383) (lf 3162383))) (node (node (lf 47830836387863) (lf 864776894657544220) (lf 47830836387863) (lf 47830836387863)) (node (lf 483357) (lf 1117012562409111624) (lf 483357) (lf 483357)) (node (lf 15101321437) (lf 7305604284502109274124) (lf 15101321437) (lf 15101321437)) (lf 3457353)) (node (node (lf 120956816408724) (lf 1035933474257109036) (lf 120956816408724) (lf 120956816408724)) (node (lf 117111747289283) (lf 1103489670241091596) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040878283) (lf 7453376399873705295892) (lf 16040878283) (lf 16040878283)) (lf 3383707))) (node (node (node (lf 13221798021) (lf 1026932874287022156) (lf 13221798021) (lf 13221798021)) (node (lf 1351817) (lf 9371972909123995729972) (lf 1351817) (lf 1351817)) (node (lf 14698569923) (lf 1103512764146368586) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 8191327236412815376420) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187981) (lf 83568655663128) (lf 1187981) (lf 1187981)) (node (lf 99517816152213) (lf 131948912230458) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297154224275530) (lf 828755799051681800) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3424537)) (node (node (lf 48929945346069) (lf 1116978477548503068) (lf 48929945346069) (lf 48929945346069)) (node (lf 96114251522628260181950494) (lf 1026937269984608340) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1876069) (lf 8191102043237306908684) (lf 1876069) (lf 1876069)) (lf 3359063)) (node (node (lf 12819095707) (lf 116554004594732) (lf 12819095707) (lf 12819095707)) (node (lf 56630687899719) (lf 1103472078725873686) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826572574823) (lf 7969732112650693017622) (lf 69826572574823) (lf 69826572574823)) (lf 83572212318232))) (node (node (node (lf 9740205138888510980100) (lf 8412417942723020161048) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 918834384642572342) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834406084) (lf 8781280757807751200776) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1720444884563640382) (lf 8781532975879558823974) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14161207443) (lf 1116976278525362200) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 9150539929242110165056) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853149) (lf 7231979435594699227144) (lf 14832853149) (lf 14832853149)) (lf 3309863)) (node (node (lf 119309428007061) (lf 98961818288172) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115691389105) (lf 1117015860944044118) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808136231) (lf 7305586274501646270484) (lf 61029808136231) (lf 61029808136231)) (lf 3457381)) (node (node (lf 2617548835) (lf 819754093999734836) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 134705073340448) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 8781532967083465801750) (lf 1974385) (lf 1974385)) (lf 85771235573788))))) (node (node (node (node (node (lf 286725) (lf 1026906486007955484) (lf 286725) (lf 286725)) (node (lf 3422871587) (lf 864790088797077556) (lf 3422871587) (lf 3422871587)) (node (lf 120410282221763) (lf 1103486373316771876) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175194349) (lf 101165404782618) (lf 16175194349) (lf 16175194349))) (node (node (lf 221195) (lf 819738698689380376) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 1035927976699035702) (lf 4228259887) (lf 4228259887)) (node (lf 52232775721031) (lf 828743704423596040) (lf 52232775721031) (lf 52232775721031)) (node (lf 140203773386943) (lf 891813892698193962) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 46731190542357) (lf 8855464059666025971736) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 9371927879724791709760) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832803997) (lf 8191237149027105013768) (lf 14832803997) (lf 14832803997)) (lf 3309867)) (node (node (lf 972878684850651272) (lf 1080962874132037676) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953518256) (lf 9150593986731289870426) (lf 12953518256) (lf 12953518256)) (node (lf 16040911075) (lf 8191048004439824875540) (lf 16040911075) (lf 16040911075)) (lf 3457383))) (node (node (node (lf 1335431) (lf 136348770959404) (lf 1335431) (lf 1335431)) (node (lf 15369281669) (lf 98961818452020) (lf 15369281669) (lf 15369281669)) (node (lf 14832738501) (lf 1103503965905731626) (lf 14832738501) (lf 14832738501)) (node (lf 2023651) (lf 101166881308704) (lf 2023651) (lf 2023651))) (node (node (lf 253969) (lf 7822230218754297856024) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 9371981917422762115126) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348809) (lf 7969669054559328321544) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178761) (lf 891820490707484740) (lf 3178761) (lf 3178761))) (node (node (lf 117110136348821) (lf 9150395794262824747036) (lf 117110136348821) (lf 117110136348821)) (node (lf 136901614280857) (lf 1117009263874179144) (lf 136901614280857) (lf 136901614280857)) (node (lf 139653010940122) (lf 7231790286609372577804) (lf 139653010940122) (lf 139653010940122)) (lf 3178821)) (node (node (lf 18143888236565) (lf 123151745237036) (lf 18143888236565) (lf 18143888236565)) (node (lf 8338874188302428700867) (lf 1103489669972656136) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892581) (lf 7305703368091958116372) (lf 1892581) (lf 1892581)) (lf 3375481))) (node (node (node (lf 4630683653) (lf 105562176667712) (lf 4630683653) (lf 4630683653)) (node (lf 1368229) (lf 981883680853770292) (lf 1368229) (lf 1368229)) (node (lf 16107962572) (lf 1103500668712976446) (lf 16107962572) (lf 16107962572)) (node (lf 8523800679) (lf 999907975236206624) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433759) (lf 864774695634288664) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 123151745351738) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930389) (lf 828752500516749320) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326223) (lf 8781541999571487998020) (lf 3326223) (lf 3326223))) (node (node (lf 84023517546408279781031942) (lf 1144000075715264540) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 434205) (lf 1144037459110920264) (lf 434205) (lf 434205)) (node (lf 6913040483) (lf 882782497342226444) (lf 6913040483) (lf 6913040483)) (lf 3260747)) (node (node (lf 2214846491) (lf 116553870278700) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182341) (lf 1103464382010146836) (lf 125908377182341) (lf 125908377182341)) (node (lf 130857723248810) (lf 8191327227616722354196) (lf 130857723248810) (lf 130857723248810)) (lf 83571943604235))) (node (node (node (lf 319495) (lf 1117009264881107028) (lf 319495) (lf 319495)) (node (lf 828759099600830600) (lf 100061329965110) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1531272257522516036) (lf 5534653800828964536328) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 25233924184) (lf 855785095410728998) (lf 25233924184) (lf 25233924184))) (node (node (lf 1812111379) (lf 7822338305145354944536) (lf 1812111379) (lf 1812111379)) (node (lf 1098977826827436180) (lf 1144050653250650170) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610245066907) (lf 828759097586614280) (lf 122610245066907) (lf 122610245066907)) (lf 3326235)) (node (node (lf 48930482233365) (lf 8486457122796149047324) (lf 48930482233365) (lf 48930482233365)) (node (lf 140200686117023) (lf 9150566961834990714964) (lf 140200686117023) (lf 140200686117023)) (node (lf 195719848296484) (lf 891813890684928012) (lf 195719848296484) (lf 195719848296484)) (lf 3211615)) (node (node (lf 35736342749213) (lf 125351037157420) (lf 35736342749213) (lf 35736342749213)) (node (lf 126457193447558) (lf 1103490770423824406) (lf 126457193447558) (lf 126457193447558)) (node (lf 110621361578709332299202606) (lf 7231916392896497319958) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 1008889888475185176)))) (node (node (node (node (lf 286731) (lf 100064886702124) (lf 286731) (lf 286731)) (node (lf 15235063971) (lf 98961818337332) (lf 15235063971) (lf 15235063971)) (node (lf 981896882577490058) (lf 1103500666968145956) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1974509) (lf 7969885237237047148570) (lf 1974509) (lf 1974509))) (node (node (lf 1269899) (lf 954846689523761176) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 8265096208204882935862) (lf 7449468971) (lf 7449468971)) (node (lf 47834326425623) (lf 7969660047360073564168) (lf 47834326425623) (lf 47834326425623)) (node (lf 140203706269886) (lf 882806693846089776) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 83418980732527781374738436) (lf 819740897712635932) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416639157) (lf 954875276826345544) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701915) (lf 8781541966586139164680) (lf 69825498701915) (lf 69825498701915)) (lf 3244337)) (node (node (lf 85231410240267290920763402) (lf 100060390408236) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 9371972933313251541088) (lf 5033746499) (lf 5033746499)) (node (lf 16040911015) (lf 972858889278324756) (lf 16040911015) (lf 16040911015)) (lf 3285391))) (node (node (node (lf 1335443) (lf 1116991672695062580) (lf 1335443) (lf 1335443)) (node (lf 30239724199971) (lf 1080962874132201524) (lf 30239724199971) (lf 30239724199971)) (node (lf 15906480269) (lf 1103490772168654896) (lf 15906480269) (lf 15906480269)) (node (lf 1859763) (lf 104465953177632) (lf 1859763) (lf 1859763))) (node (node (lf 385055) (lf 8486313005409049673752) (lf 385055) (lf 385055)) (node (lf 11215908654132681342992) (lf 954868679756480570) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106505241) (lf 7969687068957837836296) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293449) (lf 909835988728627270) (lf 3293449) (lf 3293449))) (node (node (lf 7822230220957885309074) (lf 819740898920677404) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16711622809) (lf 125351037157448) (lf 16711622809) (lf 16711622809)) (node (lf 139652943790238) (lf 8191020978444014092300) (lf 139652943790238) (lf 139652943790238)) (lf 3342661)) (node (node (lf 18143888187405) (lf 136347495383084) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734412161093) (lf 1103503963624030216) (lf 46734412161093) (lf 46734412161093)) (node (lf 16712081637) (lf 999900282278887444) (lf 16712081637) (lf 16712081637)) (lf 3473785))) (node (node (node (lf 11074084997) (lf 9060401224) (lf 11074084997) (lf 11074084997)) (node (lf 1515687) (lf 1080962874132316212) (lf 1515687) (lf 1515687)) (node (lf 1728595) (lf 1103503967650562116) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 882806693040783396) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731789) (lf 1143997876692008984) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 136347495497786) (lf 12282388643) (lf 12282388643)) (node (lf 123159866671256) (lf 6494001586253917896712) (lf 123159866671256) (lf 123159866671256)) (node (lf 3277077) (lf 8191327255104513048646) (lf 3277077) (lf 3277077))) (node (node (lf 711652314142883974) (lf 9371810766343270563868) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 69823350956091) (lf 1117019159478976584) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789635) (lf 999876089398689804) (lf 15369789635) (lf 15369789635)) (lf 3457357)) (node (node (lf 2080595991) (lf 125351037042732) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276495052932) (lf 1103478675661520916) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1974509) (lf 7969687076654419230742) (lf 1974509) (lf 1974509)) (lf 9060401163))) (node (node (node (lf 1368199) (lf 1026943869403299936) (lf 1368199) (lf 1368199)) (node (lf 10994520702000933650442) (lf 864791188845625398) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 119311307530437) (lf 6493884492663606050824) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007277) (lf 972878685722574886) (lf 2007277) (lf 2007277))) (node (node (lf 3422773267) (lf 8486457120597125791768) (lf 3422773267) (lf 3422773267)) (node (lf 34638307581975) (lf 981890277923422272) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253867162) (lf 7969786148149640167432) (lf 999920078253867162) (lf 999920078253867162)) (lf 3277089)) (node (node (lf 84122774184073) (lf 1026906483659030556) (lf 84122774184073) (lf 84122774184073)) (node (lf 1144019871287656622) (lf 8855464092651374805076) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15906676933) (lf 7453376395475658784780) (lf 15906676933) (lf 15906676933)) (lf 3440993)) (node (node (lf 53330676293649) (lf 1117015860944044076) (lf 53330676293649) (lf 53330676293649)) (node (lf 40136939708425) (lf 134701180551200) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194287) (lf 891813891356016662) (lf 16175194287) (lf 16175194287)) (lf 1035911486507892760)))) (node (node (node (node (lf 548899) (lf 9060286508) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 1035926877187293236) (lf 1351717) (lf 1351717)) (node (lf 182524098150412) (lf 134702523793446) (lf 182524098150412) (lf 182524098150412)) (node (lf 974931) (lf 882795691481792544) (lf 974931) (lf 974931))) (node (node (lf 80999653353768227677749252) (lf 1026904284635430936) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 9371900852629469298742) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215151174) (lf 675614713043927048) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227907) (lf 7305793455477668479024) (lf 3227907) (lf 3227907))) (node (node (lf 117110136283283) (lf 954848888547016732) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416639129) (lf 1026932871938015304) (lf 12416639129) (lf 12416639129)) (node (lf 69825364418639) (lf 5682263784414951669772) (lf 69825364418639) (lf 69825364418639)) (lf 3359031)) (node (node (lf 120407194837147) (lf 981884780365135916) (lf 120407194837147) (lf 120407194837147)) (node (lf 13624713411) (lf 1103464381204840456) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 8191093040436098662420) (lf 131407143526567) (lf 131407143526567)) (lf 3408241))) (node (node (node (lf 1089541) (lf 9328721978) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 9371864822732938641460) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449731147) (lf 134703329247300) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 122058139484192) (lf 2007269) (lf 2007269))) (node (node (lf 1187979) (lf 7084369463003828371480) (lf 1187979) (lf 1187979)) (node (lf 16174686383) (lf 1035933474257109050) (lf 16174686383) (lf 16174686383)) (node (lf 53332287332377) (lf 101164196823048) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260685) (lf 972888582535184458) (lf 3260685) (lf 3260685))) (node (node (lf 1237015) (lf 8486322014807327686684) (lf 1237015) (lf 1237015)) (node (lf 532539) (lf 139646433149000) (lf 532539) (lf 532539)) (node (lf 1585320401457315872) (lf 7305586270103599759372) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3260743)) (node (node (lf 121506572230805) (lf 954868679756480556) (lf 121506572230805) (lf 121506572230805)) (node (lf 97926090784102505085681668) (lf 1103472078054785036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136355549855972) (lf 7969876226739257507860) (lf 136355549855972) (lf 136355549855972)) (lf 3219847))) (node (node (node (lf 13221601413) (lf 139647037456456) (lf 13221601413) (lf 13221601413)) (node (lf 1450149) (lf 9371927873127721943092) (lf 1450149) (lf 1450149)) (node (lf 14698586323) (lf 1103512763877933126) (lf 14698586323) (lf 14698586323)) (node (lf 16712130743) (lf 7969876235535350530084) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288604689) (lf 9371810764144247308312) (lf 3288604689) (lf 3288604689)) (node (lf 3557072917) (lf 119852807929914) (lf 3557072917) (lf 3557072917)) (node (lf 1794139) (lf 7453232278088559411208) (lf 1794139) (lf 1794139)) (lf 3277079)) (node (node (lf 1253401) (lf 1008892084880998428) (lf 1253401) (lf 1253401)) (node (lf 69823216705591) (lf 9150611993433217990732) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007331) (lf 7231871351402665394188) (lf 15504007331) (lf 15504007331)) (lf 3424597)) (node (node (lf 6375596055) (lf 139646433034284) (lf 6375596055) (lf 6375596055)) (node (lf 56629748359235) (lf 1103490770289606676) (lf 56629748359235) (lf 56629748359235)) (node (lf 16175177933) (lf 891795194289324054) (lf 16175177933) (lf 16175177933)) (lf 702645113813434392))) (node (node (node (lf 40133852274697) (lf 702645107706527768) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055131661) (lf 8412580088802280210486) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510599237781) (lf 7453115184498247565320) (lf 121510599237781) (lf 121510599237781)) (node (lf 2089087) (lf 7305793449980110340134) (lf 2089087) (lf 2089087))) (node (node (lf 14161191059) (lf 1008889885857857560) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 1144019866924679232) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305051) (lf 972878683709308936) (lf 15101305051) (lf 15101305051)) (lf 3211559)) (node (node (lf 119307280507017) (lf 98960878764076) (lf 119307280507017) (lf 119307280507017)) (node (lf 1144019320927797406) (lf 1026940568519524438) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 9003074083391570215076) (lf 675621310113693716) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375461)) (node (node (lf 87046201075363972919787536) (lf 819754092120686644) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1477220814650114056) (lf 134703328296992) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16040911023) (lf 7453367393773962166294) (lf 16040911023) (lf 16040911023)) (lf 1143997877296545816)))) (node (node (node (node (lf 1204357) (lf 119856096297004) (lf 1204357) (lf 1204357)) (node (lf 15369281699) (lf 864790090273521716) (lf 15369281699) (lf 15369281699)) (node (lf 13758980237) (lf 1103500667102363686) (lf 13758980237) (lf 13758980237)) (node (lf 2023669) (lf 101166210138144) (lf 2023669) (lf 2023669))) (node (node (lf 112710479093893) (lf 1143997876691894296) (lf 112710479093893) (lf 112710479093893)) (node (lf 11745452199) (lf 8412724203990356328502) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348821) (lf 828744803935240200) (lf 53332287348821) (lf 53332287348821)) (node (lf 3482023) (lf 8191327243009885143088) (lf 3482023) (lf 3482023))) (node (node (lf 99516071190661) (lf 810733700605444124) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288703129) (lf 116554004594760) (lf 106115288703129) (lf 106115288703129)) (node (lf 140202833862875) (lf 6272559594774731063308) (lf 140202833862875) (lf 140202833862875)) (lf 3244351)) (node (node (lf 981871590655615114) (lf 4832313388) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 14161600707) (lf 1103473177297993736) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 7969741118750436147220) (lf 135805189808295) (lf 135805189808295)) (lf 3359091))) (node (node (node (lf 4630585349) (lf 123154631229498) (lf 4630585349) (lf 4630585349)) (node (lf 15503646887) (lf 8486457135990288580660) (lf 15503646887) (lf 15503646887)) (node (lf 16175079629) (lf 134705074077790) (lf 16175079629) (lf 16175079629)) (node (lf 8523817079) (lf 972885277557686304) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302667) (lf 8412535036313332006936) (lf 1302667) (lf 1302667)) (node (lf 132504104607889) (lf 112155286896698) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769417) (lf 909801896485847048) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211535) (lf 7969876249829001691198) (lf 3211535) (lf 3211535))) (node (node (lf 47832447000599) (lf 85766739279900) (lf 47832447000599) (lf 47832447000599)) (node (lf 532533) (lf 1144034160575987784) (lf 532533) (lf 532533)) (node (lf 15101321433) (lf 738667307118886924) (lf 15101321433) (lf 15101321433)) (lf 3490121)) (node (node (lf 120956816408716) (lf 1080969471201902636) (lf 120956816408716) (lf 120956816408716)) (node (lf 125908377182403) (lf 1103490769752735756) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040878251) (lf 7969885233938512265236) (lf 16040878251) (lf 16040878251)) (lf 3408255))) (node (node (node (lf 7231862348606289805445) (lf 116557292945492) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416589961) (lf 9150620987438333214772) (lf 12416589961) (lf 12416589961)) (node (lf 14698569875) (lf 1103503968992739416) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 828755801064947750) (lf 2039929) (lf 2039929))) (node (node (lf 1187977) (lf 1008889885857742872) (lf 1187977) (lf 1187977)) (node (lf 101716973625493) (lf 139646433148986) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558297154224275482) (lf 7231889363602151653384) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162395)) (node (node (lf 18143619768329) (lf 1144000075715379228) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691372719) (lf 1080980466318360660) (lf 106115691372719) (lf 106115691372719)) (node (lf 55531981545509) (lf 828755799320117260) (lf 55531981545509) (lf 55531981545509)) (lf 3424599)) (node (node (lf 14966579355) (lf 1008922871206674476) (lf 14966579355) (lf 14966579355)) (node (lf 98530627489893313900199942) (lf 1103473178237517846) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129856897103) (lf 828753600967917590) (lf 62129856897103) (lf 62129856897103)) (lf 83571943997464))) (node (node (node (lf 9740205143287027277830) (lf 8486204919017992585240) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3288702989) (lf 954863182198407222) (lf 3288702989) (lf 3288702989)) (node (lf 9003002018649834406036) (lf 5534689829625983565832) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1720444884563509310) (lf 7969885243834116915238) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12013756563) (lf 1143997876692238360) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669463) (lf 9371900858127027437632) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305045) (lf 7305766411889671651336) (lf 15101305045) (lf 15101305045)) (lf 3326247)) (node (node (lf 828746454143238280) (lf 981883680853491756) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115624272048) (lf 1117018059967332438) (lf 106115624272048) (lf 106115624272048)) (node (lf 65427854647335) (lf 7969669061156398088212) (lf 65427854647335) (lf 65427854647335)) (lf 3506533)) (node (node (lf 2885984291) (lf 8412535051706494795828) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 134706147213344) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 24696987758) (lf 7969885235038023893014) (lf 24696987758) (lf 24696987758)) (lf 85771235688476))))) (node (node (node (node (node (lf 548869) (lf 1116978478555529244) (lf 548869) (lf 548869)) (node (lf 6644097059) (lf 98960878813236) (lf 6644097059) (lf 6644097059)) (node (lf 13758980291) (lf 1103489671851704356) (lf 13758980291) (lf 13758980291)) (node (lf 1974511) (lf 891797393312579610) (lf 1974511) (lf 1974511))) (node (node (lf 352267) (lf 83566776385560) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 1116992771199664182) (lf 7449485359) (lf 7449485359)) (node (lf 52232775720983) (lf 7231790284410349322248) (lf 52232775720983) (lf 52232775720983)) (node (lf 140204243271902) (lf 7305793452179133595690) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 46732801155093) (lf 9371972893730832941080) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076626847213796245654) (lf 9371972915721065496640) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832738461) (lf 8781532959386884407304) (lf 14832738461) (lf 14832738461)) (lf 3326251)) (node (node (lf 1269787) (lf 1116991671687872556) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 9371972930014716657754) (lf 1597507) (lf 1597507)) (node (lf 15504007367) (lf 101165002129428) (lf 15504007367) (lf 15504007367)) (lf 3162479))) (node (node (node (lf 1597575) (lf 98959939239947) (lf 1597575) (lf 1597575)) (node (lf 125906229436549) (lf 981883680853655604) (lf 125906229436549) (lf 125906229436549)) (node (lf 15906480325) (lf 134702523875376) (lf 15906480325) (lf 15906480325)) (node (lf 2023635) (lf 882802288551657504) (lf 2023635) (lf 2023635))) (node (node (lf 385041) (lf 810731501582188568) (lf 385041) (lf 385041)) (node (lf 16040583343) (lf 9372062982216054931510) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769431) (lf 8191029983444245594120) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211529) (lf 972885284000301124) (lf 3211529) (lf 3211529))) (node (node (lf 117110136283269) (lf 9371756723147742019612) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526425) (lf 1144030862041055304) (lf 12953526425) (lf 12953526425)) (node (lf 123160269373598) (lf 7305577262904345001996) (lf 123160269373598) (lf 123160269373598)) (lf 3195205)) (node (node (lf 18143888236557) (lf 125351036928044) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 1103490769484300296) (lf 1613893) (lf 1613893)) (node (lf 16712081639) (lf 882806691967041556) (lf 16712081639) (lf 16712081639)) (lf 3408249))) (node (node (node (lf 4630814725) (lf 1116998269764829248) (lf 4630814725) (lf 4630814725)) (node (lf 12416589991) (lf 1008905279020646452) (lf 12416589991) (lf 12416589991)) (node (lf 15034056848) (lf 1103490773510832196) (lf 15034056848) (lf 15034056848)) (node (lf 8523800663) (lf 828753601907441700) (lf 8523800663) (lf 8523800663))) (node (node (lf 783713206245867654) (lf 83567716024344) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 12282405043) (lf 125351037042746) (lf 12282405043) (lf 12282405043)) (node (lf 123709622493337) (lf 7231862342004387381256) (lf 123709622493337) (lf 123709622493337)) (node (lf 3178773) (lf 8191327254005001420868) (lf 3178773) (lf 3178773))) (node (node (lf 100615582834835) (lf 864776895194464284) (lf 100615582834835) (lf 100615582834835)) (node (lf 368669) (lf 1080989262411497544) (lf 368669) (lf 368669)) (node (lf 6778806339) (lf 891789696731185164) (lf 6778806339) (lf 6778806339)) (lf 3293515)) (node (node (lf 2214846487) (lf 5771952172) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276964839618) (lf 134700106776596) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 130857723052202) (lf 828747003898052630) (lf 130857723052202) (lf 130857723052202)) (lf 85771235328007))) (node (node (node (lf 581639) (lf 123154362794070) (lf 581639) (lf 581639)) (node (lf 32438747504683) (lf 1026920777309962294) (lf 32438747504683) (lf 32438747504683)) (node (lf 1531272257522515988) (lf 5682227753418909384712) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130777) (lf 882806693175001126) (lf 16712130777) (lf 16712130777))) (node (node (lf 1812127763) (lf 954846689658306584) (lf 1812127763) (lf 1812127763)) (node (lf 1098979476296204436) (lf 918839882200711232) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122610245001371) (lf 7231916385199915925512) (lf 122610245001371) (lf 122610245001371)) (lf 3178785)) (node (node (lf 48929945329673) (lf 8855392004271011168284) (lf 48929945329673) (lf 48929945329673)) (node (lf 140200551833775) (lf 9371927890719907987540) (lf 140200551833775) (lf 140200551833775)) (node (lf 15369789637) (lf 7969849200743446724620) (lf 15369789637) (lf 15369789637)) (lf 3318163)) (node (node (lf 35736342732817) (lf 131948912230444) (lf 35736342732817) (lf 35736342732817)) (node (lf 15436669062) (lf 1103500666028621846) (lf 15436669062) (lf 15436669062)) (node (lf 13503584176538181550126) (lf 7969786155846221561878) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1026904286984699928)))) (node (node (node (node (lf 548875) (lf 9060171820) (lf 548875) (lf 548875)) (node (lf 11476983971) (lf 981883680853540916) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 1103503965503078436) (lf 1679437) (lf 1679437)) (node (lf 16175177905) (lf 747687700647411744) (lf 16175177905) (lf 16175177905))) (node (node (lf 1400971) (lf 83568655433752) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 8486457137089800208438) (lf 4228243495) (lf 4228243495)) (node (lf 65427317907527) (lf 8191020976244990836744) (lf 65427317907527) (lf 65427317907527)) (node (lf 3162371) (lf 891813893100847152) (lf 3162371) (lf 3162371))) (node (node (lf 99516071190675) (lf 85765799641116) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107974297) (lf 112155958018120) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825498701911) (lf 8191327221019652587528) (lf 69825498701911) (lf 69825498701911)) (lf 3260721)) (node (node (lf 85232590831888008332066826) (lf 918834384642424876) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5570617411) (lf 9372063005305799114848) (lf 5570617411) (lf 5570617411)) (node (lf 16577781959) (lf 999880487445200916) (lf 16577781959) (lf 16577781959)) (lf 3309935))) (node (node (node (lf 1597587) (lf 100064886734902) (lf 1597587) (lf 1597587)) (node (lf 56628540137507) (lf 1116991671688036404) (lf 56628540137507) (lf 56628540137507)) (node (lf 8707854107422429315212) (lf 1103500667773452336) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1728691) (lf 107764488110112) (lf 1728691) (lf 1728691))) (node (node (lf 647199) (lf 8855247886883911794712) (lf 647199) (lf 647199)) (node (lf 11216124826914795126800) (lf 105558888153146) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426882073) (lf 738665108095631368) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178765) (lf 972886383511928902) (lf 3178765) (lf 3178765))) (node (node (lf 7822230218758660702340) (lf 7822239228152575868956) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9150449853405433594008) (lf 126450683002952) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1843297) (lf 8781316788803793485836) (lf 1843297) (lf 1843297)) (lf 3162439)) (node (node (lf 2214830101) (lf 139646432919596) (lf 2214830101) (lf 2214830101)) (node (lf 55530505183301) (lf 1103512759717183496) (lf 55530505183301) (lf 55530505183301)) (node (lf 1974501) (lf 7969849205141493235732) (lf 1974501) (lf 1974501)) (lf 3506553))) (node (node (node (lf 13221568645) (lf 123154362794056) (lf 13221568645) (lf 13221568645)) (node (lf 1368201) (lf 1144013269855027252) (lf 1368201) (lf 1368201)) (node (lf 5839167571) (lf 1103512763743715396) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 891813892295540772) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473613) (lf 864774696171208728) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 139646433034298) (lf 12282388627) (lf 12282388627)) (node (lf 136354006204568) (lf 828753600028393480) (lf 136354006204568) (lf 136354006204568)) (node (lf 3162391) (lf 8781623065464292442182) (lf 3162391) (lf 3162391))) (node (node (lf 819738705199775878) (lf 918820090991411228) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 35738356211759) (lf 1117024657037197384) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369789603) (lf 6125057699778824273932) (lf 15369789603) (lf 15369789603)) (lf 3490125)) (node (node (lf 4228112411) (lf 126450682888236) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276964839556) (lf 134702523645972) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1941733) (lf 738672804677025814) (lf 1941733) (lf 1941733)) (lf 123154362793995))) (node (node (node (lf 1630343) (lf 1035951068658057312) (lf 1630343) (lf 1630343)) (node (lf 95668988559498) (lf 7527136373262611120182) (lf 95668988559498) (lf 95668988559498)) (node (lf 119311307530389) (lf 828739306377019400) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007261) (lf 999900283486847014) (lf 2007261) (lf 2007261))) (node (node (lf 10134659219) (lf 8855392002071987912728) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 1026926274868215872) (lf 65424633159703) (lf 65424633159703)) (node (lf 999920078253801626) (lf 855785093397463048) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195173)) (node (node (lf 101715094462613) (lf 819754091852234796) (lf 101715094462613) (lf 101715094462613)) (node (lf 1144019871287656606) (lf 9150611997831264501844) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15906676901) (lf 7969885229540465754124) (lf 15906676901) (lf 15906676901)) (lf 3473761)) (node (node (lf 87045020344130017658339344) (lf 1035953265466703916) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 48933166964745) (lf 134701314785312) (lf 48933166964745) (lf 48933166964745)) (node (lf 140203907735783) (lf 972878684648833046) (lf 140203907735783) (lf 140203907735783)) (lf 1080947482513244184)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116553870049287) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 1080962874132086836) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980293) (lf 1103486373450989606) (lf 13758980293) (lf 13758980293)) (node (lf 811091) (lf 891802890870751264) (lf 811091) (lf 811091))) (node (node (lf 81000833945388945089052676) (lf 1035911484024389656) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 1026920777310191670) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151126) (lf 6051207670890045292552) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260675) (lf 7969876242132420296752) (lf 3260675) (lf 3260675))) (node (node (lf 86321931657349) (lf 810733698726395932) (lf 86321931657349) (lf 86321931657349)) (node (lf 16711622839) (lf 1035940071326974024) (lf 16711622839) (lf 16711622839)) (node (lf 105784551419033653416149022) (lf 666609712812425228) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522871)) (node (node (lf 120407060603027) (lf 1026920777309929516) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161584323) (lf 1103466580228128776) (lf 14161584323) (lf 14161584323)) (node (lf 127008828350631) (lf 828753600833699860) (lf 127008828350631) (lf 127008828350631)) (lf 3441009))) (node (node (node (lf 872488965) (lf 116557561364538) (lf 872488965) (lf 872488965)) (node (lf 10847144912193109417990) (lf 954862082821095476) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6375989319) (lf 134703463465030) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 972881979022753824) (lf 2007253) (lf 2007253))) (node (node (lf 1187975) (lf 819738699897421848) (lf 1187975) (lf 1187975)) (node (lf 132504104607919) (lf 1080969471201902650) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526426865737) (lf 855758700152094728) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293453) (lf 999917876880851032) (lf 3293453) (lf 3293453))) (node (node (lf 30238247673875) (lf 8855256896282189807644) (lf 30238247673875) (lf 30238247673875)) (node (lf 483381) (lf 1008926169741606984) (lf 483381) (lf 483381)) (node (lf 1585320401457315872) (lf 7969669056758351577100) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3293511)) (node (node (lf 121506572181645) (lf 1008911876090232876) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681079912863791333380) (lf 134702523580428) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040960203) (lf 8191237155624174780436) (lf 16040960203) (lf 16040960203)) (lf 3416479))) (node (node (node (lf 11074183301) (lf 954875280248963148) (lf 11074183301) (lf 11074183301)) (node (lf 12416491657) (lf 9150593965840568942644) (lf 12416491657) (lf 12416491657)) (node (lf 14295916739) (lf 1103500669518282826) (lf 14295916739) (lf 14295916739)) (node (lf 17114783975) (lf 7969885242734605287460) (lf 17114783975) (lf 17114783975))) (node (node (lf 9731940489) (lf 918817891968155672) (lf 9731940489) (lf 9731940489)) (node (lf 1387137825643986964) (lf 125351037157434) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232909905995) (lf 7969741112153366380552) (lf 52232909905995) (lf 52232909905995)) (lf 3293463)) (node (node (lf 18143619768341) (lf 1026906483658915868) (lf 18143619768341) (lf 18143619768341)) (node (lf 96111964126363120197550110) (lf 981901273039814740) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1859779) (lf 7305658327697637818380) (lf 1859779) (lf 1859779)) (lf 3473749)) (node (node (lf 6375858207) (lf 112155958018092) (lf 6375858207) (lf 6375858207)) (node (lf 47834058006599) (lf 1103503964429336596) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676941) (lf 972859988789952534) (lf 15906676941) (lf 15906676941)) (lf 83572212203544))) (node (node (node (lf 9739988966106397196292) (lf 702645109585575960) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 24741897609229) (lf 8486367065097252634678) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307415701) (lf 7969624018563054534664) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826438225983) (lf 7969876236634862157862) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10403111059) (lf 1026904284635775000) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091751) (lf 954868679890862144) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853205) (lf 999900281473581064) (lf 14832853205) (lf 14832853205)) (lf 3227943)) (node (node (lf 119309428007063) (lf 918833285130780716) (lf 119309428007063) (lf 119309428007063)) (node (lf 1581121) (lf 1117012562409111638) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 828744804740546580) (lf 1892455) (lf 1892455)) (lf 3391845)) (node (node (lf 87046201075363972785569808) (lf 819754093060210740) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1477229061188665352) (lf 134703462531104) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 17114718383) (lf 7969876227838769135638) (lf 17114718383) (lf 17114718383)) (lf 1143997877564981272)))) (node (node (node (node (lf 1335429) (lf 123154631229484) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 9150449850652492824628) (lf 125906229436579) (lf 125906229436579)) (node (lf 112713566560397) (lf 1103503965637296166) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 882796790993436704) (lf 2007267) (lf 2007267))) (node (node (lf 702640716170477700) (lf 810731499703140376) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12819226795) (lf 9150593966940080570422) (lf 12819226795) (lf 12819226795)) (node (lf 48934106603593) (lf 7231799291609604079624) (lf 48934106603593) (lf 48934106603593)) (node (lf 3514795) (lf 8781623053369664536624) (lf 3514795) (lf 3514795))) (node (node (lf 117110136316053) (lf 8412526031313100505116) (lf 117110136316053) (lf 117110136316053)) (node (lf 136902151184565) (lf 981901273039798344) (lf 136902151184565) (lf 136902151184565)) (node (lf 123710025195679) (lf 6493920523659648335884) (lf 123710025195679) (lf 123710025195679)) (lf 3277119)) (node (node (lf 981870491076804746) (lf 112155286781996) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15235342531) (lf 1103478674856214536) (lf 15235342531) (lf 15235342531)) (node (lf 9076870067985174806694) (lf 8781397857995132813332) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391859))) (node (node (node (lf 1409392645) (lf 126450682773515) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 8855392017465150701620) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101173905) (lf 134706147819630) (lf 15101173905) (lf 15101173905)) (node (lf 8121147495) (lf 999906875724562464) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433739) (lf 8486322012608304431128) (lf 1433739) (lf 1433739)) (node (lf 1080969475564880016) (lf 116553870278714) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 53332287234073) (lf 972852292208558088) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244303) (lf 7969885257028256448574) (lf 3244303) (lf 3244303))) (node (node (lf 47832447049751) (lf 954848888547131420) (lf 47832447049751) (lf 47832447049751)) (node (lf 532525) (lf 1026943867054456904) (lf 532525) (lf 532525)) (node (lf 15101305049) (lf 747674506507845644) (lf 15101305049) (lf 15101305049)) (lf 3162443)) (node (node (lf 990878240020267148) (lf 1116998268757737516) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377247941) (lf 1103500665357533196) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040681643) (lf 8191246162823429537812) (lf 16040681643) (lf 16040681643)) (lf 3441023))) (node (node (node (lf 1105927) (lf 1008922873824018516) (lf 1105927) (lf 1105927)) (node (lf 1515697) (lf 9371981916323250487348) (lf 1515697) (lf 1515697)) (node (lf 981901281160872082) (lf 1103512765085892696) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 206716307161176) (lf 828759099599880230) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1450129) (lf 1026904284635660312) (lf 1450129) (lf 1450129)) (node (lf 1098979476296319140) (lf 1144039658134208570) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610379350219) (lf 7305676339897124077576) (lf 122610379350219) (lf 122610379350219)) (lf 3195163)) (node (node (lf 48930482233367) (lf 7822338307344378200092) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691372703) (lf 1117009263874195540) (lf 106115691372703) (lf 106115691372703)) (node (lf 195719848542276) (lf 7231916387398939181068) (lf 195719848542276) (lf 195719848542276)) (lf 3490135)) (node (node (lf 12819095703) (lf 1080980466318344236) (lf 12819095703) (lf 12819095703)) (node (lf 98531217785703672605851654) (lf 1103478675795738646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856897071) (lf 7231871356900223533078) (lf 62129856897071) (lf 62129856897071)) (lf 954846692946640920))) (node (node (node (lf 10268844169) (lf 8855139800492854706200) (lf 10268844169) (lf 10268844169)) (node (lf 1433647) (lf 100061330079798) (lf 1433647) (lf 1433647)) (node (lf 9002984002601856041108) (lf 666607513789169672) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140204310388959) (lf 8191327237512327004198) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14161240211) (lf 8412697165899917639704) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 1080969471202082880) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305037) (lf 7969849198544423469064) (lf 15101305037) (lf 15101305037)) (lf 3162411)) (node (node (lf 972861642219094152) (lf 1008905279020367916) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115624272048) (lf 1144039658134208598) (lf 106115624272048) (lf 106115624272048)) (node (lf 13208400242012121219142) (lf 8191029990041315360788) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359079)) (node (node (lf 3422855203) (lf 8486322028001467220020) (lf 3422855203) (lf 3422855203)) (node (lf 12175202411205714526218) (lf 1103473179177041956) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 202317723713584) (lf 8191246163922941165590) (lf 202317723713584) (lf 202317723713584)) (lf 954848891969896476))))))
set_option maxRecDepth 524288 in
private def p27696 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5a349c693002d1a3e34780169f4303440308fa09e7b019479e4f5b81ce018c7ad4feb838a3faa784c08f1e113e8e06e844a8147022c05142e38c720b8a172c63905c908fe036823e84df023c1374ee3811e3b8a23ec63708f9052e035814a82a701ac0a940a18116028204fc08b013d0536035814c8aeb18d42ba44838c6e120a23fc63708fd11ee31b847a890318dc24042e18c720b82173c63905cd0b7e31c82de8cd718cc3354ed9811a3b620cdc08d033506660468198833f02340cf43e780de0f9a0b7c16f1f453fde1cd83e29dab01b476a4ff5854e031a7f9c5d70ce53fc60b78fe69fdf05a40f84fed82aa3f9a7d0cfa100ed3fae04280e5034a06327f4c55700653f9e077814f80d6053a7f2c42908913e1e0698f8682a301ac0a8470b850a03541bc82ac8e031c2c3804f2f809201a4797471f8ae20f2a1f2c023005e0f92288c5130a221c7c1ad43e980de0fa27f1c66909a13f862f5868c8e431d9c39047498e461d2236ec7b30db93f7e04180cf04f6010404a4fdd81c6055c0a04fdb811a07747e44fd9805e00741e64f959f2a09b279dc04f1dd51b0613d80cf1e7508d60328234810301a404040b38d8202ca7b0cf61013124a6494835312753f5e15980c68d9b1e343664fd586f207ba7e9c0871f153f4639786a49f7301b47dc4fcf881e11227e6c57f0f031bec3c04fcb871a100a7e4c0df018d3d967b280b29e7b0a2479e4fc781be1cca7b3c7310e831ed43a04733811e0a5406346bf81663d9c0a146bb81661aec35f87b30f461a943998079000e0f727e2c06d052e031a7e1c219067a0ab27e0c2ed1ea13efe1768f8a9f7b03240634fbb806e02627dcc59107cd1b1636280b29f6f01840ae81429f6b0d2c0f74fb38d7602ca79fc2bb07052c1633b837909b22c123cfcf3f04691c7e38f80b28df71edc3cf861a8d6f1adc37d4faf80c23eba7d8c6a90e1901f6030807c9f5f00ec03b4fad82ba03441418f509f5701847ae4f6f86f20ac27a8c0611ede1d9c37d8233002200147a84f6f80c21ab436b8f6e9ecb3d9411b471f8d821e3438f4fa985323c8a7abc01701663d5c3494fa781de3e9603581e102991ca63d187289f4703bc7cb47398e461ce27b0cf6101651af635e80b29f433e440f74f9f8d521aca7cec4530a1613727cdc50b171909a604382688e331edc38c47058e0a1ade3b386b68d3f1a7c3ac47638f6e1d8a3d4c7ab0f511b0e36180b29f331d7c3b987c28ea71edc3a9424184820c0a33ec6470a1e19f2791c1db06e91ee63dd87b91e451b2636487b50d4d1a6e06b869a9e6b02e405e8f349f2f01ac0ef82f902953e560598f570e011bfe3d986fe9f27080c2bd82388def1e8c37b4f918dd61aa63d186a89f1f06940f74f8780ca3e1a7c6c15d03dd3e2e03180b31ece05127c4c7010e160aba7c3c03900ed1ac63da86b09e8b186c7a287749eeb021c03282031eea09ac37a8f858f6a1c027b2cf650ded3e0e0328f749f0307140d380b3012e3d8635d87b30d5d1bce067827b055d1a6e0458049013d1a6639c80b30d361b12348c6f30df61a4434c86a50e6e3d827bfc1df00d6031a7bec6bf01653d867b0807a9ef702cc1ef86bf1ef31e8c3994f778df61d9c39b4f75840608d27b9c38d09220f827b8c0c7005205327b7c077000605027b6c095055a3dae358870b8f6a1c2a7b4c091018d3d8e7b180b28da71e8c3694f678da63d963d186be9ec71b0477a81408e231a643884f61800e0f7a367c7b30d9d3d7e031803b01a205747aec0771e7302cc79c86a48dc71e343714f4d9e9a1bca7adc1cd02813d663d986f28dbf1ed436f472f8f661cba7abc7b50d793d5637381f0833b02340ce4f5386ea0a641c246d58daa1e3437c4f51828201dc7a7c6cf1e9b1ecc3524f4b8dd23d263da86c89e8f09241c24f458f761e727a1c31107093d0634c86fa9e7f1bec05986990d85068604681a09e7b080c11941a181ee068279dc2ad01661c2479cc7b30d753cde12a83849e6b014404f4f3381723cc605d83748f331f042ff869d8d3a1e62797c0d701011a8e31e86a30cf53cb604681a09dbb18f476e436f8c7a19821b6c36f018a0db2795c5ef0d111c5e25e8f048d431a8438b4f2988ce3c9e3ac86630d3f1a7c3d74f199e321a8e35187b89e4b18fc32f4f238c7a19f2389c7b70e253c7e31c8f1e8d471a8c3d286629e43192c1ed84949e3f0b1c17049b993720cd44d343138caa18cc189866a9e3b18f43314f1b841600ca78cc6490cf91c563dd87149e2f13e43394f15827a0bca789c633065219aa3aac7ab0ea93c4632886888ec31eec3b0475b892a1d4415ec7bb0eb50ade1c182bd056e031a787c507013606f2786c13d092d3c2e30f8ee49e130a7c1374f078cf217f43dc87bb0f253c1632f8f038a663c063d487ab0ed93bfe24f8efd889e119277dc01d005e0f226b5cd6b04f63a5a77cc39b08193bde05c85269deb1e3436a45878b0e163c318420b8416083431843e380de0f8a779c6330ca219aa778c6510cae16d2206c09108193bbe29d86729dd302441ca8ee89ddb01bc1c983e49dd701a406e80809dd3105c2064ee78c423b9628386729dc7083c1374ee18f4e1dde3db87769dbf13fc3394edd8cc219ec3d28edb8f761ee276cc0ff03353b5e22b845900653b56107829d047d3b4e285845309b5) (q (ReplayFast.packedGroup 6 0x77c0dd81b902fa141c87bc04901453ea6878832b0cce18a48728a0d1f5243dc48b834712e143de2878381069219f43e1877121ed3ea6314866721ca43c419586550ca225c41a3891707020e147d481baa1e3199c31490e521e20cfc19e8970a1ef1414505849d0a6543c6314866721ca28141a1899aa1cb0c941704755a1e2143c3a88edb0cf1199e87287550cce43dc502833f12e143de3aa866706860cf44cd50f594360d0c4d750ef94220d0c4d2466786560e0432a8651070a0a641ba81df0cce09840c14755a1ca0cec19b83390eaa046c4854755a1ca0ce419b833b12164394877832b06720cdc08086550ca20e041c2834905320dd40f190e912fe25ec4bc875513111e663cc867aa1df0ce419b833512e5439631490e521de244687a833506760ce448850f5a1ea24ec19f890ea1eb0d041a3899a927f24fc1a08aaca1e715142b050f1889e127423350ef8c520c9479b82dea1db1dfc3ba4755889e1d523dec7bd0a8a1ddc2b050eb8ee21f0a3aac49d0cfa119c3aa87bea1d31324873c5010a81439619290e382320b82099c4fd08f504b6099801d025943861a48380a1831d8c86050df88aa11ea86ec4c521a9436e195866aa1b30e6c1f443cf870a413c1c043c7878e00841e750d781b6028a86ac4f708aa11f2869c7530eee157c30b8464a1a3115424050cf863a0b9a866c2bb06f9432e1df8574a19318e433950c78f2a17f2862c54b0b85430e27c840909d543063b58532a17f3c0433150bd85760e1285dc7a70cc53fce31a8ff2a1731dac3b687530f52119c30a8662a16f048c240454d8a9e153401950b588aa13aa859c5f1215142c609282e4a15f088c16f50ad883619ca41fc327070920864108339107d42ae3d48662a153110c0634f23853e3c8a39bc0650e6e3de47a090a79efa42960068234a147022421a87869e1f141c78780c72143022c0de478189f213c22c0c7810b010d6e198835aa13f0f7c84ecfd100f5426e0d68094a13315442e14357850a0de4361872106ad425e28081c0a12b00f41f683df21273f4403c4e959d2e3a6c1f88e949d2f0fb41f78e96a1230124050508f811a14740638023033542360ec80f70331422e2728ed8a07b025481e81f0a11303f40cc508786f207247d05085862a054a841c1d305da050281cc5cf207106760cc819d01fe13aa7c4c27103fa3e22840c1df029941fe29f86729fd3182c22545598ab23fa22ccc4d50a4d164e2c985990c6141f6281907b8c6e19ca83cc5050ce53eb60d38faca0ef0a6415f50758cb21a1a839c39f073a18c27cac08705160cc47ca50719e9a08d2837c50b03e141b60bb8fa4a0d707ec7d78f4d046541a616382dea0cf069c0f750659f3e025a831c5d10b9141862fd85e29eab1b3c7aa505f8b9a41762f585c6a0b710ac33950598c1e19ca82bc0cb006e01da82ac28d1ef9414e0f1836aa0a31754339504f8532078c7e4504d83c63fd2825c12b026603cc16f504987120f72823c0ef02a541160ef806b1fe9410e0a69041805e0f8a81fc1f1012e40f635886e8a0770c0417f8630a073152c2e450378d961aca81ac1df206703bc0a65031a052112a817cf9103e140b6342901a9f5b09dc7d64f938d521b2c3698f9300f11c1606a81ad007e1c12815c50308f91c1613a8704802f050c77a8016a0531834339502781b606dc21580a0a04b0e4c1f1502380620f2a810c6330ce5407e2488144a03b1e1c7aa501b854e17e280cc3a90219405e231810ca02b078c2935007a00e0daa809c68506e9404617c900f83be0542806c5030ce5402e31c8633065d01360268080a0131a141b85007854e1a1a802c42d0145400e077814a9f130a047c4826aa00317443394fff8d0a0a9c1b94ffd805a03e417082288ebf15c41e6461b8ebe186a7fdc0e7038a1acc35a86d30dda05040f782e91ff30ddc1b54fdd800a3f2e35480769f77036c21480a29f6f15c47d9c39307993eb602081fd0e0b0254382826a9f27043424f81429f033d3c03b439787320e5c3184f758a0a06f27b6c0cf008209ec7b64f73866e042a7b7c6f704653db60418f6c8d83020c3604f6181063d823cfc0650f3d3d960328f649ebf03347c047bb80960202348c0670d211ede0e38f5e8f6b0a147b747b381123f2a3d5c0671f251e8e2198f728f43071c7ee479d80de3f223cdc1c71f6d1e460e38fac8f1f020c7dd478d85123dd203dc06100f501de030807680f3018403c418d810a0632119c06504650266041809884d7021c135418f810a063a0c9c08503250f7e03383de812b020c04a43ff81120ffa1eec06707b90f8603383e0832302140c8423980ca08e211bc065046d051603181448287018c0a1414180c605021fec08907f910060448400812f020c04b426d810e09b2201c08908051e0e3d587828ebb1eac3ae46db8f561b6a3bcc7ab0ef11d2e3db874a8d2b1e8c34a46f18f461bc2365c7a30d951e1e3d98fb28d1f1ecc34747738f661e1a39fc7b30e7d1dc63b987708ebf1dcc3af47598ee61d623a7c7730e9d1cf63b9873c8f0b1e6c3c2474d8f361d3239dc79b0e751dee3cd877a8d2f1eec34b477f8f761dfa391c7230f211da639187688e5b1c8c39647678ece1e3a376c78d0dd91a4e3da86928e4f1ed439346ef8f6a1bba30dc7a10c351a5e3ce861a802f1a5c00b46958d2a) (ReplayFast.packedGroup 6 0x6b40d28d3aa34f01bc0358dd502b2362a8d2c4f91ee5468e31e8678a34310242e1519f897a1294435519da2c213428cdc4550a4d46660fd9158a32f4584265519582f613428c9c38d07f946462bd85e49ee703040118ee503351d8622884650ea21d8426e81a51ee63faa8bfc027003216bc1e6513b80da01a466b805f1a2245fc148913aa31f13dc339518da31a31a40d58ca8a31b06b40d28c66a317009c00c85d50ada0f2a8c4c7710a6940de04b903702191826148828319f218246725187a1de01e284fc015000a427a8c2c03d00f2460e1db87270d4d46062a2855ea2eb13e4864509580d601a48ba4f578b6621a209bc139026e3d5a118cfaf0d4a08c43c3484f87124252426c84f093a12c4426484f909e127c433517f80de01a4688857b1a111f763ee917f10ce12fc426517f895212b442747dd8fca1f7425287e0a2fb01bc03580691a1e329c2448d0aa2f702dc225517999ea057c64e51759aee45d4642806b00d245de0ab8c9ca2eb01ac6bb917380d232d26bbd17302ba058c6bb51739b0e05646e8517184721b540a24f17816e111c8a18f16a2df11d4339516d816e111c8069143816e450a8b5c15902ba363a8b4c5d52019459e27d86728fb30bb43ec516580de01ac0348ded19e6057471851638fd61f741ed87e0a2c302dc8afc5b30895186e325861b1e41457605b914489c7009c20c84e30819456e1418736a2b30a0c3cf46918d2208d28abc1d902ea05328aac38907d60f728a9c1fb22a30a4411a514f8042009c01580311dae11fa8a6c3950819452e32c8688a2830a1c0678f7ca2571394796474787fe178c3b38746a0e3073407381449ee302dc05a839500b200ca755c4e71df135ce144823895ff01641e54adb837a425c54cc0f11e59258e320864312c62bfc19a8ada92c72a64475c36111570c441c04841908222ac43d810712c522ae081810911d52106455891f020a28ea41ec027003210f41e5483b80d63dc241cc7a70eee157a41bc5ef106b195c343482f88fa120c22b83ca904b195418b866a861f0c3c78f481b8cb20d843454819875e157a406c1bd0376014405147fb8a8a157c209874f8e9e1df23edc2cb022a0b92300c60106fd1f5e7558cf907da3aca3cbcccf1cce0fb473447798ef21e5a0c4c1890fae210441786430cc2204c1a387fb225a20f43d78771106a20343ed8838901b44b4299883c8ff341c403d47d783121f5c2d980b508951f6e284850b228e20ea3ebc82f2256022c014801b011a44b43fd88390fae13142648837025635cc3ed47d7a27e1fe20c4d13f225620348a0912d03120ce440d87d70ff3209433547d78ff2022c014801b011a1314264812b10321f5c6b9c105027a35ca412c0bf0122023c31286530ca220720c4c189104945060c4914110493cae32b8f2a9abb09ec6ae51478122023427d84eea283450405e91490ca2452c29391470d0d452e045808d09f606f28a4d13f017e02f41ba8380a28f02d48a2c6070895450e306844aa2830ce48a0480d867220320c4c339031144de048808f2072022c015801b0ba2451282ec5cd20b944ce3ac84649b8f174c339481d8b92172c2e685f8831320340c48819103a45026c0cd871b02069c690481f89ea44da40ec643225a207c25986630f4e1d4c8a14189901a44fc8959149229644cc40e808d0fae451c3fc81891b8e04f440d5147811602340df8125228d452e8a4808b011a0cec3fc811b037d4526282914186761fe289fd13f22820c6c8a3c337101545161e6842ea287022c04681bd037213ec080913510394506409913f86720c6c1a18828a27b10d489dc5e50ece1b0a89cc3551db944de048808d0a3a13ba89ac45108cd44ce048808d09ee44ca6b9cd731a26069c6ba4f158c9e3c52412c339104944ce22a84f0a26319c40de45858b0a18c282ec091011e41723d8c6430f611a8635082f28f630bcc33186a18d421ec2897c03700f23e7c3c7512d8116023428081bca25700a405e81528c030aa43004835897a20d234cc69907b944a602a80a2a24f084410986309ecf10c41c683e11ece100a892c06503f61a3a891c435071a15ec1f0512181ce1afa88fc08908661e1a88ec28f03ae3df288dc0cf01aa31a288cc1fb0431445e02880d8a22b076c0cc467b8c8a19ea889c6110891444614a910f841209ba3dcc7b90f49216e579833f13a521462b28ee10cc1212642888490762216a428c3b3075a2142886c5ff22171a743d65093a1260f726cfc283050e367a884c4d907f9441e02b812ea20b1b8c35a8096a2073f2c35951019f3e025280bc045202d43fe047829f018d43f677c90fb8ba21712364c3f108c61b2403c50f981c6039c68a46c98d920432878c0fd1e5943be34986a68d7f018c35f50e580b600ca380c5530cb618c2134c281055a1c041344fa9850207f4138826a855f3dac1574f1983b203dc0a94a1b83b60a7c1b540d981b2028a407c3551e31199e32886550cce18a4872880f066a0cdc19c897306720cdc19d832b21f2242a407c65114360d0c4078fa9135d286e32886550cce43c4877862921ca286c7d48a10a1df0cac264818107020e140ef90e985320dd2407d0f10c52199c8728343068a0cac407881321de243c1e790e89f5343c419586670caa19447d483450686243c87cc381070a0a641ba80b903b6))) (q (q (ReplayFast.packedGroup 6 0x1f843e287f31bf23aa473c83db07ae1904246865f0f4a081410382831917097c74c486d816e21b46268c83a0523206339886f8ba21122436c02700320f347f983c890bf40bc7d74847804e008c00c8155108e11dc1e683c90256216631a85d71dc9211e035853d1bf2057471f482b8a7a3aa2236c46d01d620ac437882d8b5245ea415c3db10cd1e2e1f680b700da39dc8dd878b089511b6075916110e202dc037882b08da217c25b91971d820ec4416886c88db0bbc23684750c6e03ac423886d1b8e45ea423c0b70896458424d88710b5221bc31f85450cbe1e9c3bb881920a22162236c82b018202dc037846d1d9a111c281919b08f520ae013801910560f3405b882d8b5e112a415c38f084a02dc22588038c6e40a2236c0eb22c221c417784c30fca046c08f8803068a20aa1c7c0b7088d0bbe034806f05de32245ea8dbf00d635ec05b846d0a7a14ec6de817f02c20fc46d887e10956127c3f987df21ba211c416838e8fb340a4224438f80de360c6c581b9071e349a236c0eb05de02dc8b088710896111c2d785a910da21bc23684ab10cd11b68b088710c7e197c3d687a50e760af41f983a70762217c2818481089a3c8443342ef85de0fb423687468f1715ec2d4886e88db0bbc1f683ef08da0304037806d00d601a429d853d1b6a36746be8d8d02fe05748b1878b21aa11f429686270c5618bc2cf86851b5e0c243ec4847818202dc011819b212e20b68148fe48f17009c00c87438b4a0f32236cdb300d637146bf8db70a7e363c8b580d10b42103c21384170f16370c6c28431071a3dcc26a84eb07fa11b43a1875f0d523ebc6ca45a1816e009c00c844907920f2c2d084c722c51e2e068840f085234b42bcc1a723510e467a7879a871f069c3ea42ef80d2323c2bc82ef22c21f742688c8c85df01a40358c7d18fe1db429e8c8c840f071c3cf4205840e081434b42eb8af60a447be8f7907c2004c1c8838f1f160bbc175865f0d2e1e923b6c15f09121f822bcc06918fe01a4647806b02fe14f40348c8f01d603048b087cf10ce14ac29384cb07b6115427b886f090219d4035806918fa071c0368c81016e017c22584470bf617bc20b84291922322c6318291019a44f2075c0c1016e01bc036806b00d2017c297878b22c215e40758c8918fa323c646844b088e103c63f81c70996149c28184d508aa120420b84291916318c0448431071a0ff4066861122ba1d246418d9f0d891b6e035806918fa071c05b844b00da32040378c8900be18448ae8c831922367c06a84390af61b6c1f0800f00261afa36dc7351ef23bd47be800b028503ae2bc852f22c21e2c037806901d633cc8a191c11a1115e629791ae81d7458441680eb016e112c05b8447228646da075d1610f1602dc036806901d6333c225915d0af233e2075c17b01d61e2c0348259199505ae33287f281d71e2c8b080eb105a14dc3b686db02d61ea403488470cca1fcc0bd8cb4908f1e2c8b0882d016e01a45d5844b088e450c8ae900d108d47060bd84d30c6e45ba075c0b70896458430880eb238205ec2698637238711d481451c1842a01b4034826481d702dc2259143088e03ac8dbcd9322d318dc8b44d9380460064097812b10e718e477240eb816e1e2c225915d22c203ac423c847097a12c4432484780da01a46888cd70af315ec2d48d9281d701ac0348183016e111c8b0811b0a060c9c07583a70af212f4403c66507f215f639e87ae8af3201c0f5884681d70304034847b08aa149c68783eb1a0903a6141805f0d7a1b0c8ac86931e8215f42bc80e901d608cc34b81370f4a197c3f9482389ce3cb23c5c78b104636e44395195810a3d7a6dcd161232921ce8db83ef1b7221ca8dfc7410de946f61478fc090e745ec8db91610b5221cc1ed886aa377457476451b7904645848db882d897a12c425f88650fe6047c08d882d068a201a8dbc78b22c202dc037844b22ba18447678e9b1b72390c037806d1cfa034c148806b1bfa030c060815d038e1e443f98fc105d20c9c1b58ebea33f450c3394d939b7221ca411c78b22c202dc8db844b088e467c03786111b4a364c6dc91bb0856349c13d8822a37701bc5ea9028a37310746934d9380de364a8dbc3ed0e8f36cc3a34db99e0619926d9c027003218dc31a83cd17a51d1e05b8447089645748d88db90e8e46d46d9474780da36642bd8291087202dc223840f089617ec1c68746a36b106481451b3806e3d723c5c0b700de1e2c6d48bcf0896111c1f68da72363109481451afa2c2467a3c5d16100d61e2c0aa84bf22ca0fb475c84d308ee456e6f590a582ba38ba75ccdef02ba38ca3c5d161016e01bc036806b00d2017c3c581830fe61f1425e8eaf1bde39b471983ed038e112c22380d11d4e19942fd86070c22105c3d28eb91d223ad476d8439052215ec1c6913d1f82456c33e83e08f174584265847700d201bc8ae87d7016e112c30885fb088e0304036806b00be3ab47528ea91cce37ac71784390af614ac14880d1038e19d42f2878b0e461bdc85286c49d5b103c037806d00d6017c1f6803d1cd237b47188e8f052203440e380770d4a1a9c35690a30d621c4475682b1083a07ac04b8d648ebf009c00c875ea35b456c00783e0a357043423084ca9b2709646c951a9806e40de88180969c0f06b481b4d3b9a76381c0d58d469a77) (ReplayFast.packedGroup 6 0x21ba3e6c27b01311d1e3e883af0ba21f22175d16f1b250816177807300de01ac6f982071c7205747528db102f6126c1f9866901d31cec3f987ad0cc901ce177806b07da08148ad820507da0bbc03580731af205746c4407385d6213427f820500ea01cc0aa83ed05de03ac23787470ce6081c1f682ef040a0574334806d1c3e03ac24881d5086e126c2468e3b01120e3412f80e91c4d1d1e207806d00d6017c6ef8dd303961f8c2168d3304b2097c6ec83d91bc9123e1418f5e85d708140aa83ed05de081c1758747016e123c22542eb80d6456a102c84d07da03ac21b82ef040e02dc037806d00d2017c10281d5092220b473382eb0896457430887d71d1a15ec06991ad1b890bae0368e670922075421b849b00be10f43f08e2f0992034443487cd1bda21ac175910d0cc920b6075820705de0fb4426820500da20b40bd8d9904be37b46d1482d81d6081c17783ed109a08143f5c4910fc1123e23786692386134a102c437093601b40358deb1af2377c334817b0f8a1fcc3f587ef0cca1eb43d28dd30d3a03440e591630aee1f84247848b040a456430147eb82f601ac0368ddf087a181c6fd857b105a1faa426c0eb040e0bbc1f6884d10ba215c33484cf08ea11bc05b87d890cb0ba47b2485787da0bbc0358deb214a215a42ec0eb040e0bbc1f6884d02aa05ec42b484d80d635e4248884c90af0fb417780eb016e01b40358deb1cce11246f686111d19213621b80b700da01ac02f8d791b3211240ea86111b0a36246d18d2502ba020c6e248458a7e40a2117c06b00d2072c0ea8c9481d30a0c069805f1b8a3df40aa80731ef203a41f08011045e3e2a400c06d00de366c141825f1b491a7e2ed857e88e71a7c33243258afa0fca177cc8f10ae081c013801908e610941e44207816e009c00c820705de0c944008425079213f4223480180de01a42bcc46d19e60fc4752446d87de0fac678432585de081c03780691b5633d4757886d07da3a9a177c207004e008c00c82ef09fe140427e83c9064a11b4098832102550c9601180190af204c4095832510ca217425b886a8af301bc034857919120fc46d8457987de0fac64342ef840e02dc0358069088e1094177846d02fe1f72236c06f00d232346de83ed1b690bbe1038671016e111c3378f171ee610ac2838503084a103c075806b00d2008c00c8d9302620554192831d08da0bbc2bc8491194a0fb46fb457990ce2174400886b108a42e40f5853888db2134432885c85df01bc0348d091c8635bc70680d10af1081e23680eb040e360c05b806f08960bbc72c8c512051396617780b708960fb46df90289bdb10dc02f81d509221f346e2c0d305061e1c35f86a5000601da177c7dd10c21294255832d10e1081e236806f01d60bbc1038eae85df01bc075806b00d20fbc177446d81d637146f6846d090a2182236c06f00d601a42364ded80d22eac8cf4dc581d6360e284854090c302dc22588670bf612f47ab886a88db328465d84870a62219a177cded090e05840c187e0840f01ac03483ef1bde12440c18eb90fc103ae177846d040e218407583ed07de360c6e24e4984be3a9a6c1cd830a763b1a6e2c86101d6081c6e24e4584061e7a6e2c3ed07de320c6dfcc8f1895320e05b8c82909340a4437483d85123e0a075c861040e01ac037883d1bfa11b417788491c8605740688eaf01d636fc760803d00ee01ac0378dfd1c86071c0ae80d100da39f406180c1016e017c01386a50d561bb40f881f503460ddc12f8e9b05061e441bc82e91d7e0dcc7ff851d211e3b3c70690a3034e3b2c6b78dc3883a10326dfc20700de20f423682ef10c221246288db78a76215a687c0b7084e462c224483d90c20fc423682ef040e2124687883d0a7601bc6239028907b16bc41e4d0f90c20fc423682ef040e212429d8d0f00de311c640c0b71901343e05b844908da0bbc10388611a1e2122432c4ab093e21926d9c0d300de01b47248d570076367e13d91030f1d212605b806f1d9a314c1f88ec310da21226ceceb704be3a726cac1d31f81363e3dc836e9b07009c00c84791aff13fc1e4486188da0bbc10388611afe02dc2248d83191e02dc224918b1ddd360e29d8d83205133a61f58ce89b0b006486b43d9850607ec13d8f6101320f6435986f7046935fe177846d040e21846bf8d830ba23bba6c1c06f00d22eac5d383eb174935fe23682ef040e2184687c427191e3bba648c5f30d11323e01380190c6e18d41e6486180de01a46878d0b07d63414430886d804e0064212847907912186034806f1a16343c1f58d05175a215e05b8849a05219cc2138448840f11b4103853d0a7e01a45d680b70fb201a45d6900088df008c00c863908dd1f8e8648023003241ec097446f8c6e04ba16ec84910ae0ebc430420788da0bbc10383ed05ba18dc26384c509fa11bc24d806f00d614f46ff8e4502ba1fcc3f086410cbe1e9415e849508a61f8c27588478ce6123605b860d0836112216ec3ed016e01bc035853d0a7e3ac46ff8e4518a605ec0ae87df0ce640a41d884490bae1f9a103c46d05de03ac29e80270032081c71f848d08ee0f3416e83c8891b05ec71a42dd8bae364a103c84700de01ac011801901a2081c7618eb11bfe11dc0bd81c7025e04ac16e81a310be3962103c0d1108e126c036806b0a7e21b426384c508ee)) (q (ReplayFast.packedGroup 6 0x1cc080806b02fa323c35386b101d600e41f780b71a1e41fc22387e5081e10a45f5886f0a124584781816a97d737443ee8d3090df01a4039810100d605f43e286a50d9e03ac071886f1c6a21c60ea8491028521be03980e30d4a1b3c353803901d601b402f879b0f42071c1e9849107ae1a4c737882b845a1e1a3ebc6a50d9e03ac1f683ef00e601ac7538deb01c61f5c4158e2f09221e6a3ebc0eb07da01b473386a50ee602dc0378069089645742fd86110fae3a3421c857b050e178a436c027003221a620b8ee910cf43541e4432f84f607ec1418f6d10ce0ddc35986f10dee446411982d305d20cba433c27b012911be14180d31b2903ae037846f1c6203ac12f8e288753074c8de40eb80e601bc2378e3101d6030401183a90346219c0cc8d3a90cf01cc075846f00de38c41d481a310cd0ea6037806b1baa038c08091a700da38847c386a50d4e3d2435880d30072043423088691c720eb41d480971a8e096470b912501121f2420e8e4090d301bc01380190792103c21480971a8d21360e38fa083cb079415648499f0e0a0c79c4805838e1d1e068884c88df1d1c0e3806b00de072c6ff81c51b962f94075807302c601a408088051dde14f429d846f02fe20040e087d4900b01ac0378be5016e111c8a1844b0fff4694814474781d601cc0b180d10072030405b806f00461d1c22391430896103c424886910da19cc281850709f210940cd8d3b0ffe21bc1d885af100921be06180c100de01ac6b48df31c161f740718ffb0d663aec369908290db0404037806b0c6a19bc6478be5188e2ef40e080e3035a381c1d8880490d302dc8a1844700de10a421586730c6e18cc62383f109963142424c0b70896111c075806f00e601b460d88491aae21762159028909301ac037806d1bc2038c05b8447081e058c0688039035a1f7470386b308c23e4c8cb8e7c8e8f03ac039816301a200e43e88746908b14fc42447d19f961baa3a3c52f01d601cc0b180d103e211be06081a3004601bc03980eb0fa234ec0cd84f5035a01ac69a80e300da355c6b2816301a200e44228d0f1ad20fc46b7866908de123412c85a51ada01dc6a8874707164494352484580de2ef433947d1834a068c03780c1016e008c00c80a109fe10a43e8819b108a311c4244845816e0064050841d09fe01bc1f888450c42314429e84ea908b02dc00c80a109fe21223e8c06f17d62122075c06f00d201cc0358ba71942038c07587d11a1232ec0ab81c702861b4c37588450a7e21a4066885c90d314fc297806900de01ac65081c702ae2e9c0f881ad10b92116034806f00d6328403980eb1976071c071815702861b44034806f197602dc223844b108a21a401f804518e610a46804869881e1ac4034806f0fba31cc433c0b70032027a3eec1ad0fb92116034806f174e141c814482f810e080c34947df807e1f7606680968fa301a4037806b1942056c24d81010f9f05fc3f046db807e06ac08646098d961b82175c027003213f46bf4207835a40fa075c0eb040e0baa28cc03f05df033470342eb80d201bc05b844909fe2e9c640420780e601a4037806b194203ac65d8157174e0404422843d00d201bc0358ca1003234240bf84870956127c68587f30fbe14ec2d6882e81d701a40378cf30256342405b8447228603ac2658503174e19ca075c32d01d504ae25284ab22c221c2075c06f00d21f7468484cd174e45b2039c0b700de01a4075820700e604ac223914305de1f4428c8c8902f60baa28cc06b00d219a46dc8c7d18fe124436d815509a10bbe09580b7089601cc17780eb00de01b4035806900be00645d08c8519e6333c64e8cf1086e0754248838922ba18443eb8ce50af60f8439c87cf18de409c814412b80e6081c075806f00d204ac28c8609197601a4433825f1965219e334853f0fa21f8e339828300d201ac64a822f086e017c400846f091a446c2bb8cbd0e6e1e8a3e7c0830506033c36246098a3201cc8b94519825614bc03982ef040e03ac037806903961f8c5d08cf319e210dc1c4853f0a3218244248c6e8c131ae405b806900be008c04180cd00861b14304828f089233bc20780970346069c88a8caa8a3301a40378cf300d63274248843701861ce43b483e10a3215dc2bd86750f9e33e242ecc73109319cc400c42d1b091f8e10380730a7e1f8c3e880b71091174e05b84490ba60b723f1c20700e619cc3e8c0690046006431c8637172605ec09747cf8c0e17e2237c0b70cda19c481484490bae16d2102c0b700d601a402f8b95193e319402180cd0a7e40a4224825904be103c64b83d9193504ae03982070a7e01a40368b9d190501ce10380b700de01b40358073040a39a46cd8de1183605ec334812b1c42057433990290892096412f840f085a36cc731420580e6081c03787d1040a14fc2378c370ce511be29f806f08de2f54339446f82f61f8a102c073040e0814237806f1b72362a237c07300de38c2102c0b7089617ec22387d1040a00f4039820701d601bc02f80d1039611bc8b2915d0c2201dc7598ead0d4a10ec14887cf0f0d11be0e580d1016e111c037806b00be11bc6bd815d100245746e0843b00ee1a9488f87871b76020c8dc446f816e111c0bd846f05d5215e1768790909b057481780768257008c00c847502561404269482d8d4a01da3e8c0b70c1a) (ReplayFast.packedGroup 6 0x11441582dd0c6a174c83f482b838e01a4207841d105602a421b820718f120ae036806900be20ac666822d18d920ae0e380e300da01a406a820718d620ac63c482f838e01b40348cd119ce341414180d5092210dc35f47d780d22e64246c48d016e41fc22391b50895030e12c8cae804b03ac29b80ad09c62fac0aa807301c6030c036806900be00943eb8cbd19aa340c67581c70712011406a828307ae20bc1378ce08fff071c06a86be8faf03ac29b80ad09c62fac0aa8073016e1f5c3ff8447228610bc2819161099614da3ffc53f098e320c034866d0c6a2e9421782dc8faf10c4071806d00d21f5c3ff853d108a2eb45cc8b9d173e20ae0ea849101aa0a0c35f47ff816e111c225914322c2132c31b87fe8faf1f5c03680690a7a21145d68b99173a2e7c5cb81d50922035414191208faf02dc2239143085619cc3e5c6370f9318cc26544e389c6022403487c9085610742168ba90ce51f2605b8069088e1f2426388450f960eb45d244e3810a022404180691722319c63a84e3108d0f5e36883d70d791f3e1748a1a8f17038c3c386c723550f5e1eb814283ff030c05b8327057d02b629b846d02aa03ac03983ed03fe02b426b878b04be389a3c5c06d09ae387c5fa80e3016e3e1c35286cf10e238fc29e8201888e217422540ad83fe03ac1f68073007214dc236815500da02b470f8d3f04b21e8c0658e0f081e097c6cf8e1a815b11b412f81ff0a6e11b40758073040202b406580d31a8102b63d18417081e05543c580ac8f4702dc0138019088e131c1e440ad8072038c02f8d41015a0964708478b8072038c7c386a507aa352412c8089071a449469e43d581c63e1c35286cf21061a9c358803900be008c0568097034606ac12c8e13222a380a100c1ff01d60fb4039803908da0554071805f1a8a032c05682591c2907fe07583ed00e600e40aa8537016e017c06881c703fe14fc223844b081e109421587cf0bca18443c58d5e83ff03ac1f6807302aa14dc23680b700be07fc2f2820108960f5430880b709ae112c615902887ab02dc225805f0bca0fb4424861107aa357a3c5c1ad235108060e380d1007205540718027003214bc29e84c70ebe1b641e4840f040e0804438825f1ac11b660e380e30db21b4c37581f1035a097c6af475f81a2135c7c086d990e2322a26bcc8f105507fe06880eb07da01cc01c81550a6e038c036878b0a7a131c26481ff040221c460f882b1cf108060688f8083ff14dc29e852f038e01cc07180eb00da07fc6aa8e79035a3d5443841ff8a6e14f429781c7093601cc07180eb00da017c01380190792103c20b87d70ebe081c6ac8d5b1a9e10c41c6849110e221ac36886d90cca1d0434987390f4e0ff410081ff0f46135c31f86fa8f17071c06880390f1621243e747618fba381c218838d0d661abc36586d30dba1cfc438876107f9212605b8c8f20611f5e04180891ab11f3e05b8447081e112c036805f1aaa457430880830fba39ec73086af08720a1c3c3478b816e112c223806d08523064814476d89aa0ff22f2c1c701a2038c7c382830d4a1aa43678f590f360f6c1eb90a687ab034401c8077035a071c06880390d4e1aac35886ed012a0cfc0f740ad810607ec0568faf07a643ba056c1fb0106032c7d786a50d9e3d64892814307aa02b411a453780e61db40ac810100d601a40bf87e100e61db40ac80eb00d20404035817f0f8a0fb41f7806d00be0f5c29b8e771c9238f474b80d1038e212229bc0eb0a6e01cc071876d02b201a4080806b02fe1fac2f283ef07da36fc6db45e581d60fbc1f68dbf00e60404763886d105603ac039803907de11b40368e7f1ae23b446ce8083071a3e1c352912504b2396a29bc5370eda01cc0ac810100d601a48b0817f0fe514de075876d07de0fb46df80b7088e112c29b91b10f1514de05b844b0bf601cc3b6815901d60fb41f780e300da184429b8e971cee46ec7c38283087215ec35286cf0ee621c48418d8f0bc914de075876d07de19943d78771016e111c207844b07da36fc039815902020304036805f105645fc86a85270f9e0f4c24883d71cfe35c411685368f9f01cc3b681590f9d1db6039876d01d6056c24487cf820201ac03487ce8edb01cc075810100d601a43b6817f0fae0f5c3f047d78eda01a4039810100d605fc3e28cbf00da335c23680eb0fae0ba41768cff038e01b40348cd701c6030405b805f04be33b414180d501661afc376849122fa21bc225915d0a5617ec33a913a90df030c06080b700d214bc0fa81f106ee068c0d28373211e32b23ebc7c5038e01a4071805f10de3d8c06a87d697d7097c236486f80da01a466b82830faf097c676476d80d201cc0ab8cbe88db01cc080909508d91a5626387e088db01a43eb80eb0d2a11b467a807300d604040be876d23391a5603487d7174202dc43784250eda40c2116c03f0106038c0e387dd019a1acc35786d30d2a1e1c116814090df02dc223876d80d201ac3eb8c9d01d601cc080817d196a1db43f08cf5092214f467b482b9a1e02dc214844705d70bac33947d78fae03440698e250fae034406580eb07da02dc30884491a8610a471747d780e600e403b87d70d4a1b3c3538073007203ac1f7810100da01ac034805f02fa1f144378e331bde39b443687a1038e038c75a8431071a20ac349486f80d2)))) (q (q (q (ReplayFast.packedGroup 6 0x1fd6066903c8fe7073c7ca47ef81de3ff2061c0cd01851a7e322869e8fd7020c8a047e7875e1fea3f2c06522391f8e0688fee8eab191c3aa435b85160d6a382c2810e091f8606e87ba871f022c1c746db81ca1b6a3e6c0410f991f7e06f91128fbb00fc84d47b581aa1ed23eac43508051ece21887b28f570a343d5416b83ba05aa3e2c03f0fb91e8e27f91368f4303dc8ab478f81a6446a3c5c1e31ffd1e2606d90048ec3018c3d0475f81961e3a3a1c5cf21890f4e0ee83d2861f046418746d983ba422a35dc29d1dc51ade2d483e88d2b15ec26b46918542031a347c5e5066e0d0c40845ef8c060aa41c245e590120ce441345d386c2452a2d0c6bb0002003c849459982ba46f22aac0d309ad14e60a89047030914de138870a89af427c348449383c61a14294448f840635ca246c337066a2282236c05702610f6649f8335067625221ebc3350676252a1eac4fd08f9081601b820487a703fc895438f80d2035c7fa42ef82ea3cba175c1fb051e08ca16ec0d7212108be22a84ec845b155401942078b160fa2102c0cb220201da100c37120ea0daa0b5c4e70a5104ae07b8f9681d717442ab84070b8503a60ef8372816f015404f40ad894612a42578b6880e7013c040405f8c7e151441c8660804b15ec8a84019816e01b4035807301d611b400c802500be0fbc01c83ed1bc637dc26b825f1a6e379c06580ad088e45742078e010af609646ed87cd0d6e454a056c025003203ac039806b00be0fbc1f68df700d2135c69b810102fe375c0d68163212e1f5202fc06b00d22e5465283eb193e343c175812b10c100960358069003203ac012805f192a02dc22383ed02d601ac2128dd280bf009400c846d01d601cc074803907da02b41c78201233e103c056806b00da017c33884f91ee6109420c8ddf1a6637246fa825f010610c42478de484030e3c215816b87da02b48cf40e9804a02dc2238073003201ac03480e918ca00fc01280eb081e1f74357873f228605ac2128419193e328c1c4843107fd05ae034806b172a19ca09cc507038103a600c802500d201ac5ca80b70401009600c80eb00e600941f680ad007214fc29e852f00d602dc33988451a1e374c6fc8d3301a2058c0e5860d1f9e081a056c06b191e2f8a012c06b00d2006423680eb172a41fc29e806b00d2329c1178c9500da3264687880104090066012853700324672013c503090100660128073004e05643e280eb07da00e400c853701c611b4036805f0a5e14f405680d101d239e42f2875f0db103a6039802702b203ac01287ea815b01b402f8e3f1c3e075421b849104be3714713402780e603ac2368537004a009c0ab8fe30cd2133c31b84fd0cd201b4034853d1982097c65887e31965009e0128537233a009429b846d004e19a43f94027804a006429b849b01d601cc080806f00da19743f09163099e124424984fd0902197c313862b0f5a1e942cf869d1db6176433c87f50bde17f43f74019804a14dc24d846d00e60e9c334801902ae1fcc403853708da19a401284d10032034403980390a6e11b4334802502ae1fcc3e283a70936038c075805f004e1a548b183d30926197c3d3877700ee169435287e70d1e15242af40278a6e11b43348025099d00660138019045a1d0c29b846d0cd2009403980eb015a0e9c24d813901d20fe209cc53700e603ac23680ad00da135c12f81390d2a14f42d08491081e388c7158d4d01a60f5209cc07301d611b429b8025015a19a424d81391e0205aa116c53708da00940758073015a458a0ffc45108c904e624d85390fc902b664780b700da01a402f81591962343c26b825f18d232cc01f911b20fe111c20780ac818700fc10340ad818607ec14187cd07b21acc09c8f6e804b14dc039846d01d602b401282dd02aa07fc0138019079a131c11682ef0796103c07180c100d2017c26b8c7518d20224218838d091a071c63680d505061ffc1eb84910e8231e42cc83fc85df01b403484d718d508b600c80270796103c1e6846101c601b4034803f045a0bbc658422d807e024c00c80270796103c06080b700d2017c1168cbd089610c42fd85d304be32cc88d878b03aa07340e98cc1195232dc29587df0cea1a143c491911985174e14182911966182c66141ff8ba6323c1d381550f46103c21283bf03fe00fc24d80e300da01a44158cb119aa03343b0482b812601a402f822d196632f488d828308621e2c0ea8cc10a7a465a3efc0230d621f5e04b81a322291e2e02f822d007e024c04180e300d2008c7b183d705da1ac465b8097034644548c6422d807e020c07181c7019a08b43ee45d382aa038c060806d00d2017c26b87a318ea31a4635840f011210c41c681c7091a31b406a82830ffe0f5c248874118f20ff4271c53d0b3112363d18425191e07fe82c81fe85bb009416e8536845b1acc35886d307ae050c05883d304590b7620b87a2804b02b429b815500e6038c07580b700da01a402f8beb09c600943eb81c705ba111c207841d091a33446738c71050603540d687df0d620f5a246c0b7088e107420781c701c601a402f8389008a458424680b1015210e41eb86b10fba457463d448d816e111c20e80690ba62e4424645d3816e111c20781c700da01a402f81ad019a08b43c58ccd050e457466c42dd82aa138c3eb80e30a5e14f4263882f0712) (ReplayFast.packedGroup 6 0x13ec5994dc789ee437a18cc6550632371a197c0cb065d08c60328230826f018c09b4ded82b63e4a1abc1c906ad217e068885e9bd715ec8918f77046d379e0e38d9a8df31be43558de580ee001411a4de38ca21a1c153882e9bc336fc1c14ddf8c6e37662678c3a9baf1a742fe4dcb81be0e126e4c6511b8f13243354dc580b20f226e0c3811b7f0d941b180c69b770d8c344829b0705326604690a0951b022c048842e81af035c05143058c5a18941824a2f8dbe1a9a2cdc59b0c6122ce1a688b2878b2a3451743bd878a0ef25c2c45508b23cb25bbc059025d0b3e1678f2c961732645bb8b84954f2a9c5854b57866a25c24f6cb57094212dc57549e993d227b26bbcd77196a45dc6424d5d9d0235747254d8d812236326dcc11903812cce0cb8b329b6f14ac2774db5852a0a6c2e24db3852a09ba6d8c0b9088d36961a48edc9b4707640a64d9f866a26ba6cec1db1e5936361ca80329b0b361456284b715a136162598d849afb0d0c19b89a4994b0ce419b8988991b32946c68c8d02ba35f26cdc0e30285232625988c8994b366465281631bad36660ab8159197d36561aa8abe87430e842064d8b860e42041814cdb9d06336c1f68e84951b2a3425e8d8a95cb02e42964aa795ca0d2c5534d93832a13b26c5ca7d150612cc54346a18c7a1a8478e4abb86720cfc55d4a798cb635c43184a6b94d629e26c4c34d14c1361625e8abe9b070c1c6bfc0fb0c6117b62e485ed04dd35ee08880328fb70b241658032877b0ef43ed4d71859a35c26bcc0551f7535ce4e989ed096227826b8c2cf006535b66b688d909822c826b6c4bb096623726b0c0651b891f6e09287da94f32ae41aa8a7896ef143c5bb47db8fb60b94164803296a3049417347a98a121ea2520cb511ac229026b5c11905cd2dce31783029527144c5604a65869a0d4c5324a2f945e2a4a5a8cb5116e612c45c74d61896e12cc5a248cd9d463a441bc8e32904f0d2c46644bf904e12fa6afc2d10c61168603385a094e32ab41aa8a7094d70d4c1a68a6a9ab7140481040f381e603d43184d598a0a07026abc4fb09d51fce10187f29667117427647a98f52468a57bc5010ce5234e4698af70972127c47e48d396c223cc2568b2691a3234425088d10976234a57bcb350946238a478c49b1049234657b84af11a1238647888e10972128c5994d55896e130c4734b5f96be128425d888e96bf276c257888c96af2ba42558af691f723ec25b84a1165123ee5ab84ab163d23c65af88f1095a2c92470c8e1093e23ea6a8cf19037508ee11d83069a8f144c6a34d4f996e197a6a6c31b2179352668182de9a8f114c7864d3b876634ea449c10111251a5e22986969a8b1ddc8634d419ad6395233cc647092e19e269fc329070934f67a290f29a770ec458d4d3587660ec45884d33a1661a1a698c43f018d343e282847c9127024c0e045539126130c4e5422d8aa608b2685c3bb0901125e7cc84969a0b176434346638c7a198a5f5c67d17d61efa681c21b044200ca26dc50907f6136a680c327217933de39f86ae99e70d0c4c94cf1830e06ea675c73d0ef931ee2838c7a99c30d0c4f84cd9842a0b9222fc03108bd335683983e8999b06ec0de8cc380a204ba25fc4bf163a12a446c48f591ea2cac25188dc9983176428486f0997b0a84655c5270d192dee18e90e296d33d2439848f5893e12e447a44bf894a12fc47347938efe1e4a3a6c4130e9a1d5a5a1c6431e4e07fa54fc01f00620f2250fc4b3096e12ec46e4845908a287a52bc6430c7e2a3a520cb6b097a2c9a517ca9f09622a1a404c809145e295c2588a4090132d0c40484bd14452d0e51484b714712a3654684b7150521262bd915890572d0c4158849197902b65a1882b195623c40568b5e96872da45bd8b4296d32d645b484ab16412dee25084b716552d0e5a1849f16f532f65af84a5164932de31e86430c7e2a922a7c54f043a15d2659c4a7144929567ce850b21812876321864113f525ee4bd833f143929165228a550a16293a522c50f0a1a2912658c38104a20e0a4f4c89b095227a2655c4c1094e12f446d41bf811a022c0df4ca9821a3d2c0f84ca78c6a371a651c50b21823b4a64ec5db0bf9326e1ed869e98f7175481042b5856a09925bac50d16e9287e63d8a1e9933144c2868b7a96f3144c5bc4c8f9dc2197a645c0d5233132267818f1c990f44cc3be4c83867a2222640c3b321a531ee19f8986916304144584c798a1e19e263ac6270d1531b632d830698d7041c43b46f18ca21a1a10cc6f104312e2e02980a096fb2e2c24e8b7c98d30ecc77e4c678ca6167a632c33b123514d685f853496eb143c5ba4c1b8a060f0485b4beb8c7a42aa429c01910a5211619b884495b700bc010812e9297061c0de493f8a26291a49dc7590ef9246632b859e9143143c4b547a98f521efa440c1d901ee066a437c7a70cc921b632285db0cf121ae195838090c304240838880904f12d44134849894e12f458e4847a1a61e9a422c33d15711ee629c81828cc71ee4331483987623bfa408c3e30b3d1ea63d4836e8cf7176c33d48079022201a417c6510d1520ae25884b3093a2cca413c4b1093a236a408c33d068a0cdc49d480f8c7a190c5014807900e0d0419a8916901312c42598a2e900f246419d8a049003140456d47fb8c92203a38fc05b0e3d)) (q (ReplayFast.packedGroup 6 0x5dc690417f85060a2468f8fc71a390526342853d0a55051e7e88d2680d7051c0a4806b01ba05fa035c14900d605541748d2b17622b7c631818505f60bf417a8d1b1e9a349c83983e29e9b02a405883ef086210e46948d2f0122031c1508d1d040608cc7a6807ca01b348417d8d1aa00b0e5c8724fff84e234727fec1531a2501a621b80691a593fee17d8d209feb0bdc6904e4580ca1b143cf8749002a100a584c0871c891a0e02d8bb10386072c0e481c7038a34b46918d131a2a14f4035808d01ee14ac2938f190d06139417f820b1611000611b8f651eb200044164ff38af610e47bc86f707be0054012478d84e21e32034c4311a5202440344fef98c6095e12b8d209fc73fdc6934fd19fee34a2719c2431a4137461268d209b03077c6b6c1511a73348465ac17302ee318c1f78d2a96130e5c0194b07804a349a571c2631a412b7e0b98d20943f15ec1c4843907c11c3e385858986f2072438745858b121612261cd6d143e130c25e88e8937f26fc19a89ac940b266c19c833f14092a9669c8d8095472c24571834b154929a65518b0706962b7a533ca6714ea0d545594a6786a60d3453348d596120d4c1a68a68904f22c441388d4916322c44614aa79c6632d40b08dd094d729ac5534d7582c2059c0b48d749f1b03447c64d93866a268248ac86111e521d643a8d93122a041c4854d93820604144bc4875911a21d408488829b1313ec6c9499b867a0d0c19b899a891b1234462833d113d259621d8786924f032c897492180b204c2459c1cd1dea1b8c376814320de063a453c055114d004e00983dc90fb21f44b28107124122c645988b490c3218445889269607036c215844695fb0d4c6c44ad3952a2b4c1a58afc95bb2b7454d834b16053ed619f83411225063607386b30d5e1ad436986dd0dda3d6c7da818c9f9f13242924f7580620f32716c1251c5905fe0c2908502fd38b628281be9027175c4094e05861a3c7a414c08b011a3dd2409c503077e2a32405c81310160ce44144813866e0d0c40948d196be0cfc4684db7817a02440468db69bd300dc7e88e0486d738b40ae8de8817f02fc05e818906d53f2e2958fc389ea13c21b8c0bf017a0dc240ec0bf0122023c40e4e7b834e07c23c0c02f08b61e0473d84ea9f83023c04890389f7718d430f861d0c6616d4124859e9f3f3e7c3af4fb18c6a18cc11e85b49f3b167c2da4f999fa238527cbc41d1f2b036c2244f459e8a157a72cce5903093e4e13083849f0f0a441418c329f0707ec7c0c28304693dde35887c49ee710a41e34f6f847e09927b6c66f03c615027b1cf63188e30d41f7826317493d8e1f583f1186e098c5d34b7d8c6618dc41548e78c7218cc31b88090c6a35cc10b8b7d16dd229e31a86371f6521e645388790212239a7afc5030f813d5e31b90789eab0da40a64d8386060c1c0ef8d8302993d3e86990ba9e97007c8114f2781a63eba790c5f30ba53c5e2f986f09e1b0184031806719413c0e1bc82851ed932b66568fae9e0318dc8c74eff8de2413c7884497889e191c33e850f093a125a772c4c7090532a607181c719513b0e27a85010335035e02480d69bf3016423d475b9dfa113c3ad4d399d8637e469c46ef8dea1bdc377870d1f853b8e20e805121ad03d607880f509d93b8628284809da70c348344ed18bb619147834ecb8bd24262763c66f03753b0e0d68d389d730a3c11b4b738c4e2dca584cb09156a0d5453b469588721a5275ac4891bcd3ab601e838b0822460c702c0cb00f5350e6df868a9a73350c0d28d389bf306ac70246039bf2180a387c1f30dda1c3a6edd17902d205746f74c97992e05a46ed4c979996057c64b4ea9806e0252752c0e702853a86073818e8fa3449c137419d83b606720fbc7d103ed3a7612f83829b9b449c7844cad9f620ab2649cc93195a05746e64e9b8fa207d274cc673084e416474bc0df08913a461c6843107bd3a1601b8078992705a40af8c929bc3110c6f04e8381721122731c01d1cc53a064c28e7f866e26aa73dc1dd033139e60f081509c631b7c374456b8ad638c2134c1fd04e209a2731c02f07953986018802f05a20e5a72dc1571a413966130883e8e5b39a41768ea08d731cb435c4da381ee368a725c04b025d392600e80809c831cdc1ef800f801e00543cf4e078b9e381a71fc43b0bcd38ee20487809c7313d428e84ec9c6b0cdc4cf4e3180b608a25f5c4a717d538be3ed8033021e0b82715c1251e3d38a609290d49c4f145c0c786df0ec9375e2ed91388f83174481046018bb618023bcc5fd0ef2157a33dc67b1bae1f0228ac51501651e163c287c0864b0c9432f4dd78bb6375a6fac67b0bfe0d246fa4e25881613aa300d0f30f7a1ddc1a487950c011ef63de867a9c470c2c78f4e21861641a270fc4d91c11155614185549c3700e407281a501a2063c51780789c2f10dc8aa406981ba01a40f180c69c2b10c41c683dc9c2703940e2818e842709bc10985c29c2314c40e587e28d9300e43644e0f83aa407a706c0dd0a7a111a705c0db083a0284010840c9c0f152c2e24e038bd61712117c4f7045d376e0ae8dda9c0339b41768ea29bff034c03d4495889e12526fdc327030537e688586609bef12447374df585520dfa1adc1cf06b5379e0ab8de69be7175c865438f83c60e3a3e6c0cf0f991f7606687dc9667) (ReplayFast.packedGroup 6 0x5fc690826318c605440aa8cb500fa1a9437f826c82a3001c07d8d2f054a346c12b82a11a3a3cf417481a902a1095e00380fb1a5e0a9468d80f71a2a0a9c69182a11a3a0cc4101817f0fe5091e00380fb1a5e0a9468d82a11a3a0a9c69180f71a2a15dc43240fb800e03ec68f8295052e347468d82470dea095c2bb883c84af091c37a800701f6347c14b8d1b052a347410183e5160d091e07b8d15000e03ec68f82991a460a5468e8331052e346c101817f0e3903ee07d8d1b01ee345400382a31a460a7468e8331048e0de468b4247a12209a47e34173a12215ec8cc825681f700bc2cb909101f6019407b8d15010a05fc7be802f03520f8c693857b1fe63d941748d6c81f703dc2ca8d14800f00bc17b80fb1a5e00a401181a9018e03240038d23048e346c07b8d1502fe15ec21c8d8081f700a401181a9018e03240038d23048e346c03280f71a2a021407d80f902fe00bc5d88d611c8234a42c9859b02e618c42de83751a3a0ba41018f3d0dea1bdc7c287411efa09b40c587668b3706a4003859b1a45164e5d881a901f203ec0038d231c8234a42bb85931c7e349a720c5bb0b3618c271fc029004606a406380c9000e348c1238d1b01ee34540bf84311b0316540428f651c820ba46c04d618052008c0d480c70192001c69182471a36019407b8d15010a03ec07c817f005e2ec434086850c6234b40e885bb1a5210cc26c86c50e921d9e2a887668cef0be4690459b8d020c041ba4007800e02cc07b8d15039e091c68d808501f603e40bf81a91762166c2bb85931a4e219468e86770b7e34b4694843709b23912432c17f04060cc441e87f38dea1c767c2826c8cef16f42df85f30c623f2c3f9459b8052008c0d480c7000e02cc07b8d15048e346c07d80f9005e05cc2cd86771a51166e01780070e3a0fa469380b301ee3454042817f039e091c68d806501f203ec01480230352031c0b986c50e920e3403281a91762100c26a87f30c6216f42cd47f38cfe14b238ec007016603dc68a808502fe073c1238d1b00ca00bc07c80fb0052008c0d480c702e61b143a48d2d0e3a34a426c876788060e342ce471d9a2a19de03285bf0b371fcc68e417382e634b421b859c82e706a45d883e91a4e05cc2188d2882e705cc22185eb0a5505ce2fc85bb0cfe18c2059c023005206a47de4007804600a40d48fbd1a5e02cc07b8d15010a05fc0e782471a3601942cd86c30ece00bc0038d2d02e615ec2cec3e91a4d05ce33b817f1c7d001e2cd802f07d2349c69082471a3615ec03280f71a2a02140bf81cf1efa1aa47bc859d1cf205540b98cb5000e318a2cec2471a3615ec07b8d15010a05fc0e788648b3710e421a901e816734bc1238d1b00ca03dc01781a90b36195c32d81510b2e15dc6978d15039e02140bf86c301661d9c37186ed0bce19dc6968155039e03840d4852d0a56135429781931a2e0d340fa459b81f603e45d885510c61165e21c82f787c6349a123cffb01f603e40168bb1047e091c69385970b3a18c2123d02f0052008c0d480c701922ec407d80f9005a08fc17b8d2f0872019c07b8d15010a05fc123859520d23d722cac1c51a2d091e0d4815502a105fe13f85951a5e00b40bf82470b1a08fa123c17f048e347c1428ff48b2b40f40bf42f78b2a166a0bfc0231a3606a40bf4291852212442bd9022848719d468b81c705d2032405a8d1f0352057469082f71a4641441bc83590e3a1aa4121907495bf03440b4807892cb3d04247400780f2001c1ef41f3886e259469341a9a11e374468d8065038606a469181db03c6425468b8d151a5a034404281f31a4e2594690825f204a347c6928283007a3d724b2c43b08662b7a0f9c1a91a46076c68a80851a2e03440f18d2d03be344c87c90951ba2346c0e18437092221c46b08ef51a3e1aac7d7909e835308e40d4909b1a26345c06881d91a2a02140f08d2d038602e41bc81f303ea14bc2258dd11a360a3c03281c30bf6181c3da8d2f12ca1c220f9c1a92136344c68b80d103b2345404281e11a5a374468d828f00ca070c37386ed0f0e1be421b85772126349a0d4d09b1a26345c06881d91a2a02140f08d2d1ba2346c1478065038602e40aa9079211634bc6908607089619a429790831a4e10dc05986ed04be347c1bc81a903e5426e84d90a182ba345a84dcdd11a360bb41478d1701a2215c835909aa13f095468c509b9a32095468f509583be345c0ae8d128b33166468b509388664364694509181a6423e5718c629feb3fd4691508b9a5605a468b50799a2e348483c9085849a346a83cc14702ba344c06881c300c2077c691829303b2345404286c30ece0784696867720f238fa841d02507c61344267839d20f713f424050798aee15ec1f38d26828f10e421a8146a05f40bc631503d850e40f283acfaf1a31091e1238d20a0e341a47d5506f83be054a834c03b1f8d41461428d1f01be3f12823c38b07fd40f61248d1ea05f092c69042399a3e004612f8d20801b074c03182ed001a3df47c586f7002208e2006c00b001a45c2813c27f052e0a6468d8d2304060bb4811c2390daa41c27fccff903e935fe07c8d7ea03f34a486c8d2686f70dec3c54ff982aa05740a58d129fa30a041388ff919593f1e69082431a31095e12b8d189e9b0724142878680d70a240354adf9a5234bc2c590d88513))) (q (q (ReplayFast.packedGroup 6 0x641748d2300fa1e2c35583770dda3fe4297800e801b345c6318d1f001a06a406380151a36008c0128243014a42a42c685f8814b06a429540259a460de4631815d015202c47198d190b1a32b476a8ffe8047345c63180151a3606a400686850a5606a4854858d20590056006815d015202bc058800703521e4442b82e91a461e2c1bb800f0a5e42a47fc902d0dda15dc37c400f8d0a14aa006c2a5054e346c42b8d22800f06a45d88029004600bc0038d132082349c00a8d1501fa03fc0068439086e10c46978d2d1a52139c20685bb0c6219fc0b58d171a620a9414d82a71a36347c6918ae310ae318a006c0151a2a001c689817f01c2008c01481a9004a34b4123800d001e34bc0b980c71fb6037468b8d1f18c605743ff400fa082349c1258d1b0af600340598247000e344c0bf825d001d0036123824b1a36410469380071a2605fc12880a5052234bc2bd800d1a460a7c68e883d0dfa1ce48918a1f1a523ba469240a5848e092c68d80251a5a410469380071a26038405290911a3e095c14d8295028a34bc68e86d70af62592148c2470496346c0038d1302fe038415382a11a4634740e982ed1fa50946123824b1a36009469680151a2a001c689817f01c2139c694808904a20a4469782a71a46074c7df4291802a34540128d2d09ce34a426a82470496346c8208d270af63d9a128c247004a34b40038d1301c202948488d1f04ae051436887410521091e1258d1b004a34b48208d27000e344c0d484891a56091c84880b31a3e14f412b829b052a149c6978d1d0af6123c8df8290848f001c689825d0496346c8208d27048e348c1288299053e0a9c68f8d1d1a5e021c101884884a309440b982971a5d09460038d1304a204f41238d232082349c031817f1efa1aa414e824b1a3605fc0168b091e12347214ec3db00fa423a128c2471a46410469380071a26122469580251a5a06a412881491a5d091e8208d27000e344c1258d1b00c605fc17682511a5e05cc7be86a90dee0a741ed82eb048e3fbc68c429d82fe092c7b28d1a84a309441258d1b2082349c0bf857b1eca0a5e8208d270496346c2bd85d9004a34b400a8d15004600a40d480870112208468e8d2909ce031c57285c1123109461258d1b004a34b400a8d152082349c0d48251010e022468e8d290542139c697852d0b8215ec48c882084a3092c68d80071a26018c0bf8f7d0dee094469782a11e7a3472128d0411a4e05fc2bd8236849700946968251053a3474043817f052e347c84880071a26018c1518d2303a61b143a482910f0e1b9c36187211efa1b4c07081a91a2e0de417b86bf0f36396c1258c6285ef074c293852d0a5e19d40fa813d06b10a4600a8d152082349c26a84e70f6634a212ec1c71a2d09460128d2d0166005468a90411a4e001c689806302fe00bc01180290352345c06381c701ba318c0ae8251091234ac29e852709aa139c6948089071a1af47d58741007a00ec1fe8d251a32103c38f4251804a34b400a8d152082349c0038d1302fe038435f85a101120fb46948d2509ce3ba2012c02502a3374468d4025804a347c8208d2704a234bc2bd8151016609720a8d0411a4e001c68980e1052a0a6468e8d2305da0544707425da082349c1288d2f0af6001c68981d5092205fc007425182e6345c0128d1f053602cc0038d1303aa4104693849102fe038435f815d1cb609746314025804a423a0c9c57b001d009684880071a2607548208d27092205fc007857b1a5e00940b9c0870112347407dc5bf1a5100960038d1302fe07548208d270922038485086be801f1cdc00783e0802b009400a8d2f004600a40d4806985363f22012cd1f2122001c68981cd02fe021403180fb0d8a1da46e88d1b00d20bb469182e9004a005469781a9202634b41ba90411a4e001c6898491002a34bc0e6802f176219d428d84d509b234a420685b7083219ca07dc0071a26374468d806905da348c1748d1f004a005469790411a4e06a421b90131a5901a668f80251ba2346c8208d27000e344c07d8d2302e601a463187911a2d05ce68f80fb1a46424400a8d2f000e344c0e680852082349c0bf80e103523e2c24884891a5a052469540fb804a374468d80071a26008c01481a9018e037463188571a2d009684880151a5e374468d80071a2607348208d2702fe03840d482a70542348c68e82ed066203ec1ab8193086e135469685f70a5900566e88d1b000e344c0e690411a4e05fc2bd8439002a009468f90910b260bb417b8d22804b00548208d271ba2346c2bd80071a26073407081a9052a0a6468e8d230406409c19882ed052212243d58d2d1a561bd436f84e30325005605990411a4e10e46e88d1b0af6001c68981cd010a018c0bf86c30d8a3d0439c859304a2347c0b9802518c6005400283e1027a3d72128c0071a26374468d8d212082349c21c81cd02fe021403186c31e8215ec12891531a31164e8208d270872001c68981cd02fe02146e88d1b0af63d921f2c53d0a4d0d5e0038d13010a018c19883571a2d0bde14c829f1a3e34748488b0884d3348c87f8d1c84af001c6898023005206a482780df1a463f141768d1a848f01ec002823282a31b5424740fb8dc21bdc10182ed0465001e01782470b3a001c07d8d2f0536347c1528d1b01ee34541538d230542347419882032122) (ReplayFast.packedGroup 6 0x2340de912d09f614a228fc15d1099146e0b290168a2f058c70d44e38332067c0ee84ea89af10d4823448f80b22b6c1e64401812609d46ae43c18546414a1cfc87d073e041408488ac873f23b40818a3c872317ac2e9437b863a0b7a1acd0070d150d5e1a5835515e90bf621985310a2d0bee1f88e111f222b7a17bc0e50d910bd6219910885d706f402881ba853b01841418f5c852f03c40cd429180a20282144ca6514e509ce5858b8e84db147c6c442698ba2468212ecc8f0ac9095e018826f054203aa128c40920bd092e02180cd034e44140c7424782f21f82121c3211ad509063238c790cf21d543e18157231108e629281e31e5508de2f5868884670f040134231858e3884185824106fd083e19a8aec840700bc010812883e707cc0828107124507ce4b38103147d06a60ee852683270f6c2c1418b8aa2152c2da417f8a8a1de20b9c0df089505ae6ed8aa682a300ec3fc414b8796051e02a81c0828b16bc222413b86aa0b1409e84af0d4103ee2508c6880df18a4313806e8163187433940ab86722842054cd5102f901be09282e5042a3b841d3856480d71024831406581aa02a2011c8b1104e0d4c1aa88c4802306b4781400d85da1d8436a8eb880170a6c30582be800f174484c4005883e44a2000c1511a420004141825f1a3d000600280011a52002c7f140018002344c57184350866001a005c0011a262b8c21c8437000f34bc0068d2c800b00046898ae318c642840008d1304ba008c0038d1b001600140648ae320e2318a005c0871a3a083c7844007804600046898ae318c6001c0358d1900de1aac376800b06ee345c0e38f8d02d61eda005cae318c606a40358d1903f6001406480bb004601bc3528f5904660ba400580111a3e3f4468e82350002344c0328a1b0462073468a406f80d634645718c630076000468980050192428403b406b84b23482032c0011a2600140648ae318c6021c04280ab1a3a34543e78f50804705440008d131a46074c00280c915c61664631400b8002344c57190a118c5000600381a902a640340008d27028a002c68f828315c6318c0008d27000e06a40a9814d00d600140648d3909ad002e00381a902a6002c33b8d228017001400381a902a605340aa82e901922b8c631800b1a360a3c835909e8017001c0d48ffb02a5000600381a9029a0a2400381a902a60534035815505d200140648ae318c62ec406f8d17030a347c17d82f905fa0bd468d8d2319aa0a0c0e485770001001600580fb1a4e02c409d8d291a5e03ec69381a900de00140a390ff1a3a374468d820300ca08e41418007107a1bd437e8f850e821c8c13685e30bf61124207840109aa062c0114005827634a404480fb1a4e019403782391ba2346c14190910352052c584800504d1052e07d8d27016315dc1f3400580ca08e46e88d1b05062b8c631909100c2001c0d4879f1eca001417482ed1eba02c468941479a46072468b413b81f63f8a032c14700ca34ba07fc58b07cd03ee00381a901f602bc07f814d00d6054a07dc007035203ec1748ffd04ba052a07dc14b15c6318c11c90911ba2346c1418145001634bc26b83ed1a4a08dc37e872302e603ec6f58d2920c202ca07dc155000e06a409d80fa82e7374468d814515c6318c11c82830296424426b83ed1a4a0fbc695906b1a321a0c68b414b9ba2346c0a2823905062b8c6319091000e06a407f8153029a0ba40aa8000828b15ec0a240ff81fe05160058d2e81ff03fc2bb8ae318c608e46e88d1b1a260a0c84881a90d2a10e40c983ef00322c242488d2b1a3a34b429e844b0a5643fc79540ff9a2608e46e88d1b05062b8c631909100c2002c697857b0872064c410879f1eca1e1c002813d105902ce20b8448816305540a540a9850e3df2052c7730e1101f62a585748017181c0088d1f2122348468b806501ba318c030824d1a360a0c12c8d190076002c6958169014a02a403e86a50d5a1bfc3888fa90162347469185bf205a34a400a8d2c801703746318d1900760a0c68b90910c0e001c0d4866901660514693800b00f61a9437f80ff1f52344c68e87b70b7e022469441458b163bb410385b5073e173c2ba400b8506424400381a9028a0f6c07f8d1302ba1edc7d7800b072105160fd82832122001c0d482351eb21a947d7815502ba03ee0a68d128167001c0f98d2d001a41b468940a98b16349c2bb806501ba318c0088d1f1a42093468d82831a2e42440b480a500fa1be42aa86a50d5a1bb405781f31eb21c440598d2d046e0ddc1bc82e90f16348a032cd21210a004468f8d211a2e424430381a900ca0a0c131825918c6346401d81fb028a34ac0b4906b1f5e0ba435286ad1eb21c4411a80a9016215dc691902d1fa234b468e801501f5051601d82831a2e181c003844b0a5e14f469681f30396051468988570f6e1d1c691816b810a068c88a8d14828b001c0d480ff82ee0532059c2ad068e07ba058c1690e160d1c84340a9854e0a846918d1d04e61c2a052c3f107de3494693806d8726081a012c44909fe112a011cf2d1a2900560e5911e801f0de40fa400d9a2e318c0ae80a9015e02c4006806d001e346c68f8d21002a348c1bd82e91ea1005605480af00da46f468d400d802a06a4034800c802b00ac0488d290862081c693400f82ba02a40578007035201b468d879110ae)) (q (ReplayFast.packedGroup 6 0x10341d18631058216ac6958d231a4e0fec4788a73076635446aa849b0e9a07fa478c451158e2b241d9854523023d143be864d0eb2298447881fe8caf1f442da85511df217cc48c823d049a195c0488cd90d1234ec1e04b3b958e2b345308ac50c861c8a41ac657106a1a241c283c0963f2c7c59d8b391a6a1be45944a2b866e28aa3e8c7d11a7234ac6938d2f1a3e348c4e7c3b3139d357619c89d0939f35446aa849b03fe1d5c3bd918115920ce44e74d558ca23c4a6a8cd471a930ce419a89b09a8f267419f8aa89a7700646e58dc09a731f442da8d2f8aa217cc2e54d2d95921be45604d2595de2b1a3e8c7d11a4a18cc78885b90ce534ae55e8d298672270a692c7d11a49349e5618339139134962da8c918cae3242691cabf1a430ce44e24d1f94e62b1a68ec8650b692ba619a8ae895df0cd457747d1853e34743368ef10fa1347681086730c3e170c68dc5f30b69067627c8409033a13ba5a4cb251a762d2268cc01912d2389401945bb89ea1474315862509d616ec6854d179236085c4ab4d1589ee13146754d1383d623722acc0190ab1342e28e86869a0b00646a44cf189f24002677c557081933b686d88c699d714742a04ce99582128455f4ce7807a03448c34cd98be620d265ec8dd0a3a238a65ac019024235ea633cd7f029920562a885cb0d76319a00cc019102920ce06c81c0902b205419c8832991f0e241da4c89863a0e0263ec5d109fe432263cc31b0709318e28490e6976314cc2fe85091a092e3e09290b10c5e3b825c6c125216218bc23e44dd8a1a13725c4c4fd0ce51bee1d885450df52de60928ee096b313d48144b3d89ee434259bce011bdd2cd60928ee10c5e0b82590c54507b6157c876869e9613339c6748cec960f32541f68dd49607115476c4b018cae062c2f9881095f719c45344ae5864e372a571c25302f92b5e08f831d1e6e433a553c2451f39167619c859c94e70ce44e64a698b86172415087d094cf24f452cc347133929461a3893c8b2b06ec0e08f190b29291628284828ee718dc07984710ee524ae522892b14a128f619b89a091eb23d46b94a2f8d0e0dd250fc9ed1602127c57d4a118e82135a41ec6411079277627e848293973b5c240471b80ce10e47bd435b839e0d6c198871b0dbe06424b4c45d12d126b628081ba92d3116c01949678d1214b2492c33b066e24924b2c0b901761474100868c929b1f0c51788e8928b05643644691811e1a4249fc0d300c20a1c21c8f5c854b02ec224428f854a0a3c4a2492b927e2962494cb7917192476286850b166924566b985898b1223d625b84b3139523b628e8834915f3fdc2cf487f8ce217223c0c1f310fe042445740fd8372070427d8d9c8183422407e80c109f21e043ed48e9807203440b1807691c3021c1408f7c8b1316244ee48db86c20c2c1c048c58c5e115c22c8d03216122c62a2881880ff01fc132461b894a114c285861a915b1f347b586f290fb2bf456748658be64262430c15f18f9215e430891512d2040c5214131805e0084098485580b63eda152c929051f0a3c152894c869b3bec49042a586aa24aa147c34d069624e2145c28f0516397211fced5047e0a947034853869a198a426ca6714d103e607c906e833f138c27840fd81fa067a33ec3550cf9212619b8ad6908f211c506833b1239211e1a28337128120f6321863d153520b62868c88904f33ac1f9482196162e223b4c1c50ed11ae62a886b88a2f071428b42fb807a0bea0a4c1e302911e0620287808f3703143cd47ff8862464a384c4fd0e111fe606f8fe88fe705e43dd453b8a762c0a005c0df00151fbe2818d0a8ad708342b547e181963a123e7c4851c2d1f0e0d28e128f6b173470147b389ee42d23d5c5cd1d9506860ec81a0816f036c05b479f81c637b22f6c5cd0bd9194e32988108c8f191c6a3479b86c632f23c5c01d0fdd056e0ad8d988cef19dc470478587260e74240477996522cf42878b368353139c0d4477380ae3c6a3b4c0cd1cf51d9e094812d00b2371a0e6c1cd1d491d8613a8ea88eab01541ca841f07951d1e0ed90fe855f033c15780948df3151425086f88e6f33642b24723876612cc7a74721908e199237cc6f91df91c7e32084b31e091c7605c844a8e170cb46e44709898a11f237dc6f910711376228913509ba0404678448f82aa123a37cc93b0abd1bbe2a2857e8927035424946d78a3a1bc236ac05b1eea08a21b5c36b19dd1b260418061019646ca362c1fb04f6033c02086ee8d7317cc35d85ca8d4319641818f55060d1a565b084bb11f91a0e2a2886d0f0a1a7a33fc5c90b860a842fc417f8bb605fa33bc6770956355233bc677095e12ec58e467791b2128446d44bf897e23d459088e9095a2d622f1c50308f5123e23b848e8ba70cdc4ba45c19c3a37740ae8cce8b7b39741988e648b430994151823e8b3b0cec489459b863e166616f86290cd5165606b817c84630d841184593866e26b203ec5cf00f916262c485950b25165e16286fa8b2b12744e34593938a162625884a513b514a602183b50d72025a249c5890f690c4624985290b2e1a140f182a706ea0c446e544938d0a124c1a485d90b29124e24986330b56164a2cbc2a703c640222cac01910a63b7442a4593a05240b22c1c15d02be31da2aac1c703e1124e27d8501092514a634281e3209a) (ReplayFast.packedGroup 6 0x11645424acb8a0a07047708ae52251052e282847d0906115c0a54a859b3a0f4c3454a799aa2054c7788a7894f7425c6bc8ee094f3141431b867314f2044c0918a8514f6148479690d703792a1628e8d0b0b6e1eca53dc68b21ae36740de4a79a25a36ec7418a568797141431b847d08f6048c73083ca945332cc5144a7384b602a252bc0c714a3036c84b4a2b83b63a0c2169130939f1be4635495b94460d144a849538572273a3b9c95b0942254a00cc0190ee5272e00c89ca8d2300643484969803225a2462c01911891d1e00c8746879f00641e7422d803208b215bc019056d288600c8f68943700648024069803201a24e9c01914f1153600c854c939f00647eb49b18032350a4cec0191dfd258e00c8dbe928f00647174919803236323edc0190fb50ef600c83bc91b700646b848d78032340a399c0190e65228e00c90fe905f0064787476f803242ca3b5c01920991d3600c904e818f00640634033803200ca391c0191dad1be60848105114509461d988d684273ed44a383471361083e28e90c2835f17542f5840904a209a41098625053e08da0a9c1530b3a06ba0a9c20f02a6183e27d85eb0b9a40a430e861f0d0e170c2738ec71dc606f22f9c01909f6207c2f986730c1e37822ffc5eb1fc21a1c31386250cb213b450d87b481f7274c4e180fb138d17ce00c881f0a3a188430e826d1a6517be2f5851d1a1616ec7f086270cb21ed450d8e3882a706bc2ce81530e9a236a25ac81f0df10b062a2864b1a79054e4b1899d096a236c0d781530a120b041948ef3093634a41d985ef166231a43ab877b230216ac5a545ef99021dac1d985090e4624643ab877b230216ac5a042c1968e2cfc59682c1093a0cac299876f0d3a17ba0a9c9cf096a236c417836510361bc44ce8651035e083c51590db0656126c2f98b1902a60cec4a74153961e113c2ec8b3302a60e1415485ff0f2a1d4c19b8467144204045718d6a8be717cc5988723165517ce1d98c690eae1dec2f991810e463c5c5a04a2b899a35524e7ca73035d0b0626682c11de5267625a88db0ca2083c28e868b06ca207c36b832912eb006403483848be746042f9491998d214cc59548db923206bc10788db0ba5246648c89639a4206ba48cc4451a3e083c4ac849b12322c645a7896311e22d3a4acc4f519d5246610784b51a3e06bc19c8337067624644e9495589d63e5c84b49198a3a246424d84a121ce254a48cc51d103619c453d894f0c86439c32f87ad0d3a17bc267831d144112d66a481af896a16cc0d744b5835e2b1c1078acb1a8e14d455f84b5157a236e2e891748df3006428e8de3105e0d9469844b58ca21be45628723093612d467647238766434c3b587950a6633042fe46f9876613d46758ac109363bf43ab877b23021be20d7c20f035e1c8c2ea91750a691c8e1078ac7035e2b3455f8abd0e462afc1d98acd0a3a20dc6964723958a361430ac3b30e46184c30a8c870abd06be5668ac71a8e236c29a8abf035e113c56048db9a8e2afc1078abd11b6206c28e844491e3320485d48db958e0ecc5668b3b0a3a017c66c8ac88c9b193449e48659a0202b241ac6290c5a0b243e8c2371e121ed23e0cd01118d114619d895a84633574565420f841e11443e882310ba70ce42e94231841e11446a887d1063e0e041b282310b3a141c3e04231863e1944118818907020d8c1b28ef3099a205600c8d308fa326743a68a508f832dec08c90f103751d3628387c08df316ac5644653866e3192326c345140d17ce78b8b4a8b2f0c5c779445188a2348a26dc4db159911466a8820f1a3e17cc22884db8672274a228c20f1aa2347c2f9833913920cdc19c820f12ea236c31c8451067617444398edf125a255432184b30cbe1e9c3b185970a8a256443284db19b117ce5668ac308a206bc29aca07068626720d7c8db14c2190c31c85d110e63b7c49e8d85158a3ca432f8101020a06bc3d388c70a6a1ddc8678509042a33648798ac888a700648544391853e084c1d08dcc841f0e442d9820e8747417c67787b48723083c1d18b11157a2c342298ae70b522c6c58b863f162a1514228839114f6165c3d38b0f09423c92229c33515790e8e10784530be616a45398b1f14e619341d1839114fa2c94591854514ae165c3d38f25105619dc00c905d05760c9c2218dbf06f919361c883b308a2194c5a68a870a8a0b143264653872217342f584510766194c54282c50c863d142a185c307f62cbc3a680fa8ca70ecc2a2863f0df23d141628a7e8be7114c574820f0b5217cc1d9865315e62bc437c8aea8ca70cd422945f395de114e1078ac7157e2b0c56683b31a8e2afc1c88ce9168629821d1c45316390b0618f8a2a841f0b0431086270c5618bc3e883a1041e17cc35c881520e6194a107cd2b0fa20e8c69087d107460b0422688350766083c4e78d551672126c6439180841f273c10748358fa229cc1d1445f805a117a1d1cac707462afa3e8c2c10c5e18ac31386210b6a17cc1d086b90b3e41cc5804671990221ba32bc4a115810b0616085ab1a56348c1608d1f07460ecc32b8b3923020cd43be8aed0eb2355424d8efd1651195e16089cf1a3d19363268f4487470ecc5618ac923021df43ac81ff093635546a342c1858219c42da85510be6219477c8919049a08f4124883485831f4432b86330ca2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28f2054c3270151087e0928b8f1dc2089c10f494d8636084a4a0c0f1025d24ee02b80d891eb053c7f3845907a9060e0c188f520dd24a61908c890f72077c6fd4917868a25b2487c345126d242e1a2893291eb061407781828cc72dd433148d589b2253238cc8d515451a5634a87189187041c46148f186722ac2463cca521e9216e42d8339066e25ba45bc8c70442086c45b48c785be0b9c09087da916f32d43ed82e090a72aec6cf89c0879f214c1e742b7817602e41ba82b6915f266c5028b5712e5224e4da83391559202619c8aaa900b2014404421f843e1c8a2cac3270a0a046c2ca487d8742065428e835890cb219419a833f135521964de8339156d067e27a819e8677219419c833b066e242a432c34712e20d144874347868e0d0c48b485b93ea0d0c4c5406f8cba01ba381c9b9067e1c0a429c3370686269a2f8d0d72261015e029805703810d9e1b385f12295214619b88c69063355c846480993060ce450a480586860cdc4d447fb8ff6200e4c28339142d1fee1a18e7e8f83089410e80328ecf0e043a685408e6f088c769471f8882031a38cc9bb06722ad2381c33915651a8e18789108ac724ec2b14695866a0cfc4d4467d89ea19ca331c9291705195e2e185c5081a194e018826e860f17d41834649817214aa1a0c3411281191e19f89a48beb0b1c17c814d01de0b8226dc12709b513c629581dd09e117866fc847c895f1a5425084af11e516760f180c686170c2c71545658a1e1c7a2a1c135092d136e08a803288a3044c4e543cf94260ce44c043c5868620221d9c63d10fa0d241c182a90c050d5e19384d2866717646d242c582ae32a20a9c85b00df01bc428833b00de299a07dce791bdd01be03780fb0277141440140fb876601bc6a8886500de35441d982c50666054c68087fb00aa0d5c07d84fb04d503ee78e87a51db61e9c07d813b0cfa0f1209dc8dd02762caa07dc7532192175419c80fb1389054e0378d5107660ccc79f834902a50ece03783b30a02200a1e2c33714490ece6a8806f058a0ccc1d98d010cee1fec28484cf21cd0ece5638abf076612ec3e043b38a023c743d3874b0ea610f455e83b3082a224c235433380aa2b3c6a6833714610b166a8806f14c20cdc6a689f684d71de428685131655086671688c482a72b145f58ac082a31754439406f89b601bc2ce8a6700df14d40a885050bea190c0928153078a01bc19c82190936114210cc9d106aa0b14716812505a63c7435186630f4e178428487770e320f3c4e48455045e1ecc7708187072a0e9c19985650e6e07f413587db0e0600d410c43cf8a26271a037c1510bea054c1e281250c860154323849b1e3a0f3c3d38ac30eee11540378ee1074e46042b2855f159208542a1861905ce192418d834a8c933c743d287150c861a8c33182f10bb2142411588af0f65191e092850508a32e3452282150ecd0f3e02a8f1d0f4a0af41e7834b15ae231c3238ac0879f2a4c33143c5958e349456b835791be04ec596415380aa263456741518a6a0f140a98055078a194c228815114ce0cec19c895112ae0d5c32488f110610f1626d815100aa195c19a8339100a126c42989ed078a0d5443e88f513890f161e2831d079d214e24d8b2715ea290425984bb0426439c18e8cbc900b0ce440289cd138a18f44788339106318e467889c2900b01544ea46578c722b1c55f865714c2190c4788cf1157905460a8859d02a2299a329cacf06762572228c65314c10f3e53e84bb116d084e8968212878b126c1e2883104270f3c873415189b6054402a82130f4e347c4298349100a296422884bb1b2a2c9a228c34908a20d5464488c694b329f425d8c89116d20162fa880506aa263619c89d4927b1744864485380aa0544429893d0a12363c59384bb08a124f624d90e71055114624d88e314820c7408c845090fb318c6c7485380aa084c68f87a7100a0ce44e28c810ee6270a402cabf19022af43b9c5d110e517d653083391319114628081bb03420602109c66106de190c544415182a2084a1abc77312a1090e2fa80c682a30544190805508a2090c08c83210a0206ec0d0825b02f9054602a834b06da19dc26781511d450d2e1a5835714d9114641584cb06da11441ab8ea28ba700ec40241518b6a097c126826304b215dc7498e7319fe394414181fb01a605421abc34b06ae2aa2228ca89150e29b45308a8114fe144c429434b90fa0d2c57e8a88829722bc84c405580aa16cc0a543918bd617341c8823682a71144566414b927a14d42e98d5100aa054c56b814b10a1194e19d892c8ba7174c2ce8a670ba7054c02a8d510ca614d62e985348ca713f42f9812514f606ec313845907410e8e19b8a60829718dc28281250ce61754268814a87230e441d1464d8ca6193202ac055127b0cec52c405580aa21462ce893c8ecf0e9c42843cb81ea1d9a02acd5100aa0f2c6aa4a85992e2a1470c81611b9d2a1664b8cae879701546a88153098a05cc69f405582a60f2c02a4a798572031a3aac361017e258a35cce9d07010f2e282863720010e866ce8f2d0a421a2a02ac15300aa115422b83a10b6a1ae4580405594f2054c6a880550236134409287551de20f2a3aac8eb1aa10156282814b09a2070454286270c4a3b847a580550eaa44a406c80bb070609bc34085ca950b14140dd8acb08aa) (ReplayFast.packedGroup 6 0x19dc267859e8f47136c234811911de22dc05a8e2d0f46112208cc501023229cc6b548ef88d2136c47780210056241625a90d7212d23be26d85ab0b4a0454092810106da133c33b815308d63a8a2cfc16b0b3d11a626d8469116e326428380b5088d158e06b81c088d311a42b1857f804200bc01880eb0b9a26ac13785618176111a251c5450afe43b42b044698ac603ac222428986a60a2401184a308d1233e6a787a70e06224c6408808916b16ac1f3489b844601f2410c58b0b691c6645b86138aae095c23c456389b61dcc3094469909a0d4c38c8289089e15142b184688ef702ec2fc43a58c5e18b41d2881d116d17b62ab85ec8eaf0a6c15f428985122b72309c60708890a26144835514ca2aba2afc3f70afa197a235c84d14d60d4c44d83b108d61d5c3ac877b0f5e197c309855e8f171e2c4108b6e913729ac25b835290e718942f648338816116c1d242a18ba2418c15085c290430eb41d88b548f170ebc1d88b528b07031405c85828daf344c46744b58fb6095c25a46478f16053a2f6c5cd0bda170a2cfc8cd166e22d22cdccff07da3afa2c1c2bf1edd136e08a8910896b18b423c87da88fb3e6c5c3419f8816067a23cc40720c509ce58582731042142c5c04459809a020402582e6863f1644132431b920a0ec44774319a29a19fa183cb5f13c212e444d4115822a0c6c323423383023cba08ac31b0466045408c81211b96020207ec0fd070508ce08a831908b20c7c18384790a0e08cc2668385070212d471182e108fa06ea25ac1150632116423c8307063e08cc26681211e6e0c7c1c083850a0e388416f8d5b08fa1e240de447d83b643c425a90e8846738b41198b3488f3045422c831f08f211f41c2850105ce24ec84b447d88b20c7c1c2847d04aa388223ec1150242116423c831f1e6e0c7c1c08385225a0b7c6ad80d92262076c87890e912ea1b5a23cc11508b20c1c18c84cd0a0a0c7c0928b3512ba20cc4d444598632045418d8459225a14041c28307099e049459a81c112ba08cc06c445989962b5c2684399873200bc018825713710eee69b85831a950dee2eb8872863304544a68d4d06310c762828507078d0c1e08c831c822b0c6c08a4253a2a608d41418e9e822b094c56b81151b960eea093c0310592341208acd4d04a618e408a812705ce11e474c838483171634132412784a604542cd81270316257456b86390446086c183818909b611641ca837b05c211f43148afa86f704544ae82530b362b5c11183070312086c26d839508b216d412a818b0c720b6c2c2837a824f11dc323411584a6166c0c58f371c420b7c03e81890c5e16d4093811502661112093c2df05920b9c0938e210312136c314862f08ea43247a382651b6626ec1d285b70b3d166e1298f5f136a166c2628444860f16d412283068ef3178c22244db8fb6136a2e5c5cf0b69094e129831b1f25168603e85b48af3088c2da43d78af216621bfccd307d633421bdc5cb1e120dfa129cc790636094c15d82b904aa38841eb82df05ce01f4314862d209600841bd85b50b36133463e844886f7062415982b9057609241bd877918fa3a0a1bdc4450e3a1fe4510800684a70c6c4db8e2106f60b242d0891d136e3884129892893773fdc2c585ca84a726dc1298e21099626ec64449bd80fa246481c49bb98fa062418d8d3b1d0643a2129c31b04a526e61e3891920c526de18d8f36936b09544d449b39fee162c3a142a1854209ba4d5c5c50b8e02442ac49a9863e0e122d0c2bb0b5216824c5c05907990c7618e898b0701163e2c783e2934f391c6a982771cb926364c68cd6933f3a3c74683ed19c9266e7988448931b39dc1f68e7c923b0c741c2481181a60a0c156870d0d521bdc6f2477980d22042183c2c70cb60c0c1af82c70cb60c1a2c7c58f20e509ae1358779123a2d124c5c2e101f205f2478c039006e0002129c25311e122961f58ca08b4316841bf43bb809a020409382e6846711dc1dd88a4822b140c22c85e308fa0eec08a82331a0926060fd86c51f01136e26d82e09153403c73c868a8b3322a47534319863623c2129c31d070a0c64264859904a624a24b9c445084e109481048f182e60e12454ccf507da3aba323cf3705cd0f5e1eb82e6845b08b44e944ab80aa28c2250c4b714590f6644984b3066b22a419a864686a318d48b3434187b212841a042f3945212f42558a46827f0d4409f82f2915323c44db48a584660b823c0c8a5096622a22a6c14f1aed044e09181130a9907ce3c081f311dd25b626789589013202419a833f133d22ce2698c3a8df31be44e7891a8fdf18e457b4761874e086610c8b78843f088c10f42338c5e08ca30ac4b30c290ef60658760843f0ef4716821e868f0ce41a340f985fe03e222bc4570fdd1b1614186c4865f00dc197429d81a60a720fbc0e71165073e06881f6831b073c0c6479f83a2389a200c0390f3d0bf6154840085ef072c17e416782ce0bda462c0d51e991c3e06a870e8a8f034c65643ab8756151c2af43d780b2412a1a0c3d7068225b2449c893067e364a414c829024a2314687496d87ae2aba1dece2d077923961d883af11c911c6318839708e23712404c80913650d4e5698a7106a60cd4531495d8442016417342338592136c11987da88b30c6c317845908ae34124abc22712f20ce450542278686)) (q (ReplayFast.packedGroup 6 0x6ba0a5c5510295043e087811d006506be2fb80c682a7130446441218976232a08cc5530982129c447405f8f36443a011c0230b56017a011c0230ee6136a088c09b085d02f61e185748047008c08a80bd088a16cc1d240bd89b602f4011811502320a24163830f1c0a3b4c08883a50caa09146c5411989b602f428082190c722bdc08c81110242173c81484db0c722bdc2da8651074217c208cc2e105ce088408c415187b6128a0a6c78b1691051e83b8f10824b16cc2224119837e247202fc11500bd02f608a832300bf008c1d2402d8042007c2fb826f081a1722011c02d0e6e00b4011837b09b5008e01682231136008c26d821f153e3bec05e812100bd02f644d8223043e2a7c2e7854b1f820b9431480bd0b8a3c2434440bd8c720b94314862f14d20e542df9167028d017e4de891904de17dc3a1402d80be16a401640ad887a20aa016c14d0596017c0168119015a04942e681150c72244457b8111017a235c303857e829b05440164125861a00b208fc02b079a2a3208cc05f005a18e432c83670bd6417411b868706d202b4887871f20be0e4426f9028815b3b4c016c05f0046047c110821b20ba18e40a6802d0e4645a41c881250c4a17b41ca87b5221e08f478480c502660f947f0402d8596017c08a802d023e008c2f582210cba0464075843d08820f340a9834b009a02b426685988233053410d8023022a18e41c881250232189401787b5029e1aec8888f0904b619dc2cf414d804617ac08a86390bde06bc814814d0f6a417c31284df0d0d05362b0910e823f017c01182cb106a0b7a016c05f00460b2c016811f106a0b82016c2cb022a05340168d6b0681053602f82cb0cba008c10d81150c7204640a682b5072218943da910f018a096c3dc42b58bd610f411e87b50c4a08dc80a8686847b443c78480c50a4e3f820a6c21b029a102c2f6414d8442086c82e8946823317ac08c8127072218943da910f018a0f94784868c824f10f426541258722103443941198bde132a016c05f00464174165865d024a00b408c407f80fe031a08cc02320ba17342f5811502320b8c08e810f1356156401986bb1e1236cc12b85c304ca0fec0b68153119a2cdc53a8a770fce29ba092d05d024a00b60168126824b17342f5811905c604740bc810f13561aec15a826e823318a431687d0817b02f41b8881d029a0c1202fc05f0596049411e8119022a2342186c2cb1e3d08f602f8151822a1a8a092ce2b09b5046602f82c70596136c18781190cb608f4636830303be17d208cc05f058e0b2c16f8215022a21bc3bb870321e61a5202fc02302a20454165863909b6140408c8219024a017a10cc5010a3a207c59988b70062008468c41518596045426d821902a2141c64c871884330b2c18684db0a0a04960928b51043238b4170895d12510c3632e8023061a17442048d1c861b13dc32e82cb09b6049471481bb0ac63c640be84d085970cd4190865d07320cd427e830d00460f6408a8911024a08647168f4b1cc606ec43e862921620884165851d1a310f6619a83210cba31f41ccc45909b50cd608a8321066a18e402f419d8a3a083c0ce8c7480bf1c0c449805f101223443384335861a0454381889307b21c841d8806e82a30cd438188930c2a202202fc5d11dbd008e02f85af0045017e02f8115004624442e687ee80bf0a241918115074a136c08a839902a2136c01185a9022a1c0c34a805f0ec2233a1ccc49b10520f620a8c02302a2136a011c11510ca04541448323074a045442981150046169465b86610f5a1a7464e8694828f051c206887e85b309b4063402385120c8c01185b480bb174483e40238512098c02e802309b60b646bc909685b30494090898b07320f1a02ec2d909b6008c144825905ca14040df890500ba02747ca42d989b60a2416c8101022a0c8c10c8153064218e41b684cf0b1e11ac1474235a0fe14f420d84ea80470a2419185b50512098c0114147828e2472011c57705120c8c08a832104be0964126844508d202b4269863902a6008c283900080470db40118e731d2638dc7288cff050607ec11a8f590d8a1a946b388e91e4e36bc0ae8f35200637c2234c503127911662688828874b1e8c4df434ba1b20fa401885ec84a3236412888de851f0d2c147859a86d70f6c1a9c4ad1d5d0d2e75d8cfb07de3af2147c3f107d633f2011c28f06a611ac082802285b7451c4b484ec851311a426d85010c7240a414442cb91de0702164cb071ba50a2608a836d0c8e136c16482df21c60b8410a822302020444092814f05120b6c45b80b5059611641b542db89b60b24170812508d20b6c16f82231ab617441e386470aae0f9c41984db05920b8423482db05be356c11081110ba23a0c4ba428986a621341a583b105110b6e16482df044624ea165c7f10fee1fb43de87e8859311a426d811909b6191c316881d116e008431784690a020b2411182db125212d420582cb0e120f9c1e383a48597191c2bc82c989b6191c316881d116e008416582c908d204545a8894d0b62356c25a83e7078e0e942058eeb0042160c4bacf2d0be1253626d86470c5a207445b893b00fa173c1ca867e9277191c2da492985b6247616581c1096a06ec477c0a301723cb23d1c339067e2ae2323c4db022a0db43d190e305be42bc323825504b609142d582e1024a) (ReplayFast.packedGroup 6 0x8ea1d5c0e509b21e7a1ccc2f30046202a1c8c5b109550dee1bd802314490dee19b8ac086bf0cdc56742af80ce02242188f7c80b70d7c3318b7e80a7082478485af06ea014c02d85af0b520dd401083e90b5e0dd401a8259048a096c12a81a30bf643346a88797064a267c141827d055d0dd610480230451090624e850f089e09021b4c0cf11c1004e367872f092210dc009887086bf198c23e4165883242b20adcc8d1aea0d7c0ad816519290d7e6ba886118fd0d766718e8b07da3a221a8ce3d1c860fb465f4333897212b44ed432f911a127c44743259aca31bc1f68d62864310ec21c8eb08633238c48483db11f90c363fc899c85cb0b9472642438c4e090a15bc345056d0bce7a188ab06be0d7453c42f19cd210dc73742e385061b02165c1f310ae176c1cf42b78a1a228215ac50102360efc77242b38a1e0ac629990eb10d9047e32d811e842f085c30042ada1e6176c6a2427986be0e020a8c21702a1097647e88e311e61bec48442438c5618bc6c14227924a28641a28942844308844c38339143108861a18592843f12c432283db0a1e1d6a107cff7204a10ba0a9d0c304d201ac71d864903ba1a4209bc5d1081219fa08fcc6d01de362a04ec3690e3d006e00d811e8137051402ec02300b901d627d8b3305c501be7a9838080bb01d402e809d0d7201bc1b282b280df01d441f85d1033e01d404e86b90a0e01bc1c2812b0ce604dc04d8754826f141c1bb81a30cba04e40de80f11c9604bc01a84d309862eac5f3851f17f104863c084bb098228e204ed14900de027403a85d1033e141c35c8f33024218ac30f86250aa2373465b901b0cc2171c3d3840902a5048609b819f024217442048269032a090c33f4153843e083a090c21f033e141c33287a70ea61d8c09086650f4e1d8c3a9819f0a0e054c19c8220832b141c204819509dd083e0cf8227041e26244c2896f12e2375c4c142278ec61d4c090c343024108864bf898912f213744be420f8ec61d4c0cf833902a7231c0558a0b09ba283a09dc2b512f9027603a806f013a067a090c337134626944d784dd1341027628390290bf60ddc0d1865d0ab60aec68085a9043e134c61d8c2f04b209341318c0d183a2eac01d832f0506034c5df82b1013a1c343548dff0c260fa41e6811986323142037c07500de067c28385d120023b9c30e820f0232148415983830eaa026c4004119a25a10fc4d8406f8232067c2ad8121093601bc25b813b0686277c1d989e28277126c11083b31485048603a81210cca1e9c1a18753033e1744785813b033e1744773855b218601bc19b89a106a2268a090c19f00ea1744785880f0cbe1e9c3d687530d3a048409dc6b9026f078c1ba829f054e43ea090c19f00ea17447738f0b0232141c2ad843f218601bc1bd86030bfa0aa42ec838321f6170c3a38f970379046621e8074814b054c0908ad080eb04dc0cf82cb00ea126c052865d068604ec2ca81188277126c0528588826f067c03a82cb09360bcc052d0e712b2148415982b7070501d609b830d0276156c0cf82cb026e089c2ca885b00aa190c33287a706861e9438a87ad0d3a1cec3bb867506ee0ebc458825d04f217f4192860307f210e4143854700ea179c05282ac84f30b0c44c89e719c20e6478a42278cca1e9c6408226826f08f409d82cb0cca200c50e855b0bca1e9438a87ad0d3a1cec3d3877706ee216c02a83ab075e206445885fd07e60fe412e86190a92180c21c80d300760aa41c183490f620bc413c8287026e2042186c3431c6904ae0b7812b03750b2e09d8e9702760e0c741899a8277067c09d82cb0c1e17342f58db119560d8c18683910c4a195a186c61d088e3bdc51742cb833e04ec15d83830be60d9415bc30d100104ee0cf813b033e340415d85a9196e0c841659149056e111a165c38306660b2a190c55b064212bc85d42cb8b9a2bdc30f83830b8a110c79182ca874b0d1449743a1868a24e21ccc34919210dee5298351147d0dc622a8269218617643d44351876207fa1a5c54519350946472825085670ae41598189018d02ae6be80aa85b713ec16d43418aae11e219ac08d08a50c9e0308ce685c70b8c68c40c1811a0302125c1c504950c8e27b83cb21a90c863bb832306860c82191ca3514be22c4255432193e6275445889d886330fb4625430f837a07040788d9c861b036c86b82cb003a367216cd12d05b10c1619b8ad085cf22c425e8533075e143428784131ece0fca172ccc507da393a10fc65d043d0b8e046809109dd0b7e7d28540805b00b40a241138c56044c770402d805a16bc74b42cb8a0220320cfc023067500b67a1802c83333a0c0cc4145804622ba016c5cf028a18d40cf91671eae00b20cfc5af00fa152c2e7819f028a173c1a842b58672283a144c6350b9e2bda11fc337134508f64bb8339141102ae055897e846f12dc23242238a820df40f1852c8443128451f421f878a24520a2c5af088a173c31a867d0b5e173c2a5814500fa067e2d28318828b088432e89111f8201f42d7821f0b4a2a7c11f814512da067c193804f1d2e0992110c21f0b9e3c0210fc02d0c6a173c5c4814484333e7c82b419f9df62a7c1e48969033d07ae0f58ae6805b173c03e854b153e3bec10c85f7005a09bc4de421b84f635ba0ffc4b703fd08668a68742823304644f441bf9f82))) (q (q (ReplayFast.packedGroup 6 0x9d413d8e5d00a6391a048cc150ce501ee07783c4806f055400c8037199e01ec6ee8157012101ee0aa8da300f502463dd8d9680f700dc6678155003201ec04840ed803202467248d97003238240d2804d1e5e391c6a982611cbe3c0c8408e6480f700dc667815500321eea01bc15500e2058c2e08d9701de00dc03d814f023e0f9a03dc03700e205a4736820d1cde058c6cb85c101de03440aa8e6901223824103807b018a118423b822f1cce1e5c01e8389004604a410180511aa6069c1e485291cd6103c20640c5804604b203dc02303be03bc03883c51cce1e5c0a786a105d22dcc1818d890c7619542678e0905e239bc23a81bd08c2068c0ef8e65018a39a40e580d100c20524245819104de0e2401e81df1cca02140e580d100c2082c1ef80ed0d4e01ea076c2091c8e07e401883891cca02143938693191e0ee4076840f0aba103488b85811cd6397c1be8b0484171cc47bc87271efa323c142840f222e397a0a4ce69007a03440a4420780e2082a0a4d09d2091024603882070b8100de03881691cda083473781631b2e170407780d102aa3054314862d05b6354c01b835b05d20bfc16682c7078a399c1c384031cd20bc41888149006e39bc0e580d1034e0f240488e6a8623031463340918122061c7328e6f00c20c4413781919cba0a2c0c844039b4638240d383c901710e1e07783c51cce00dc03887971fee0f8c6d18e6b040638240d183c886b701c40b18d971fda1702198c023025d0c467048e6f0622399c02c8477025e1f6c1c3839507ba39ac39884d90e82100a188c3891bd20f7216dc07102d239b410681631b2e1704068806102aa0c447f381d91c1202140ef8e65018a01440458e6f039603bc17482cd058e236c094812f070e068c16d847704de3974145833103222b5426c8e6b073639a417887970d31064619880850a220cc4042819106b61b8c28a43118c5a18a418843758a2e38221b4ce6b01122312188cc1502aa319c2e0427d81fe39c2106ce1d0832333a0d0ce0909aa06846ee420782aa368a0a4cda31c1102e67fb8e6a816b07140e38e090f42377204cc1751bb9006606d80dd1aa6333c05a9057003239c406e8ccf1c3a036c6a980df1cbe032435286a70d521cfc35880b9029201b4736827d1b2e0264737820d204a399c2c5820721b20e1c735841108660ffa106cccf00c2020c3cb82f108ee016446283691cca39741068e470f9a3f7c20781a3034e3bec88a8e08841b15c41ba4099999e01b473680370a7a03fc3cb80590c0e111420787cd0132391c13a857106ea3972036c3f107de399c0368e688293052473683f107de06c473340b9803239c406d8e1d0172072c0e481c5038e39bc7328e091bba0c4484641b1a04a39a205cc0df1cbe036c6a980dd199e006473880b50172106c1068e6d0d561bb470e840f0c0e111429781b10fc5106e493839784ea16fc72e40b99cd602e41cb8e688173083473686a50e5e006473880dd199e018406d8d530106387406f8e5f017210c470a8e91118a12142bb8e651cde40b434284430a550e5e73580191ce2037466780db1aa601b4303858b1cce1dec756855b00a9083600c8e711c3a036c6a980df1cbe052413e8d9701fe083213ec6a70d6209f43ee41498396072473781491cc9083673486ab0dda02d400c8e7101ba333c0308e1d01b6354c06f8e5f019202e4106843105e239ac29e814903523994704837920cd08363528083118a39940a48e6f002637740b89032816b03746678e1d0172082a00cc0dd199e036c6a980371c3a032400c820d1cde0e5c3cb80b500f210660aa85c102c63e9c6cb40b5872e39a421c820d1cde037c72f828701ba333c03080db1aa6020c70e80c90d4a02d43c381c51c110e5e1068e6f0032399c06f8e5f050e0374667806101b6354c01b8e1d072e3fdc73584350822465470480b520ad083600c80df1cbe0a1c06e8ccf00c2036c6a980370106387406480b90876072c3f586a9041a1e5c7d5839781ba02e40aa90430b8108366678e1d0fc2082e0aa85c102c6106a05ac6a70d621a9400c8e6701be397c14380dd199e018406d8d53006e020c70e80c9016a23143c38e65038e377407b87d7082239ac0f2c4e7034102d605c80bb016a10e421a8e691cd63aac27388151ded006606f8e5f050e0374667806101b6354c01b80831c3a032460a90251cd210e420c8e6d07de2b7c35286a70d5a23143c386b10e2239940e581c5038e39bc7048ddd0032391c7ef827b03c9006606e8019030a368a00cc0f701ba02e405a853901f20c0450d8397041a082c00c84e508bd10668128e690872037c72f828701ba333c03080db1aa600dc0418e1d019202e420c87eb0d523eac47481550b82106e8198d968833387406d80df01ba02e460a81cb039207140e38e6f1cca38246ee83e51e32368c27084e5207642346dc856b04c9051e3ab8146832f065c22e8e3a88271be446c89510206288a205c8a30d22259a0dfc1bf0bf10fe65708337004629721f9c4171dd202cc2228f4b078e398c7b890dc87b3034480e43cd89ce10321e5c6b506861f721e4c38b08220bd467b8096878b11dc5bb43c385d204f433483e70786098c7f88d091c86058c6de43c38cd237f21d9d0d712820702043c08720a908ee1308cf90af60924667407f92a601fa019c03311b6) (ReplayFast.packedGroup 6 0x37740ec8a20818339a400c80c10412333c70684471cde03e487b8d528413030473480031b2e00dc03880d102921a9435586ed03ea068c0d68d531c1602dc27387971cde004c8468ddc83eb006422381eb806e14bc29e81f1039639ba0a4c00311d2365a060ce690006365c01b8e0901ca06940e280c1199e00e406881eb0dd61ba435486df00f2063c0a4879683d739a40608ccf01a2000c6cb8e09038a069401b801903e206de29784468183382400180191c1a111c737853f0182354c02481bb0141055e0018d97034a039401b8e6d02ae405c66781ab809e399a0d3c0031b2e103c20e816d8f8a354a042c0191442000c6cb86e11fd6021472f8733053216f2042c0031b2e03940e286e1031e135400c8a2102da39c401b811b1cca0a7c0428e69073643f42a883e8810b07140428067087201920b6c03705360a9c72f811b1cc9013e1ca804f10d1055e0018d9701a2059c73390251dd239a426a83ef0a2d050e0e280031b2e03946ee8143199e034420081670dc2399c0c7814989aa3ba20a1c003093606046ee8d9701ca00dc79d8e67202e1b1c3678eb502633fdc734411b81aa3f5207cc52f1c3a020c21b80670006365c01b8019039603340d6901d03e209fc3758a210da607646ee84911b3503060018d97007e020c21b80670a5e00dc07281d10356387406687690fea4074374827f0dbe063c7f584d504ce10343298e5c81731f3c5b49016815f124404c8da31bb9004600c808f0ed639bc0018d97006e38743a380d5039638240d284d903e238c43e140058006365c01b801900220de46a981f5000a0da43734099890a124404c8e6c814705d48214051807a2b7a001c19f015e399c0018d531c3a06cc70481c5018214040d1852f006e006460a8051199e00f406881f10dd61aa403c83f1205239b4224842d20fd01460018d530366382402881a3018200641238e6d010205b46ee80a301ce14bc60a841d085a39ac7778e6f09b2121c219879e815f000c025cd791aa5010e3c4907e8007012c7048e1d0006333c0218e67018230540578e6d08ee41fc213856d078d02be04680cb034614bc01b8019204a39a41f787e10d4e1aac35886ed03e238440e48e6f1cca1d1c3a68e5d077a397a025c093018214044a540038086399c79d811b0006082c73440038086399c0ab8ddd034600dc060852f009638742aa86e90d621bac36981c71e76046c00c820d1cda140424481430006025c20783c7194e1122029ce71050e397a021c0430097033470e40438182012c6ee8043034614bc01b80191c3a071c2aa87f50dd21ac404b840f08921f7c0298e5e8097012c7368043018214040d1852f006e006460a80ef02e23e947378e1d039607c437486b1012e103c3ec404b874e03042808c15093602e46ee80af01f2333c025816d11ea090c23d40f99c120304297803707e21f8435586ed0ed23872057c0b91bba03bc0d181d91c3a02bc73483eb071203e42088e6b0262333c17d88231cdd04c60b68da281f3010c01b811f0a52333c230804a815f387404680b91bba03bc02181a3018214bc01b8c15015e103c04b86b50dda07c40e581c91cde399478c903501f20c0408b8cd520e60f4c11640af9c3a010c0d180c10a5e00dc0db80970d5e1ad439f86ed03e202bc0e58e6f1d56411c73540b98262122473480c10086068c29780370172025c0a486b48173104405c41318182126c10980430346069c39a86b50262025c734840f036f10447358ef90182006460a8b590891069e0d180c10a5e00dc0a4c6ed0aaa3872098c38907d6010c297803707ba385405784391cd639c470e87f500160e5c72f411f8fc2032c832410f84fe031a025c0ef009605b419840c19c3a006413a87f305b609bc08f810f01821e5c166811d8b4e0f9a087c26f1cce0064207829105fe354a060c275006e047c0988115021e05c46ee82db06f600643f98ccf01a209bc733811d01822c4c0f5894e823b00dc02a855b0b4646141f383891cd1043e36b8876818309bc73380c107120822060c131029209d4266811d006e00643f98ccf04de399c01e80d100f21a9c39386a50e7e047c24d8101076a113c2338751057a043c7348ff71cd6069c70480c1036e09ac219876c836f39a460a8e6f07ce1b642c341a78e7e1b3c7ad82f50c9e1252087c14904ea133401b80190fe6333c1378e67007a034403c86a50e7e04c416d80131cde3f3c26a84f90ffe36dc73581a9080a3824087808501ce07e41934131823e006413a87f3199e03441378e67007a0b6c0a48037026204b40b88ddd038e0f8c7348797071201e41bd86a50d4e124436e873f0e4e39bc223840f076e156c02a852b1f9e077426a8e091d421ffc0d38e6b036b10746a9411f84ea091c66780d1036a06dc08f41b5836a09bc7338275048e333c01e81a305b600dc00c8d5322620bfc04b86b30d521f843cb82cd0b4e111c86c8507085d06d660a81b520520b3217fc019081e10446d88561144239aa16dc2750292132a166c01908950b1e1fe840f088d09be1378275829239b4415801922bd09be1378427084a0242137c14909960f1c2d68444841b05e4039420b80b23ecc1c985a507d10826734838b017105260a482078032111a0efd0591cbd064613d821882af05b479d41498a06047e00c8c15206100de01b8e1c80a7)) (q (ReplayFast.packedGroup 6 0x5060278e6b0716000c6cb8045006e0ed4392872b0e7e1b341fe810d09aa068c0d288811c1103061d380c08263104428c40b5809e39ac04480731cda020c73281c90526014466783a70006365c05a83eb1cd203046a980cd0822047e7bb86bc818339940398e6d1cde000c29d82610906397c1be83e706f216ac50f40b5809e39ac04480731cda020c73281c90526014466780b501aa021205ac04f1cd602240e4829300a2333c1c580031b2e118c0228f7d0e520ed4043c40f0822035c6a9405180c20fc40688f3900a1020e0398e6d1cde013c73580031b2e00640f188a31cba020c733804508c60e2c05a8ccf00c20fc406880510d4a1a9c354873f0e4e0ed42088d5301161dac73880870faa07140e381a0816b000c6cb80731cda020c73384631cde013c7358037003202d4738838f0ed6354c04684110a32039470440b58006365c0418e67008a39bc0f18019114639740278e6b051a02d43a6808d011638240dc8aa51aa61f1c2089194816b013c7358e5d1cce000c6cb8e5f04b6391c0fe8fa90e0a1c1c6a9874909ae103c06b40839cde020c66781e30032228c72e825b04c2391c72f80d503fa000c6cb80191f121c142fd8fe51aa5020e0398e6d0106025e1f781b0810703440018d97007239bc0f18019114639740398e6d15be1a9c3588d791aa606b404a83bd134e095472f407380e639bc0278e6b010639a421880670112000c6cb8019182a14f4223844b081e025c3cb80b50c22181c72f8e7101aa0a1c35e86b10f8a21746a940979cde14f413740739cde000c6cb8037003203040398ccf0072034403c86a70d6214f4223840f085205b2039c019018201cc0ba8ddd009e39ac0418e690862000c6cb853d088e103c2148d53019a06b40858097030e06e43fe40c1809e39ac0418e69071a10c4733811f07be14f406080d101aa397c3fc823a8183013c73580831cd210c41c68e670a7a030437486d10d4e000c6cb804500ce022401b801900f2333c05a86bd04fe04c46ee80e30282050c04580c70b3a07747328e09069e3e3a0a1c019006e000c6cb8e67008a013c73580831cd210c41c6853d01821a9c03c8ccf00ce022405a86bd04fe04c46ee8447089617542078d53085e06b408585070ffa025a098c1e102ea20ea08fc04f1cd6020c734838d08621cc429e80c18e4e1d040018d97008a013c7358019088e103c1fe83b709aa156c02a8524810700640018082812313c429240838a7a111c22583e307ce073427c878500ef169c265404f9fee02446a98e1d0006365c0d680771cce011402780370182103c0418ccf0f2e047a065c03700c601843e98ddd02ea333a048c091019503b60768ddc819738740278019182a030477c81311f2d02e6667808584c2397a03bc04f1fee069a027c003009e354c03b804901720214733841f031902160a181a301720e6c0658e09010a39bc0e880031b2e03940278d531cda00dc80b86c70dba063c26a8dc28287013c6a98077009200640a140b9809e354c03b8049003202e40a1c41d014102e60428e6f1cda39a403b80031b2e032c70480e5006e068c05c81aa80ef021473783fb199e01dc0688e1c810b021402781b48123108c2108090810b000c6cb81571cce032c704804f1aa639b404280210092103466784d507e2145c70e408582ae399c0278d53003202840d18e1d0006365c73680cb1c12039401b90170d9602140f0814282af013c6a980192251032e0278d53019639bc20e83fb1c3a035c66780d100ed032e20e84e703ba0f340178f2c809f39b40018d97007e387406681ad009e39bc0658e0909ce3ba4733846303ca3774162852f0351032e70e804f1cde000c6cb81ad1cda050c0f080850d96055a042c6eb0109013e1fd80cb0006365c01f8e6d006e006460a80cd039606b4298903f03e2103c02786eb1cce3de43e781651cd1032e66780cb00ed059677c844902632d64223407780ee39aa059c0031b2e07641ba8e1c80ef006403b8447182a059203bce6d0006365c6678039006e01dc352872f0166399c3e781308167082c00c80b2845b3e6403c420b999e082c7238037003217ec308843d0c0e397c73882871e4e1ab438886f32252354a105c019182a15c4116860d041619ca116c0190892000c6cb840f0852354c11681ad1c3908b606580031b2e00e401b9036841b391c13d8e5f0006365c01f80370c2209842228ccf081e032c81b420b884a111c0f5c4fd078d06361ca88671df1025e03180031b2e00fc01b8019012e46540c6827f0b3a39920e6c3e70472149a0dbc1eb1c39069e20b80c11c39047609c88808217000c6cb81ad007e00dc6ee80e3038e03e408586cb021a11840d3840f0f8a030c357852f093a1cfc73684cb14aa1ffc734811d1f45069e6ee80f9038e000c6cb8037034e399c20880c30a5e081a0d3cddd00063cec81281811cd238346fb410b8006365c0d680cd006e006435986eb0f8a155420781b681f3000c6cb80e3035a00fc01b8de70da23bd47a483cb0215020e20783fb082e10740d38e671aa61acc35a86b10106033436586d30dda07347048ff701f1073606680031b2e06b40f5849b006e03943b4824b0db6118465181cd1bba05d426640f981f2077427383e48413379c6ee40f99cd2019c0018d97006e006473782f1039602bc35e8d9b04fe) (ReplayFast.packedGroup 6 0x1140278e6b001210cc0e58509011200dc667806107b23df40d186a9110201e4275879708b60f8a017c02b003a14fc29780070006365c0028e67008a013c73580090866072c044803701c60b1435f81a3092239a41f1802f073a138a00ec019003a112a01cc2ef015e0822013c0d101aa02e200ec0051cce013c73580031b2e00dc60a801d03b236c46ee80e30262354c215802701aa077a013c0031b2e038c031840f000e013c73580051cce0e2c00484330396142404480370d7e1af424887411cd20ff41f183e70a16144c22b883716d5007601580070006365c0028e67008a013c73580090866072c0448037007200740258051004e333c0308f7d0d5201e43cb807707cd009e013869b1aa5014606a81e703d2397c15d8af8809700e4002801d12c2012c06a81ed1cbe0aec4a4404b806e001401580cb000e013c7358e670716000c6cb8045001210cc0e5808900323df435e86cb0e820434070819b09aa0b1a013c02b000e0014733804f1cd6002421981cb0112000c6cb80cd035a1044065811e803b399c0278e6b0006365c01b8019167a2c0c0cd8027003a0384050806c807300140018039170a3b8201cc02b0032111c63d84ca8057001c0278e6b000a399c0048433039602240018d97003230547368051199e00ac704808d0072135403981d9018e012c2b08fa310ba0472025ce6d000a399c0278e6b0006365c23180090056382404484330396001c0288ccf00e6076407b803909aa220452281a30a6200dc60a8ec3042640a41308e5f01aa407443188430556205a01cce6d0006365c0278e6b00120014733802b1c12022421981cb000e0144667838b00e6012c17b87650e8200e2025c1d90a12013c60a84851e3239a41f183e7073a1c0441882ce8073021c1fe402b81ca069426c851b002318243e14007800a399c0048509009e39ac0018d97003209fc0088007199e004c73483e307ce00ac1ce80c7007239b4039914f0b56118c0ec8e0909e6136447d8b648073001c66780110032004c73483e30042020413f802b018e013c7358c1502ea00e4704810b03b6354c73282850526397c73880430ff100e60038ccf0012004400c80131cd20f8c010808102ea3774053804f1cd60014733838b0006365c01b81a509b207dc3e187450dba0bd4373840f03e9004e0048003015e124404c80ec800f01c4002804f0032004c3cb83e70072162c0038448802700140388083014e09fc0018d971cce01140048037003201e435586ed002639a41f1802b073a031c029817d009606dc83d81a30046104a025c44708ae1332009c0370006365c02280a700f21a9413f804f1cd610cc00c884f002615dc6ee804b1cbe014c042860b0bf206fc02a40859ce2177c01c823080a7013c73581d91c3e02ca008c0a70006365c0028e67008a013c7358037002237740298ccf010a39a43cb822c810b09fc00c83e307ce00ac7bf8e650b160a4c7384083999e399c00480031b2e00dc73681850a62118c1f888dd13ba2362029c0111bba0214025c019050a0a041438e651cba39c404790448023013c73580051cce0e2c0018d97001210cc6f386d10e82012c66780f91aa6014c72f80390021014e024804f1cd6036420783fe8023013c7358019050a0a041438e651cba39c4008852f0895012e77a86ab029100e6308860700a500160028ddd001200e407c804a807312440d84005800a333c0418e0903b2023406880031b2e00e40278e6b001210cc0e58089006e00640878faa8107333c0018d97009e39ac46a8008800b020c0278e6b001210cc0018d971e7605d47368531011600141d58e08800b02340d880091e7605d473685310106013c73584330396022401b801900ce096c1308e471cbe0354002901d1cca0a1c8228e70811712140d840838006365c0d181ad016e354a004c04f1cd600242188e69086a09f2039c0031b2e39b4231804f1cd600dc6ee818101c63cbc036c1311aa500260048e7100e639b404b806d199e022c0418e65039239bc0278e6b0112000c00c80b51cce3cec0c081e1204a1a447348e5d0516019c361871104b6098472385371cbd02d60048e7100e639b404b83eb01fe39a204bc0091ce2020c73281c900e639b4737804f1cd602240018d9700320304667803901a22b7c0a086ab05161bb4348809703ba354c70481a502ce02d2060c0091ce2020c732808b023603041428084823701cc0338e691cda000c6cb902507c6399c8a784631095022e73780730006033406a8d531cbe022c03481e1046503060048e71010639940e4804f1cd6022400c87870dce025c6a980490182068c04f40c18392013c73580890f0e1b9c01b901d023614bc3fc8e5e812f07240018d97006e06b408d81ef1cbe0ddc0054009810639940e480731cda013c73580890006365c01b85d90526002473380c11aa600fc06681ad012e05048128e6900ce0e3438d90a304761b9c08d8e5e828301840a040978012399c0398e6d0286025c66741438182354c0018d97035a03340048e670106399414981c9009e39ac0448037204a39a403386bd203a1ac4297825b041a1f720a0cf3915bd030600480b59af2399a004c0831cca0a4c0e480731cda013c73580890006365c01b83a708c6014466780b500c600240338ddd1cd204c46a980c10282103c16e8a451095)))) (q (q (q (ReplayFast.packedGroup 6 0x18a408082e11de6293c2d883910df6296a01cc039012a0124109866b0c52040417083130b6616c404b8105003206140c08f190139025e491891b123e0ec45904039812a113c024821308c2004c335862902020b8431d85ab1de60b0c08481070b6616c472c887b059600e42a28fcc812b0124109866b0c5204041708846809319ac314810105c2012404b85b30b6229341bd80951491025e02481070b6616c41bd809911ee23e404ac3b102fd012604a8097020e026423080490b6616c4481831b043d025e009866b0c5204041708313015612742878097003204f4053c0fb1d6d025e080809721c2125a04ec69b15490256227866b0c52040417085db012a02ac24e82410a1e006433c8097826a060204ac107013216c402486fb010e2402009c09d0b660c4c04b80a7015e042449885ab002602c4335862902020b8405985b1012902ce31d892d02a22432057c097015e029c18983a4812f02c405785b3013a0c4c109809715162a44008808714f9025e10985b3013202c4053809d0626041c45c8097117502c605780a70b560c4c5478107013222fa057c0a7020219ac31385ab0626343c0578345126902be335862702020c4c86a87091a1e029c2d9809d0c7635f448785db056e3c1a053c5b3013a19ac314810105c218ec31385ab1de60c4c4ff8a010bb6029c38490d512563c1a053c3130cd618a408082e113f20c4c2d5866b0c520b844ff89fb13ee1bec051c5b113f902861d88ea6813b3bcc335862902020b841898a0307423bcc335862902020b841898a030c4e343c04c88c315290266189886b1f26060a04bc10702020c4c04b88c110d60d242a18180812f143c24e82b0812b27f40848932811f096403e408b82d2057c64f40899c7a32e40b08dd2810f129415940859d2a2c22036c8eb00b9012e011804a8067223c0248033111a01b43be8759107101b61d891810b56225a019c0490b66226426285ab104a225c44282c3006601b43ba9181074e178c313833d1e262222036c64b0a8a1dfc1a5889d000a1a5c44840338b56225c32583db0a8a131444583af10322c843ba877d113a1c543bf873d0ca21bbc1fa8f130bba177c444806d00661b22024c8510091020e42083af076209444af81031465020602c820302522bfc2b380f280f7144c76840798ece0e1203bc1fb04a5015601d8faa806b03bc16f40338c9e04fa015c2d30a69007e1a2892c800f0f6c25683c2800b001428e8cd8800b1474002801f1d0606540ce4005833e001428e881f0ede001c27a802b0d16189c4aa402b800a207c00382a714ad001628e868d000a342c3138e3903b6080427a86270c3a256411a80b10b9a0a92003c51d09ea03d400380050bfe067401980c512b213240154033833208ba015c023000e067427a851d000a17fc07a8959098e0d3423685a0800f256428e84f5000e189c30e84eb046a02c4002851d09ea17fc2db89650891001e27a851d000e342c01584eb1c7209b419a85b715ee408431a85b48057342c003851d0d16068c4ac824709ea03d4002881f0c4218ac317845508b6335401981db0366459c40a8069018e0d6423880c90b9e16e402a802b099e008c1d99107006a0c5c4cf832505ca0bf404a86af0dfe3ea466d40338c42342c28e84f509de16dc57b402b82f6045c0b88032803f17bc002c19f0a3a00141c1868b0d1a0a6c06f802a800b17cc28e84f5000a1bc44768d0b0b9602c2002c07712b2207c1b1836514ae1d5406f838502f61a04002896d0b6e3d5a002c4f50eaa036c0de807709d2045428e85bb01be2ccc40d86331a2a0014318801f05a101de3aa8959103e0d8c28e836514ae037c1c2817b0f6601ce19484ce80db22c41d7874f0829014e6f9802c80a30cdc024404f868a0062025c0190686221a024c023003101167308afe8087176c1a587930bf900e6209839f07b621e201bc17100f500c612e8906805f06f417587888057189c16c402788aa065c1b88c1b0ab100761b3809d229500664418339113d005601880210451004e49b85db126900460118305147100260aa84be800f147468582a70d1500161c280fd065604ba001ce1d0056001c0028e670012072c0278e6b0006365c01b801d0022004c6a980cd08221f1402886b30d5e1ac428586d3002a00bc6f380611cd2377466781d90145004e00e802b000e001400481cb009e39ac0018d97003239a401382af00261b4c01c87968027001c0018d97000a399c02280090396013c7358037004e0abc7bc86a9002500460088007009e39ac0028e670716000c6cb8045001210cc0e580370092354c00c8e69004e0abc0178f790d521d041fe83ad002701e470a8013199d006600c8c15008501261c584110f8a33dc1fe404387c600843c4905b0f12111c57b80a0805f001c0278e6b001210cc0e5808900ce009c35e401d8022013c73580051cce0e2c00480031b2e382426c87c30dca1d2417a840f08220eb46a98517199e0b744d682068023000c6cb80051cce0114004804f1cd600dc00e8e0901ca069426c80110219007601580051cce00240e5804f1cd6000c6cb8037182a007429780511aa600bc0688ccf0092010a017c0370006365c0278e6b0012072c0028e67003a14bc0288d53005600bc6ee82ef0095014620880c2809700ac29f852f000e000c6cb80051cce) (ReplayFast.packedGroup 6 0x3f607e8be08207187c3368db481fb2e840ae8bf281f710d4364405980b23eca07bcb9d174e15ec5d740f3804614d2070c5071be60efc112821d08a21f0205ec2250179032628385d1035e16fc0884011896e004205fc4ff003502960118af7100d017e014814480af0ebc41388b0805303dc011802910b20cea014c0f7005200b407080fb06ca067c280880100ae435a014c023067600a407b802d04aa20fa014c05f01ee00b410e822501f60d8405f80a5042a16bc01440a58c6a008c7ab85050e4615cc2b4848101e6357a014c023014a19943d387ad0f5e1a743b880290192200a014c71300520b0c42d40fb81ee32c401640a582420cdc052405f833e03dc1448023067603dc42c802d01c2017c7038681196103e60de8a99038103de47580ec81eb1a24220896281c303d407085230eaa0e0c1c0913f12a50386070802305720e0c1b0805d079d03d6070881b01db0174072c023079d038631a80e122ce067a070c5d70ade00b206cc155078a153200ec6070039031601180c5149502f605e802c819741fc1eb40c9976202aa062c33715b1030e06186610c7e19040628337067a2abc7908ad8818b198406180230c7e19045258f21004625ea061c02306de19843208a4f068627aa008c4bd002100e630f86351f39005e01c8016818300e41ec40558072015205cc039127d02d601c8c8a816700e414e40b180722312032c03900c902be01c8faa814f00e48cc40a380724562050c0390fc9026601c8692812f00e435e408780723df2041c0390f6d010e6bb817d008501ee262801280db01b4011813a80db0d0c11f40518706402a025cccd0259012631b8633099d00fe0b181ad007e072c102833f1f41010e028804a8073008c34740278046009c02188c6804f01240cf803900ba0c2c055802706de1ebc3b887ad0e761e9c3a5877706860ce411e82e7140d009e0118347007201741a18049061602ac0138339141e1434185863d0e2e281a013c0490a06010c6db80268093008c024834301560ce44ab8565141901260218023118d010e036803980462812018c637105622ca014c33705ae255c083804a803f2f3c3394013865216cc011801f0626004c0518029003e3bcc1898013140601ec4fd804313ed004e00f801300620062009c01f00f6004c2d58ef3062600e4527802b146100e618985ab002601ec0148049027a00ac1898039010602aa01cc1550a1e00e2041c2130c99012603d801f0cf60d54506402b82aa04f4015402980460264014801f00f6004c2d583131402006409e823100570f6c25683e71bfa3f9c6de4029803e008c526401f8686007c16985b31d01007e03d801f074e00a42ed802b0132007c2fd82d31de6012428485b10106025c043805b0426245a043c5b10cd6189c04340979de60b4c00f8099009216c404185fb1a3e16ac7768509005201ec33586270a260f6c1a988ff010f0fcc27540838a12020c02d84ff03d5020e18e832309f20f1a024c0490b622122024c07b005221b43df87830eba01242ed801f0bf619ac31d85ab0b623bb468f819307b608ac34f861709321cb4759902d1d610126014801f074e01ec0bf85ab003e3bb404c807b06260e8c2d888bd06d62a5a015d1810eea1ddc76d87951be900a62fd801f12e63e4c01485ab003e3bb40098ef3062602646d58fe71d5e05ac18c4029813219ac31382d304263bcc46984fd0e121784094802900f1007e0248ef30626007c54d807b0cd6189c2d583a307b600ac252849f154204cc54a402b87ce3aba00fc5b100920c4c679831300f601240158083010e2a0c109801e810f029c03d402b80562a5c0438a9d0426242a041c07b07b6176c024866b0c760c4c59081510d060ec428989951b8e2642024c07b012e16c404180af010e212404b808300f619ac31380af010e17ec1698ef301423b441a280490a1a11ec6e3850512d502be1bd80a78a1e3b4204bcef306be16c404182c30bf60b4c03d866b0c4a189c2d58ef3012e14bc03d866b0c4e3bcc5bf80a10ef20122050c4b10141025e1ed84a50a5e0f9c38e84451d8214ac2f18ecd012e142c1d890c3170d02764c6837f07e20fbc73a4095812a3b3c76483ed1a21025604a8ec507de341a04ac3eb07e23432041c5ab1f26020c2d882c31afa0dec169807b0cd6189c109813312b6347c169844f068a0b0468b891281070f9c1eb407b804616ac40240138cd618a42d5810105c2004c40240318cce19aa009c5b3002600c4335862902020b843138ef300921c248158444809328dc5b085b116ba2d6c10b89da802700c4335862902020b842d985b1002601241c88a230462435403d8a26809319ac31482e10c4e16ac77983db00921c2486a847f015614944958eed094a3b32024ca43147e010c51d40138b6216cc0188013020219ac31286270b563bcc1618049010640ac0088095012f025c5b885450c3604dc5b34097810e2db409b85450c362d8a04acb270462347c16a82ac81070494024c5b10b6619ac314810105c2189c779821307aa012472c81f3082621040418b2110ad0126080866b0c4e0f5410985b10b6618a4170863b0b563bcc02482cb082621040a88874809313fc33586271de60c4c0c081851e32098411184091f8500e625480a6806311840248107007216ac77985b1013200c2024c0390cd6)) (q (ReplayFast.packedGroup 6 0x1bdc0638f8305462e7201bc6350c66008400785b50aee03cc01b80930c6a18cc010800f0b6a15dc01b902501e6003c31a8633004216d42bb80370b16164401f83f10c3e19b406f809f1f2e170a01fc00b185e317c60e807713021bd45df874101b63e5c453844918ae312c01dc40f09ad00de079800b0c6a18dc05080e7019d003e31a86330b6a010401f80370a1200340078021001615dc028838504ca300c5f98c27063e30fc7d882a3007603440e58287064203a407e80ae80a3002c126808700a230045f88c3318262f7c21d8f870105014603080d300a22fb46088bff17b6072c21d8065014605747ee405180a210ec2198c2118b626047cb8bc280a3034c0288bef17b20754053405181a6072c0538c2117ba0a1c0414041807e0034010800b2036062c020800b009220fc1b64041862a012201fc0370a12187434386350c66346a01bc00d001e008431986370c7200fc020803700be014429e84d308962b94422405181e6002c31a861d0c6618dc6078687186216d400a858d0aee314c60f83ed130231347b98bc080830034010800b0c6a18cc05d829f0546112c29e85b5181e30c460f8c250aee1e3201fc021001618cc31b82e91f62099418a82f909a614f46188bfb183e1e445f44037801618d43198037007e303c6188bfb0b6a09342bb8c1f1f063d643528f2711d205745eb816f17d100fe319863703c614f41ab8372806f002c1c28c3d03c60dca007cb990f9614f45d6800f039618d431985b50aee00845cd800b173e2e744c080b5172210cc7cb8ba8801b0104006802117362e8c0058b9f00e215dc5cc81c9001e2e744c080b51722036c7cb844b175214f42198bac801f09345d0400d806e01040388577004200fc02887cb0a5e14f4006817d0091003600583830c3a188c126830920160554034800d01a63c9c35286ab1eb21bb47c18c1f17de305c0eb800e801b002c6148bf1182600345ef40518202002c30e86230162164418f830900d20142058c00b01e601240aa817b031602c41f68c368163002c0588c2d0172311a058c00b016230a45f88c3317be10e414980828163018479386a5017231045fa8c4f087202c205cc6350c6e18e41e38fd9085224840d18f270d4e1ac401d8fdf1772421c5d9403f8c66010431b84cf01e600dc01d804100e20084005815502ee05c418f818b007e30dc1f68c411856313c5fa81c9017100fe31a8637078e10a409c819e806f01040388021001618d431b86391802301414280f301de30241f68c07078e3f6420b842918162ed421880ff17b600dc5e4803f02aa1b240e48bec807f3e94607803f17d903fe0058c01050a18d431c81d3128a1b242478bc881df002c60080d30b220c7c5ff808717b60ea40ae8bec810f18cc31b8177099d010604380710aee008400586350c6e03cc05080411756033e6178c5107da312c1e38429177e30ec4c0824d18390106079800b0c6a18dc0738b9f17462e9c142806707d62e941e384170852103c5d48b9108620104067827b1ec207245cc40e781e6002c31a86330c6e0fc41f78c47185a0f1c214840f177a09ec10c8155060d02865cd8c0907de3032043c02101e6021c5cd8093981a0fc48128c06810f01c431a80f30b22162c2bb8637010e024c22483c701b6028406fc00b173e0fc461540938cde19b4049820e8143027c1f88b9d13022e4204fcc1913022eea049cf970cda187c2e14087801601c430e858b0d1216442bb8bab185e311462f8c1d00c2034c142915313021bd437b8bbf0e82036c7cb88a70892315c625840f071610d41fe80a1010e135462e81c30a59004607986370022239a038c6350c6616d2034c155001605ec0bb8b93179a2f2c5e8846f1789008612c8021186a18d431b86390da900865d0803d004230fc0058c270c6618dc122800300d203cc1f88c3b1fee132c2678c390a7a055421a8c3d17e6072c05940698c6a187c30e8633154d008600a8ba1186e005e1f680f2802b18d43198820801703bc005866d0cde1f7c10783e3012618d431c8015002d002e12f8c3701e60fb412f80710016041c3088fbb00d23a0c2078021043201e661a8429176d012e3198dde80430554025400b84aa0424130800b07c63fdc81283e7004215dc00b8b9117362e945d490d7081e092407f8b9d175e454c50886f4802f002c812801707c6008406f866f0c6618dc336825f0c221f7c0b9820f013e01e40aa86771bb101e60d1852f17e6037c0e7837702060afa00bc03d0076301a005c26101be041c079866f0c6a18cc31b825f0c223eec14d806900161fe474183810a5e01e47bf81e303b6133c0be861302aa262c00b8bbd17220fb45dd40178c6a18dc741861313163c340e180f30c3e3e5c79a82a1034607e400b8ba718122fdc2e98be4802f042c5cd8ba5175a2e545cb8389008e039c00b410b87da301c42f8bf482130424049826102160a54083866f0cda083c7fb879d07ce1eac741410b852a041c33786350c6618dc33680df04be184415f8fbb00d21fe474185bf00f20e0421784cf1efe042a00bc491002d042e0be825713150426084827704be308a084c25f1805041e31c880a820b30f42488be08097012c08240ef84be09845d0404b97422fcc33786370cda18e407e816303b2007c077804a820b2fcc337866d174203f40b19033003d) (ReplayFast.packedGroup 6 0x9e2fd80270346140401a870b007600e4779852f04be22d40798085012a1504224868501b60a3c01e870f06a20ccc1974035804e14040d1870b007600e4779852f0906048c01a90d7062e097c12688b501e600f4042809d012a1504342828f0e1e0d4416482ed132612b444240278046009a01fc03f008201141388e5307de3952022ce8707de0d72020c03f07e20fb41ae82711cad00fe020803f04e2338c1f58cde8083331c1388cdc807b021401e8041198e09ec6384041807e09ec63b83eb18e500fe66483eb199500f601e83f107da086c72b403d9a820fbc729827b1ad100ee1318ef2807309647794037800a14842054021859200841a840339302031425683ba803b3bcc18b832d003900c64f789e5000e265a013c013100d007e0198894803b007427f84270019007677980230b62098c32885b3078e112406d801d1ab2008c2d88651003d00860b08cba803b398c0a78013003a056c24640098012029200fc0090089007600480808037002476f401580122bda007c00920fd003600486728017067c007800d00160a24222400f8016003c00680150b4a0efc40981130bae038420380eb06821c74064867e802b00241df85d701e60ad421f808f009a032c4d983e68023231c3fd8c9d1009003e007806d001601f41d3854b00a6008c0798957096e11cc0ff400f8016152c029805f00fa0e9c016800d004603cc204806b05420844007844d107a19843d389570ea608da007c00904d2161409b400d8b5e002e04d80ed0e05002600880f3001e0034004800b0c6a18dc61f8c27050e005461b83eb186a006c12d83c70bf6300c20788ad00f10056004800d0c3a19b4127814b07cd003e004800f04c600540ba804a801f003c00a401b801a0072007c01b0012098c025800904b6098c00f800f1805007e00481791875003e0048027001e0554127826301e6067c0d18021001a19bc3368c3f17c230f461a801f00062fcc143806303aa10ec02380e303f60354032809701321b2c80c40278cde07040cf40218016309a00ec0090c3a18cc1278038802b00241318c3a801b0034008c2630011003e31a86371ee50036006800901ba4512006c00901ba181c0058c270c6a18cc079844904b600542da8c03186e093c2bb800313023e0c5db80790dfa3cbc7cb838907d61ce461c8c3b086214f40ba810507c10026010800f0022003421e8008801f2df40074011801e03cc006861d0cda00445d283eb174e181c1f38fb902950046007800d0c6a18cc31b80ad078d003e00780111755006e29e87ca801f0084007800981e618d431b83c7001200c2007c00f01e600c4008c63700130024319853d0995003e2078009001618d431986370c72003c6288c2d0a7a10a42698bbd02aa086413d86d51811003e006843d0c6e18d4336866f00361f24004800d0cde188421e8417012200343038c5f00121874319805f01ea007434483c10b5230742bd83f88013003433786350c3a18cc31b8621001e03cc0048011004200c41e384170852103c21e84eb1056314462b8bbf086e0e34303868700b609cc013875f0d5e1cfc1ff40319ec60462010c0210019004631b8635002218cc0068127078d0046008800901e6003c006800b0c6e18e401883ed0f9600dc5fb8bf1010e034c3038bd917fa0754143843b04b22fb402a815502b21adc56d8bc6806f00f407983ed0c6e00ec29785fb0c72181c01f803702aa058c0cf81a30926010404386b715b62f12020c66f17ca04ac6214037839603cc29783ed00c218e401b8c5517ca0a1c21d8177009e030201fc607007a03cc1f6843d0076072c06884430a5e01840ae803718aa0124143843b02f601540608bd51812068c0d68b8b177900de01e803f087610cc01b8c5a807f072c059803f050e0934610403f83960344057403b839603440058607010e30cc5ef843b02ba02bc0058f87049a304a018c031007610ec2198c4f189217a486c403b97ea00ec3038c4e8077021c5f1815d0396002c61580d3050e015412c8c0680632fd40e5800b185601846238607086e313c03286d3010e2f8c024849102ba05ec6cd8bd280130044007800d00622fa4004808718b900260058c3101e6003c00686350c6e0fc41f78c4d18a60f1c2148855081e10f45e08009181d00c65fd815d038e002c618860718c20a1c06980f30062313401e83ed015e314c21a8c59006f16a486c4031801630c414386350c6e0f1c20b842918b203ec5e04011801e003431a863701e600443e5843d078e30d41f68c37004316a41f3401181e6003c33786350c6618dc61d854107e20fbc0188c35186e01640c2400980120642007c66f0c6618dc0078bad00222e543198637099600845d38491006e2e82010c637001a18cc265843d0c6a0f1c5d2814d00be03cc24d83d1004220f42af4021818615f41fb40118c6618dc0088021099e2eaa01bcba7086e019c0058b9f001a18d431b843d078e2e645d281cb0712181c5d780651ef20f8412680f6804318cc31b867680232e8433786330c6e05dc007cbab0a8220aa006c00d0042002c31a863301e6003c2da8577006e2e7c5d58b9b00222e941f58ba70b1616445d78b9d1f06260437a8b910e82036c7cb844900762ea2008cb9b1756002c5cf866f0c6a18dc33683c70852103c00d8b9100221f3421f86b31eda))) (q (q (ReplayFast.packedGroup 4 0x1c1104009844e001e0a2800701ca00a400480c30f5a1a742d785a500460042004c00b033e008c02f88c70046255c0048289001d0026007805f004602ac2598f1d0f4e1d4c00c806d003614242e7854b017a03cc03a821d0a9e00b41d380088037008c055863d0e2e03ca00cc4b31059003e0118007079d00260ff846500da11340a94007828a0e6402e40058012001c26284c90ca2008c096853d0a7e0014078802f001d0016011812d0d160014661830e8013001c29e86f1033e002430280148013001c29e8651033e00640049097085a3e5200cd12d14a226c2003c01d0e1600ec01c8ef3003203cc2d985ab062e097c45a8007007a036c0128030800f27c44cc89e7000e226200cc8b5002617ec013843f028e03cc27f870b00763bcc32880850b2e16c4454824d0062006401d80f3013a13fc21f802b007200142a0852102b62a1400d80f9052e007c1a8808907d6008200fcc93003e022c0af81691149007e3c7828306ba3eb41dd401b885a006a00cc023003e0062015c651005500c601d80850072194401f802b806e1502013c5b10bf61c2c01d80391de6004c01180270bb23c4480885ab062e097c12688b5089203cc06d8085013a00f40158c83003100ae018815b150a0404019857b004200d44c7802b13ad00d61d7808b00ad) (ReplayFast.packedGroup 3 0x1c000c5b10b66001419480010a0244b41c28381001a0bcc51590e88003004c03d85ab0652008c0048377025a003c6d3853d07ce36b46c38da9086e072c0338017190a1a6c130825b049e00046d08d9105c6000a007c07b1fb20f1c1948009004604b400983770a5e14f479d80b7084e36b46c38c85000202fc06681cb11e20bcc06c8e9a801300440078009065216ac00280150046215c1cf8645217a0e141c082cb03e60aa41a487988013004400440158992004a008d12d05e6040484b85010022005421680d70376003c78c80a9008601cc8734011801614f4009400f804601ec003400980460022005c023000f)) (q (ReplayFast.packedGroup 2 0xca4011833b000a000c00084448007002c001800b000e0054002871c800f002c00a800903120e14003806e80130e14124825504f20e0414c882f011a01fa002cd0100090006000800a800b002c001c0050006004a000c0150001000e00184cc800f0c3400540058016004c3348dcb0b6601ec22540038046) (ReplayFast.packedGroup 0 0x1188af0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27696 : (runProg 6 (evenMask 217) (s27696,get4 s27696 0) p27696).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h64 h80 h84 h86 h93 h100 h103 h104 h107 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27696 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4086 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z821 1),Z5324,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1895 u53 53),Z6358,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z7289,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R Z189 u100 100),Z4750,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u7 Z1132 7),(R Z5446 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2187,Z6735,Z2187,Z2187⟩,⟨Z3255,(R Z7633 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z440,Z4883,Z440,Z440⟩,⟨Z1386,(R Z5623 u107 107),Z1386,Z1386⟩,⟨(R u126 Z2390 126),Z6856,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3519⟩,⟨⟨(R Z595 u80 80),(R Z5202 u86 86),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5816 u107 107),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R Z2635 u52 52),(R Z7058 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4235 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z904 84),(R Z5352 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1959,Z6446,Z1959,Z1959⟩,⟨(R u121 Z2952 121),(R Z7416 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z295,Z4786,Z295,Z295⟩,⟨(R u71 Z1171 71),Z5493,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2245,Z6757,Z2245,Z2245⟩,⟨Z3339,(R Z7734 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z483,Z4947,Z483,Z483⟩,⟨(R u84 Z1434 84),(R Z5665 u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2437,(R Z6891 u28 28),Z2437,Z2437⟩,Z3611⟩,⟨⟨(R Z651 u93 93),(R (R Z5225 u86 86) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1703 65),(R Z5990 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2693 116),(R Z7118 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4416 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z997 84),Z5380,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 Z2072 104),Z6570,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z3021 57),(R Z7468 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4810,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,(R (R (R Z5523 u93 93) u100 100) u107 107),Z1235,Z1235⟩,⟨Z2261,(R Z6790 u80 80),Z2261,Z2261⟩,⟨Z3386,Z7799,Z3386,Z3386⟩⟩,⟨⟨Z514,(R (R Z4970 u93 93) u107 107),Z514,Z514⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5688 u100 100),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6935 u80 80),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3663⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5246 u86 86),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1756,Z6090,Z1756,Z1756⟩,⟨(R u117 Z2764 117),Z7157,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4566,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5419 u93 93) u100 100),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z2136,Z6706,Z2136,Z2136⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7580,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z387,(R Z4847 u100 100),Z387,Z387⟩,⟨(R Z1337 u94 94),(R Z5579 u93 93),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2325,Z6823,Z2325,Z2325⟩,Z3445⟩,⟨⟨Z555,Z5014,Z555,Z555⟩,⟨Z1586,(R Z5760 u107 107),Z1586,Z1586⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6989,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3733⟩,⟨⟨(R u71 Z749 71),(R Z5275 u86 86),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1791,(R Z6194 u28 28),Z1791,Z1791⟩,⟨Z2834,Z7220,Z2834,Z2834⟩,(R Z4014 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4191 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z843 65),(R Z5329 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1905 117),Z6374,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u116 Z2911 116),(R Z7322 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4771 u86 86),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5453 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,Z6741,Z2198,Z2198⟩,⟨(R (R Z3259 u125 125) u128 128),Z7663,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z459,Z4897,Z459,Z459⟩,⟨Z1393,Z5646,Z1393,Z1393⟩,⟨Z2401,Z6865,Z2401,Z2401⟩,Z3545⟩,⟨⟨Z609,(R Z5207 u86 86),Z609,Z609⟩,⟨(R u1 Z1663 1),Z5837,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2644 116),(R Z7074 u80 80),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4260 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z915 u86 86),(R Z5356 u100 100),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u104 Z1963 104),Z6498,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2957 121),(R Z7437 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4792,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,(R (R Z5509 u93 93) u100 100),Z1182,Z1182⟩,⟨Z2249,(R Z6764 u80 80),Z2249,Z2249⟩,⟨Z3353,(R Z7745 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z487,(R Z4952 u93 93),Z487,Z487⟩,⟨(R u84 Z1438 84),(R (R Z5672 u100 100) u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2451 u103 103),Z6895,(R Z2451 u103 103),(R Z2451 u103 103)⟩,Z3635⟩,⟨⟨(R u30 Z655 30),(R (R Z5230 u86 86) u93 93),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1714,Z6006,Z1714,Z1714⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7130 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4470 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5384 u107 107),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z6606,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R u57 Z3031 57),Z7494,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z334,(R Z4816 u93 93),Z334,Z334⟩,⟨(R u121 Z1270 121),(R (R Z5527 u93 93) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2287,Z6799,Z2287,Z2287⟩,⟨Z3413,Z7814,Z3413,Z3413⟩⟩,⟨⟨Z525,Z4981,Z525,Z525⟩,⟨Z1553,(R Z5696 u100 100),Z1553,Z1553⟩,⟨(R u57 Z2516 57),(R Z6940 u80 80),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3670⟩,⟨⟨(R u7 Z713 7),(R (R Z5250 u86 86) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1760 u100 100),Z6114,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7180,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4610 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,(R Z5426 u93 93),Z1044,Z1044⟩,⟨(R Z2160 u58 58),(R Z6716 u80 80),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u116 Z3117 116),(R Z7590 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u1 Z401 1),Z4861,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1341,(R Z5588 u100 100),Z1341,Z1341⟩,⟨Z2339,Z6832,Z2339,Z2339⟩,Z3470⟩,⟨⟨Z564,Z5020,Z564,Z564⟩,⟨Z1598,Z5772,Z1598,Z1598⟩,⟨Z2593,Z7009,Z2593,Z2593⟩,Z3757⟩,⟨⟨Z773,(R (R Z5283 u86 86) u107 107),Z773,Z773⟩,⟨(R (R Z1817 u103 103) u107 107),Z6222,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u117 Z2852 117),(R Z7248 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4199 u86 86) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R Z5333 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,Z6398,Z1931,Z1931⟩,⟨(R u116 (R u104 Z2923 104) 116),(R Z7400 u80 80),(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4776 u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),Z5470,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,Z6747,Z2207,Z2207⟩,⟨Z3318,(R Z7693 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z472,(R Z4924 u86 86),Z472,Z472⟩,⟨(R u84 Z1425 84),(R Z5655 u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2412,Z6880,Z2412,Z2412⟩,Z3550⟩,⟨⟨Z623,(R Z5212 u86 86),Z623,Z623⟩,⟨(R u1 Z1675 1),Z5954,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2649 116),(R Z7085 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4324 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,(R Z5362 u100 100),Z935,Z935⟩,⟨(R u7 Z1990 7),Z6522,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7446 u28 28) u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z4798,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1207 u20 20),(R Z5514 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2253,(R Z6780 u80 80),Z2253,Z2253⟩,⟨Z3373,(R Z7751 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z491,(R Z4957 u107 107),Z491,Z491⟩,⟨Z1461,(R (R Z5677 u100 100) u107 107),Z1461,Z1461⟩,⟨Z2461,(R Z6907 u28 28),Z2461,Z2461⟩,Z3644⟩,⟨⟨(R u30 Z666 30),(R (R Z5235 u86 86) u100 100),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1726,Z6030,Z1726,Z1726⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7145,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4490 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1007 84),Z5390,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u57 Z2089 57),Z6638,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3045 121),Z7535,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4828,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1282 u93 93),(R Z5544 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2293 u100 100) u107 107),Z6810,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3424,Z7837,Z3424,Z3424⟩⟩,⟨⟨(R Z544 u107 107),(R Z4992 u100 100),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1559,(R Z5707 u100 100),Z1559,Z1559⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6952,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3707⟩,⟨⟨(R u7 Z720 7),(R (R Z5255 u86 86) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,Z6134,Z1765,Z1765⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R Z7192 u28 28) u80 80),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z3951⟩⟩,⟨⟨⟨Z141,Z4666,Z141,Z141⟩,⟨Z1077,Z5433,Z1077,Z1077⟩,⟨Z2171,Z6723,Z2171,Z2171⟩,⟨(R u126 Z3207 126),(R Z7596 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4866,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),(R Z5593 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2346 u125 125),(R Z6840 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3491⟩,⟨⟨Z576,(R (R Z5194 u86 86) u93 93),Z576,Z576⟩,⟨(R Z1603 u93 93),Z5778,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u116 Z2602 116),Z7031,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3762⟩,⟨⟨Z780,(R Z5304 u86 86),Z780,Z780⟩,⟨Z1833,(R Z6306 u80 80),Z1833,Z1833⟩,⟨Z2860,Z7261,Z2860,Z2860⟩,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4216 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z885 u20 20),(R Z5338 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u104 Z1952 104),Z6418,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 Z2946 57),(R Z7407 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z270,(R Z4781 u86 86),Z270,Z270⟩,⟨(R u71 Z1163 71),(R Z5478 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2215,Z6751,Z2215,Z2215⟩,⟨Z3326,Z7709,Z3326,Z3326⟩⟩,⟨⟨Z478,Z4939,Z478,Z478⟩,⟨Z1430,(R Z5660 u100 100),Z1430,Z1430⟩,⟨Z2426,Z6887,Z2426,Z2426⟩,Z3591⟩,⟨⟨(R Z646 u93 93),(R Z5219 u86 86),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1695 65),(R Z5970 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2656,Z7099,Z2656,Z2656⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4388 u93 93) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z943,Z5375,Z943,Z943⟩,⟨(R u7 Z1996 7),(R Z6546 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7461 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4804 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1225 84),(R Z5519 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2257,(R Z6785 u80 80),Z2257,Z2257⟩,⟨Z3380,(R Z7765 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z499,Z4965,Z499,Z499⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5682 u100 100),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6922 u28 28),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3651⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5241 u86 86),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1736,Z6066,Z1736,Z1736⟩,⟨(R u117 Z2749 117),Z7151,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4526,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5402,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u121 Z2119 121),Z6662,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3057 121),Z7549,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4839 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1317,(R (R Z5554 u93 93) u107 107),Z1317,Z1317⟩,⟨Z2310,Z6817,Z2310,Z2310⟩,Z3430⟩,⟨⟨Z548,(R Z4997 u100 100),Z548,Z548⟩,⟨Z1578,(R Z5754 u107 107),Z1578,Z1578⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6965,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3713⟩,⟨⟨(R u71 Z742 71),(R Z5267 u86 86),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1771,(R Z6174 u80 80),Z1771,Z1771⟩,⟨Z2825,Z7207,Z2825,Z2825⟩,Z3990⟩⟩,⟨⟨⟨Z163,(R Z4742 u107 107),Z163,Z163⟩,⟨(R u30 Z1087 30),Z5441,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2180,Z6728,Z2180,Z2180⟩,⟨(R (R Z3232 u61 61) u64 64),Z7609,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4873 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1373,Z5610,Z1373,Z1373⟩,⟨(R u126 Z2382 126),(R Z6847 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3503⟩,⟨⟨Z587,(R Z5198 u86 86),Z587,Z587⟩,⟨Z1614,(R Z5796 u107 107),Z1614,Z1614⟩,⟨Z2629,Z7045,Z2629,Z2629⟩,Z3778⟩,⟨⟨Z811,Z5317,Z811,Z811⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z6334 u80 80),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R Z2876 u103 103),Z7269,(R Z2876 u103 103),(R Z2876 u103 103)⟩,(R Z4056 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4094,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),Z5326,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1897 u53 53),(R Z6362 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R Z7293 u80 80),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4768 u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5447 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2188,Z6737,Z2188,Z2188⟩,⟨Z3256,(R Z7644 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z452,Z4886,Z452,Z452⟩,⟨Z1389,(R Z5624 u107 107),Z1389,Z1389⟩,⟨(R u126 Z2391 126),Z6857,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3521⟩,⟨⟨(R Z597 u80 80),(R Z5203 u86 86),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5817,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R Z2638 u52 52),Z7061,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4246 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z905 84),(R Z5353 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1960,(R Z6454 u28 28),Z1960,Z1960⟩,⟨(R u121 Z2953 121),(R Z7420 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4787 u100 100),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u71 Z1172 71),Z5498,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2246,Z6758,Z2246,Z2246⟩,⟨Z3341,(R Z7737 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z484,Z4949,Z484,Z484⟩,⟨(R u84 Z1435 84),(R Z5667 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2443,Z6892,Z2443,Z2443⟩,Z3613⟩,⟨⟨Z652,(R (R Z5227 u86 86) u93 93),Z652,Z652⟩,⟨(R u65 Z1704 65),Z5994,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2694 116),Z7120,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4429,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z998 84),Z5381,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 Z2076 104),Z6574,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z3022 57),(R Z7470 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4812,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),(R (R Z5524 u93 93) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2262,(R Z6792 u80 80),Z2262,Z2262⟩,⟨Z3388,Z7800,Z3388,Z3388⟩⟩,⟨⟨Z515,(R Z4977 u93 93),Z515,Z515⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5691 u100 100),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2507,(R (R Z6936 u28 28) u80 80),Z2507,Z2507⟩,Z3665⟩,⟨⟨Z705,(R (R Z5247 u86 86) u100 100),Z705,Z705⟩,⟨Z1757,Z6098,Z1757,Z1757⟩,⟨(R (R u117 Z2766 117) u125 125),Z7160,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4577,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5421 u93 93),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2151,Z6713,Z2151,Z2151⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7581,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4848 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1338,(R Z5580 u93 93),Z1338,Z1338⟩,⟨Z2330,Z6825,Z2330,Z2330⟩,Z3446⟩,⟨⟨Z557,Z5015,Z557,Z557⟩,⟨Z1588,Z5765,Z1588,Z1588⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6993 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3735⟩,⟨⟨(R u71 Z751 71),(R Z5276 u86 86),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6202,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R Z2848 u53 53),Z7223,(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4192 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R Z5330 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1914 117),Z6378,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u104 Z2914 104),Z7370,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4773 u86 86),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5464 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2200,Z6742,Z2200,Z2200⟩,⟨(R (R Z3260 u125 125) u128 128),Z7669,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z461,(R Z4921 u86 86),Z461,Z461⟩,⟨Z1421,Z5652,Z1421,Z1421⟩,⟨Z2402,Z6866,Z2402,Z2402⟩,Z3546⟩,⟨⟨Z615,(R (R Z5208 u86 86) u93 93),Z615,Z615⟩,⟨(R u1 Z1666 1),Z5841,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2645 116),(R Z7075 u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4286,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R Z5357 u100 100),Z917,Z917⟩,⟨(R u104 Z1965 104),Z6502,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2961 121),(R Z7441 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4793,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1197,(R Z5510 u93 93),Z1197,Z1197⟩,⟨Z2250,(R Z6769 u28 28),Z2250,Z2250⟩,⟨Z3355,(R Z7747 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z488,Z4953,Z488,Z488⟩,⟨Z1439,(R (R Z5673 u100 100) u107 107),Z1439,Z1439⟩,⟨(R (R Z2452 u103 103) u107 107),Z6897,(R (R Z2452 u103 103) u107 107),(R (R Z2452 u103 103) u107 107)⟩,Z3637⟩,⟨⟨Z657,(R (R Z5232 u86 86) u93 93),Z657,Z657⟩,⟨Z1715,Z6014,Z1715,Z1715⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7133 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4473 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1004 84),(R Z5385 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),Z6614,(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R u57 Z3032 57),(R Z7502 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4819 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1271 121),(R (R Z5529 u93 93) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6802,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3415,Z7819,Z3415,Z3415⟩⟩,⟨⟨Z540,(R Z4982 u107 107),Z540,Z540⟩,⟨Z1554,(R Z5699 u100 100),Z1554,Z1554⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6942 u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3672⟩,⟨⟨(R u7 Z714 7),(R (R Z5251 u86 86) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1761 u100 100),Z6118,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7181,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4614 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1046 u53 53),(R Z5429 u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6718,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),(R Z7591 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z402 1),Z4862,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1355,(R (R Z5589 u100 100) u107 107),Z1355,Z1355⟩,⟨(R Z2342 u125 125),Z6833,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3471⟩,⟨⟨(R Z572 u28 28),(R Z5021 u107 107),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1600 u93 93),Z5773,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2596,Z7012,Z2596,Z2596⟩,Z3759⟩,⟨⟨Z774,(R (R Z5284 u86 86) u107 107),Z774,Z774⟩,⟨Z1820,Z6266,Z1820,Z1820⟩,⟨(R u117 Z2853 117),(R Z7249 u28 28),(R u117 Z2853 117),(R u117 Z2853 117)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4200 u86 86) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R Z5334 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6406,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2939 57),(R Z7402 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z247,(R Z4777 u86 86),Z247,Z247⟩,⟨(R u7 Z1149 7),Z5471,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2209,Z6748,Z2209,Z2209⟩,⟨Z3319,Z7701,Z3319,Z3319⟩⟩,⟨⟨Z473,(R (R Z4925 u86 86) u100 100),Z473,Z473⟩,⟨Z1427,(R Z5656 u100 100),Z1427,Z1427⟩,⟨Z2413,Z6884,Z2413,Z2413⟩,Z3564⟩,⟨⟨Z625,(R (R Z5213 u86 86) u107 107),Z625,Z625⟩,⟨(R u65 Z1689 65),Z5958,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2651,Z7088,Z2651,Z2651⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4374 u93 93) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z938 u20 20),Z5363,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1992 7),Z6530,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7449 u28 28) u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4799 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1213 84),(R Z5515 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2254,(R Z6782 u80 80),Z2254,Z2254⟩,⟨Z3375,(R Z7753 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z492,Z4960,Z492,Z492⟩,⟨(R Z1473 u61 61),(R (R Z5678 u100 100) u107 107),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6909,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3645⟩,⟨⟨Z683,(R Z5236 u86 86),Z683,Z683⟩,⟨Z1729,(R Z6042 u80 80),Z1729,Z1729⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7146,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4506 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1008 84),Z5394,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u57 Z2095 57),Z6642,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3046 121),Z7539,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4829 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1288,(R Z5550 u93 93),Z1288,Z1288⟩,⟨(R Z2294 u100 100),Z6811,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3425⟩,⟨⟨(R Z545 u107 107),(R (R Z4993 u100 100) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1560,Z5715,Z1560,Z1560⟩,⟨(R u121 Z2547 121),(R Z6961 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3708⟩,⟨⟨(R u7 Z722 7),(R (R Z5256 u86 86) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1767,Z6138,Z1767,Z1767⟩,⟨(R u126 Z2809 126),(R Z7194 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3973⟩⟩,⟨⟨⟨Z156,Z4702,Z156,Z156⟩,⟨(R u30 Z1078 30),(R Z5434 u107 107),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2173,Z6724,Z2173,Z2173⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7601,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4867,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1364 u28 28),(R Z5596 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2347 u125 125),(R Z6841 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3498⟩,⟨⟨Z580,(R Z5195 u86 86),Z580,Z580⟩,⟨Z1604,Z5788,Z1604,Z1604⟩,⟨Z2605,Z7037,Z2605,Z2605⟩,Z3763⟩,⟨⟨Z782,(R Z5306 u86 86),Z782,Z782⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R Z6310 u28 28) u80 80),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u117 Z2862 117),Z7265,(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4220 u86 86) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z892 84),(R Z5339 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u104 Z1953 104),Z6422,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7412 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z288,(R Z4782 u86 86),Z288,Z288⟩,⟨(R u71 Z1165 71),(R Z5480 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2242,Z6753,Z2242,Z2242⟩,⟨Z3328,Z7714,Z3328,Z3328⟩⟩,⟨⟨Z479,(R Z4940 u100 100),Z479,Z479⟩,⟨(R u84 Z1431 84),(R Z5661 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2427,Z6888,Z2427,Z2427⟩,Z3608⟩,⟨⟨Z647,(R (R Z5222 u86 86) u93 93),Z647,Z647⟩,⟨(R u65 Z1698 65),Z5974,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2657,Z7100,Z2657,Z2657⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4392 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z945 84),Z5376,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1997 7),(R Z6554 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,(R Z7462 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z321 71),Z4806,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1226 84),(R Z5520 u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2258,(R Z6786 u80 80),Z2258,Z2258⟩,⟨Z3382,Z7769,Z3382,Z3382⟩⟩,⟨⟨Z500,(R Z4966 u93 93),Z500,Z500⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5685 u100 100),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u104 Z2482 104),Z6925,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3656⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5242 u86 86),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1743,Z6070,Z1743,Z1743⟩,⟨(R u117 Z2757 117),Z7152,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4530,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5407,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u121 Z2126 121),Z6670,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),Z7561,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4840 u100 100) u107 107),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1322,(R (R Z5556 u93 93) u107 107),Z1322,Z1322⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6819 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3434⟩,⟨⟨Z550,(R Z5000 u100 100),Z550,Z550⟩,⟨Z1579,(R Z5755 u107 107),Z1579,Z1579⟩,⟨Z2560,Z6968,Z2560,Z2560⟩,Z3716⟩,⟨⟨(R u71 Z745 71),(R (R Z5268 u86 86) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1773,Z6178,Z1773,Z1773⟩,⟨Z2830,Z7211,Z2830,Z2830⟩,(R Z3996 u93 93)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4745,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1088,(R Z5443 u100 100),Z1088,Z1088⟩,⟨Z2183,Z6730,Z2183,Z2183⟩,⟨(R (R Z3233 u61 61) u64 64),Z7611,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4874 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1375,Z5615,Z1375,Z1375⟩,⟨(R u126 Z2384 126),Z6848,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3505⟩,⟨⟨Z588,(R (R Z5199 u86 86) u107 107),Z588,Z588⟩,⟨Z1637,(R Z5800 u107 107),Z1637,Z1637⟩,⟨Z2632,Z7046,Z2632,Z2632⟩,Z3780⟩,⟨⟨(R u1 Z814 1),(R Z5318 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,(R Z6338 u80 80),Z1871,Z1871⟩,⟨Z2878,Z7271,Z2878,Z2878⟩,(R Z4068 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4098,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z825 1),(R Z5327 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1902,Z6366,Z1902,Z1902⟩,⟨(R u104 Z2907 104),(R (R Z7297 u28 28) u80 80),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4769 u86 86),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5449 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2194,(R Z6738 u28 28),Z2194,Z2194⟩,⟨Z3257,(R Z7645 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z453,Z4891,Z453,Z453⟩,⟨Z1390,Z5631,Z1390,Z1390⟩,⟨(R u126 Z2393 126),Z6860,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3524⟩,⟨⟨(R Z598 u80 80),(R Z5205 u86 86),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5821,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2640 116),Z7065,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4248 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z906 84),(R (R Z5354 u100 100) u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 Z1961 104),Z6482,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2955 121),(R (R Z7434 u28 28) u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4789,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),Z5502,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2247,Z6760,Z2247,Z2247⟩,⟨Z3351,(R Z7741 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z485,Z4950,Z485,Z485⟩,⟨Z1436,(R Z5670 u100 100),Z1436,Z1436⟩,⟨(R (R Z2448 u103 103) u107 107),Z6893,(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,Z3632⟩,⟨⟨Z653,(R (R Z5228 u86 86) u93 93),Z653,Z653⟩,⟨Z1706,Z5998,Z1706,Z1706⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7121,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4434 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5382 u107 107),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z6586,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u57 Z3029 57),(R Z7471 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4813 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),(R (R Z5525 u93 93) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2280,(R Z6796 u28 28),Z2280,Z2280⟩,⟨Z3390,Z7802,Z3390,Z3390⟩⟩,⟨⟨Z519,(R Z4978 u93 93),Z519,Z519⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5692 u100 100),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u57 Z2509 57),(R Z6938 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3666⟩,⟨⟨(R u7 Z707 7),(R (R Z5248 u86 86) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1758,Z6102,Z1758,Z1758⟩,⟨(R (R u117 Z2767 117) u125 125),Z7167,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4582,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1017 84),(R (R Z5422 u93 93) u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6714,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7588 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4849,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1339 u94 94),(R Z5586 u93 93),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2334,(R Z6829 u28 28),Z2334,Z2334⟩,Z3449⟩,⟨⟨Z559,Z5016,Z559,Z559⟩,⟨Z1589,Z5766,Z1589,Z1589⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6994 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3752⟩,⟨⟨Z761,(R (R Z5279 u86 86) u107 107),Z761,Z761⟩,⟨(R (R Z1814 u100 100) u103 103),Z6206,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2850,Z7240,Z2850,Z2850⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4196 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R (R Z5331 u93 93) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1919 u103 103),Z6386,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u116 (R u104 Z2916 104) 116),Z7379,(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4774 u86 86),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),Z5466,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2204,Z6744,Z2204,Z2204⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7689 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z462,(R Z4922 u86 86),Z462,Z462⟩,⟨(R u84 Z1422 84),(R Z5653 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2404,Z6868,Z2404,Z2404⟩,Z3547⟩,⟨⟨Z620,(R (R Z5210 u86 86) u100 100),Z620,Z620⟩,⟨(R u1 Z1672 1),Z5842,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2646 116),(R Z7078 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4306,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,(R Z5360 u100 100),Z928,Z928⟩,⟨(R u104 Z1966 104),Z6506,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2962 121),(R (R Z7444 u28 28) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4794,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1203 u20 20),(R Z5511 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2251,Z6775,Z2251,Z2251⟩,⟨Z3357,(R Z7748 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z489,(R Z4954 u100 100),Z489,Z489⟩,⟨(R u84 Z1440 84),(R (R Z5674 u100 100) u107 107),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2453 u103 103) u107 107),Z6898,(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,Z3641⟩,⟨⟨Z663,(R (R Z5233 u86 86) u93 93),Z663,Z663⟩,⟨Z1723,Z6018,Z1723,Z1723⟩,⟨(R u116 Z2703 116),(R Z7134 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4478 u100 100) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5387 u107 107),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z2083,Z6618,Z2083,Z2083⟩,⟨(R u57 Z3033 57),(R Z7523 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4825 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),(R (R Z5530 u93 93) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2290 u100 100) u107 107),Z6807,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3417,Z7827,Z3417,Z3417⟩⟩,⟨⟨(R Z541 u107 107),Z4990,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1557,(R Z5700 u100 100),Z1557,Z1557⟩,⟨(R u121 Z2541 121),(R Z6943 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3675⟩,⟨⟨(R u7 Z716 7),(R (R Z5252 u86 86) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1762 u100 100),Z6126,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7184,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4650,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1049 u53 53),(R Z5431 u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2164,Z6720,Z2164,Z2164⟩,⟨(R u126 Z3204 126),(R Z7593 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4863,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1358,(R Z5590 u100 100),Z1358,Z1358⟩,⟨(R Z2344 u125 125),Z6835,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3472⟩,⟨⟨Z574,(R Z5023 u107 107),Z574,Z574⟩,⟨(R Z1601 u93 93),Z5776,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u116 Z2598 116),Z7016,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3760⟩,⟨⟨Z778,(R Z5296 u86 86),Z778,Z778⟩,⟨Z1822,(R Z6294 u80 80),Z1822,Z1822⟩,⟨(R u117 Z2855 117),(R Z7250 u28 28),(R u117 Z2855 117),(R u117 Z2855 117)⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4206 u86 86) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,(R Z5335 u93 93),Z864,Z864⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z6410 u28 28),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2940 57),(R Z7403 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z268,(R Z4778 u86 86),Z268,Z268⟩,⟨(R u71 Z1158 71),Z5472,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2210,(R Z6749 u80 80),Z2210,Z2210⟩,⟨Z3321,Z7705,Z3321,Z3321⟩⟩,⟨⟨Z476,(R Z4927 u86 86),Z476,Z476⟩,⟨(R u84 Z1428 84),(R Z5657 u100 100),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2418,Z6885,Z2418,Z2418⟩,Z3572⟩,⟨⟨Z629,(R Z5214 u86 86),Z629,Z629⟩,⟨(R u65 Z1692 65),Z5962,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,Z7092,Z2652,Z2652⟩,Z3827⟩⟩,⟨⟨⟨Z35,(R (R Z4376 u93 93) u100 100),Z35,Z35⟩,⟨(R Z940 u20 20),Z5372,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1993 7),(R Z6538 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7450 u28 28) u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4800,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1215 84),(R Z5516 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2255,(R (R Z6783 u28 28) u80 80),Z2255,Z2255⟩,⟨Z3376,(R Z7755 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z493,Z4961,Z493,Z493⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5679 u100 100) u107 107),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6910,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3647⟩,⟨⟨Z685,(R Z5237 u86 86),Z685,Z685⟩,⟨Z1734,Z6046,Z1734,Z1734⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7148,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4510 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5396,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u121 Z2115 121),Z6650,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3048 121),Z7542,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4837,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u30 Z1305 30),(R (R Z5551 u93 93) u107 107),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2295,Z6812,Z2295,Z2295⟩,Z3427⟩,⟨⟨Z546,(R Z4995 u100 100),Z546,Z546⟩,⟨Z1566,Z5741,Z1566,Z1566⟩,⟨(R u121 Z2548 121),Z6963,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3710⟩,⟨⟨(R u7 Z723 7),(R (R Z5257 u86 86) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1768,Z6142,Z1768,Z1768⟩,⟨(R u126 Z2812 126),(R Z7195 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3974⟩⟩,⟨⟨⟨Z159,(R Z4734 u86 86),Z159,Z159⟩,⟨Z1079,Z5437,Z1079,Z1079⟩,⟨Z2175,Z6725,Z2175,Z2175⟩,⟨Z3211,Z7605,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z422 65),(R Z4869 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1370,(R Z5597 u100 100),Z1370,Z1370⟩,⟨(R u126 Z2377 126),(R Z6844 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3500⟩,⟨⟨Z581,(R (R Z5196 u86 86) u100 100),Z581,Z581⟩,⟨(R Z1605 u93 93),(R Z5790 u107 107),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2611,(R Z7038 u80 80),Z2611,Z2611⟩,Z3775⟩,⟨⟨Z783,(R Z5313 u93 93),Z783,Z783⟩,⟨(R (R Z1841 u40 40) u52 52),(R Z6318 u80 80),(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨(R u117 Z2864 117),Z7266,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4224 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z894 84),(R Z5343 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u104 Z1954 104),Z6434,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2949 121),(R (R Z7413 u28 28) u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z291,(R Z4783 u86 86),Z291,Z291⟩,⟨(R u71 Z1167 71),Z5488,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2243,(R Z6754 u28 28),Z2243,Z2243⟩,⟨Z3335,Z7727,Z3335,Z3335⟩⟩,⟨⟨Z480,(R Z4943 u107 107),Z480,Z480⟩,⟨Z1432,(R (R Z5663 u100 100) u107 107),Z1432,Z1432⟩,⟨Z2430,Z6889,Z2430,Z2430⟩,Z3609⟩,⟨⟨(R Z649 u93 93),(R (R (R Z5223 u86 86) u93 93) u100 100),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1700 65),Z5978,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,Z7103,Z2659,Z2659⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4396 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z952 84),Z5377,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z2070 104),(R Z6558 u28 28),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z3019 57),(R Z7464 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4807,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1228,(R (R Z5521 u93 93) u100 100),Z1228,Z1228⟩,⟨Z2259,(R Z6787 u80 80),Z2259,Z2259⟩,⟨Z3384,Z7772,Z3384,Z3384⟩⟩,⟨⟨Z503,(R (R Z4967 u93 93) u100 100),Z503,Z503⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5686 u100 100),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u104 Z2485 104),(R Z6932 u80 80),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3658⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5244 u86 86),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1746,Z6074,Z1746,Z1746⟩,⟨(R u117 Z2758 117),Z7154,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3882⟩⟩,⟨⟨⟨Z87,(R Z4554 u107 107),Z87,Z87⟩,⟨(R u84 Z1013 84),Z5410,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u121 Z2128 121),Z6690,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,(R Z7568 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4842 u100 100),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1328,(R (R Z5558 u93 93) u107 107),Z1328,Z1328⟩,⟨(R (R Z2318 u46 46) u61 61),Z6821,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3441⟩,⟨⟨Z551,(R Z5001 u100 100),Z551,Z551⟩,⟨Z1584,(R Z5758 u107 107),Z1584,Z1584⟩,⟨Z2570,(R Z6972 u28 28),Z2570,Z2570⟩,Z3719⟩,⟨⟨(R u71 Z746 71),(R Z5270 u86 86),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1787,Z6182,Z1787,Z1787⟩,⟨Z2831,(R Z7217 u28 28),Z2831,Z2831⟩,(R Z4002 u100 100)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4746,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u30 Z1090 30),(R Z5444 u100 100),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2185,Z6731,Z2185,Z2185⟩,⟨(R (R Z3234 u61 61) u64 64),Z7614,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4875 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1377,Z5616,Z1377,Z1377⟩,⟨(R u126 Z2386 126),Z6849,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3506⟩,⟨⟨(R Z593 u80 80),(R Z5200 u86 86),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5805 u107 107),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2633,Z7049,Z2633,Z2633⟩,Z3782⟩,⟨⟨(R u1 Z817 1),Z5321,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,(R Z6346 u80 80),Z1893,Z1893⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z7274,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,(R Z4076 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4114,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z827 1),(R (R Z5328 u93 93) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u117 Z1903 117),Z6370,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u116 (R u104 Z2910 104) 116),(R Z7300 u80 80),(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4770 u86 86) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5452 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2196,Z6740,Z2196,Z2196⟩,⟨(R (R Z3258 u125 125) u128 128),Z7660,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z456,Z4893,Z456,Z456⟩,⟨Z1391,Z5642,Z1391,Z1391⟩,⟨(R u126 Z2394 126),Z6862,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3525⟩,⟨⟨Z599,(R Z5206 u86 86),Z599,Z599⟩,⟨Z1659,Z5827,Z1659,Z1659⟩,⟨(R u116 Z2642 116),(R (R Z7072 u28 28) u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4259 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z910,(R Z5355 u100 100),Z910,Z910⟩,⟨(R u104 Z1962 104),(R Z6494 u28 28),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2956 121),(R Z7436 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4790 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),Z5508,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2248,Z6761,Z2248,Z2248⟩,⟨Z3352,(R Z7744 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z486,Z4951,Z486,Z486⟩,⟨(R u84 Z1437 84),(R Z5671 u100 100),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2449 u103 103) u107 107),Z6894,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,Z3633⟩,⟨⟨Z654,(R (R Z5229 u86 86) u93 93),Z654,Z654⟩,⟨Z1712,Z6002,Z1712,Z1712⟩,⟨(R u116 Z2697 116),(R Z7129 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4462,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1001 84),(R Z5383 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),Z6602,(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R u57 Z3030 57),(R Z7491 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R Z4814 u93 93) u100 100),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R u121 Z1265 121),(R (R Z5526 u93 93) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2281,Z6798,Z2281,Z2281⟩,⟨Z3412,Z7812,Z3412,Z3412⟩⟩,⟨⟨Z522,(R Z4979 u100 100),Z522,Z522⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5695 u100 100),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u57 Z2515 57),(R Z6939 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3668⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5249 u86 86) u100 100) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1759 u100 100),(R Z6110 u80 80),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7178 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4594 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1025,(R Z5425 u93 93),Z1025,Z1025⟩,⟨(R (R Z2159 u46 46) u58 58),Z6715,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u116 Z3105 116),(R Z7589 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4859 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1340 u94 94),(R Z5587 u100 100),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2336,Z6831,Z2336,Z2336⟩,Z3469⟩,⟨⟨Z561,Z5018,Z561,Z561⟩,⟨Z1597,Z5767,Z1597,Z1597⟩,⟨(R u116 Z2589 116),Z7005,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3756⟩,⟨⟨Z772,(R (R Z5282 u86 86) u107 107),Z772,Z772⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6218,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R Z2851 u53 53),Z7244,(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4198 u86 86) u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R Z5332 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,Z6390,Z1924,Z1924⟩,⟨(R u104 Z2920 104),(R Z7398 u80 80),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4775 u86 86) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),Z5468,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2206,Z6745,Z2206,Z2206⟩,⟨Z3317,(R Z7690 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z469,(R (R Z4923 u86 86) u93 93),Z469,Z469⟩,⟨Z1423,(R (R Z5654 u100 100) u107 107),Z1423,Z1423⟩,⟨Z2407,Z6878,Z2407,Z2407⟩,Z3548⟩,⟨⟨Z621,(R Z5211 u86 86),Z621,Z621⟩,⟨(R u1 Z1674 1),Z5852,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2647 116),(R Z7079 u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4316 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z932,(R Z5361 u100 100),Z932,Z932⟩,⟨Z1975,Z6518,Z1975,Z1975⟩,⟨(R u121 Z2963 121),(R (R Z7445 u28 28) u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4796,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1205 u20 20),(R (R Z5512 u93 93) u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2252,(R Z6779 u80 80),Z2252,Z2252⟩,⟨Z3372,(R Z7750 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z490,Z4956,Z490,Z490⟩,⟨Z1443,(R (R Z5675 u100 100) u107 107),Z1443,Z1443⟩,⟨Z2454,Z6900,Z2454,Z2454⟩,Z3642⟩,⟨⟨(R u30 Z664 30),(R (R Z5234 u86 86) u93 93),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1724,Z6026,Z1724,Z1724⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7141,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4486 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5389 u107 107),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u57 Z2086 57),Z6626,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),(R Z7524 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4826 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R (R Z5531 u93 93) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z6808 u28 28),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3422,Z7829,Z3422,Z3422⟩⟩,⟨⟨(R Z543 u107 107),(R Z4991 u100 100),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1558,(R Z5705 u100 100),Z1558,Z1558⟩,⟨(R u121 Z2542 121),Z6946,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3677⟩,⟨⟨(R u7 Z719 7),(R (R Z5253 u86 86) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1764 u100 100),(R Z6130 u28 28),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7188 u80 80),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4654,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1070 u86 86) u93 93),Z5432,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2166,(R Z6721 u28 28),Z2166,Z2166⟩,⟨(R u126 Z3205 126),(R Z7594 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4865,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1361,(R Z5592 u100 100),Z1361,Z1361⟩,⟨(R Z2345 u125 125),(R Z6839 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3489⟩,⟨⟨Z575,(R Z5193 u86 86),Z575,Z575⟩,⟨(R Z1602 u93 93),Z5777,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u116 Z2599 116),Z7018,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3761⟩,⟨⟨Z779,(R Z5298 u86 86),Z779,Z779⟩,⟨Z1827,(R Z6298 u80 80),Z1827,Z1827⟩,⟨Z2856,(R Z7253 u28 28),Z2856,Z2856⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4213 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z882,(R Z5337 u93 93),Z882,Z882⟩,⟨(R u104 Z1951 104),Z6414,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2945 57),(R Z7404 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z269,(R Z4779 u86 86),Z269,Z269⟩,⟨(R u71 Z1161 71),(R Z5475 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2212,Z6750,Z2212,Z2212⟩,⟨Z3323,Z7708,Z3323,Z3323⟩⟩,⟨⟨Z477,(R Z4938 u93 93),Z477,Z477⟩,⟨(R u84 Z1429 84),(R Z5658 u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2423,(R Z6886 u80 80),Z2423,Z2423⟩,Z3579⟩,⟨⟨Z632,(R Z5216 u86 86),Z632,Z632⟩,⟨(R u65 Z1694 65),Z5966,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2655,(R Z7097 u28 28),Z2655,Z2655⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4384 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z942 u20 20),(R Z5373 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1995 7),(R Z6542 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7457 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4801 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1217,(R Z5518 u93 93),Z1217,Z1217⟩,⟨Z2256,(R Z6784 u80 80),Z2256,Z2256⟩,⟨Z3378,(R Z7763 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z496,Z4963,Z496,Z496⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5680 u100 100),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6913,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3649⟩,⟨⟨Z696,(R Z5240 u86 86),Z696,Z696⟩,⟨Z1735,(R Z6062 u28 28),Z1735,Z1735⟩,⟨(R u117 Z2748 117),Z7149,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4514,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1010 84),Z5401,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u121 Z2117 121),Z6658,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3055 121),Z7548,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4838 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5553 u93 93) u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2306,Z6814,Z2306,Z2306⟩,Z3428⟩,⟨⟨Z547,(R Z4996 u100 100),Z547,Z547⟩,⟨Z1574,(R Z5753 u107 107),Z1574,Z1574⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6964,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3712⟩,⟨⟨(R u7 Z725 7),(R (R Z5259 u86 86) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1770,Z6158,Z1770,Z1770⟩,⟨(R u126 Z2815 126),(R Z7198 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z3984 u86 86)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4739 u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1082,Z5438,Z1082,Z1082⟩,⟨Z2177,Z6727,Z2177,Z2177⟩,⟨Z3231,Z7608,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z424 65),(R Z4870 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1372,(R Z5608 u107 107),Z1372,Z1372⟩,⟨(R u126 Z2380 126),(R Z6845 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3501⟩,⟨⟨Z582,(R Z5197 u86 86),Z582,Z582⟩,⟨Z1606,(R Z5794 u107 107),Z1606,Z1606⟩,⟨Z2613,(R Z7043 u28 28),Z2613,Z2613⟩,Z3776⟩,⟨⟨Z784,(R Z5315 u100 100),Z784,Z784⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z6322 u80 80),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u117 Z2866 117),Z7268,(R u117 Z2866 117),(R u117 Z2866 117)⟩,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4228 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z899,Z5350,Z899,Z899⟩,⟨Z1957,Z6438,Z1957,Z1957⟩,⟨(R u121 Z2951 121),(R Z7415 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4785 u93 93),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u71 Z1169 71),Z5492,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2244,Z6756,Z2244,Z2244⟩,⟨Z3337,Z7729,Z3337,Z3337⟩⟩,⟨⟨Z482,Z4946,Z482,Z482⟩,⟨Z1433,(R Z5664 u100 100),Z1433,Z1433⟩,⟨Z2431,Z6890,Z2431,Z2431⟩,Z3610⟩,⟨⟨(R Z650 u93 93),(R (R Z5224 u86 86) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1701 65),Z5986,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2665,Z7106,Z2665,Z2665⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4403 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,Z5379,Z969,Z969⟩,⟨(R u104 Z2071 104),(R Z6566 u28 28),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z3020 57),(R Z7465 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4808,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1232 u86 86),(R (R Z5522 u93 93) u100 100),(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨Z2260,(R Z6789 u80 80),Z2260,Z2260⟩,⟨Z3385,Z7778,Z3385,Z3385⟩⟩,⟨⟨Z512,(R Z4969 u93 93),Z512,Z512⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5687 u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u104 Z2491 104),(R Z6933 u80 80),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3661⟩,⟨⟨(R Z703 u94 94),(R Z5245 u86 86),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1755,Z6086,Z1755,Z1755⟩,⟨(R u117 Z2761 117),Z7155,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3883⟩⟩,⟨⟨⟨Z88,Z4562,Z88,Z88⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5411,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z2131 u107 107),Z6698,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7578 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4843 u100 100),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1336 u94 94),(R Z5576 u93 93),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2323,Z6822,Z2323,Z2323⟩,Z3443⟩,⟨⟨Z553,Z5002,Z553,Z553⟩,⟨Z1585,(R Z5759 u107 107),Z1585,Z1585⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6984,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3722⟩,⟨⟨(R u71 Z748 71),(R Z5274 u86 86),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1788,Z6190,Z1788,Z1788⟩,⟨Z2832,Z7219,Z2832,Z2832⟩,Z4010⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4748,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1129,(R (R Z5445 u100 100) u107 107),Z1129,Z1129⟩,⟨Z2186,(R Z6733 u80 80),Z2186,Z2186⟩,⟨Z3254,Z7627,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z431 65),Z4877,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,(R Z5622 u107 107),Z1379,Z1379⟩,⟨(R u126 Z2388 126),Z6852,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3517⟩,⟨⟨(R Z594 u80 80),(R Z5201 u86 86),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5806 u107 107),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2634 u52 52),Z7050,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3784⟩,⟨⟨(R u1 Z819 1),Z5322,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1894 u53 53),Z6350,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7275,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4082⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27696 ok27696)
