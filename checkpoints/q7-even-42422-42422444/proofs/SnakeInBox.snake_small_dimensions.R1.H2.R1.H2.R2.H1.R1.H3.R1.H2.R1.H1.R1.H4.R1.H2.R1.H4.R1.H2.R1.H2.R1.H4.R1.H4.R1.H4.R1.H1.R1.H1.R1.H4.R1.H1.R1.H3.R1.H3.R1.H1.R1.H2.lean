import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s18222 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080983764853407834) (lf 155653) (lf 155653)) (node (lf 12819226795) (lf 122058944790596) (lf 12819226795) (lf 12819226795)) (lf 131407143297191) (lf 139647305891912)) (node (node (lf 42334217805837) (lf 1130511268676403222) (lf 42334217805837) (lf 42334217805837)) (lf 1144019320927797406) (lf 2007251) (lf 94565113888796)) (node (node (lf 720660063086346376) (lf 16846143582) (lf 720660063086346376) (lf 720660063086346376)) (lf 15906480331) (lf 3178765) (lf 981879282807029804)) (node (node (lf 11208532131) (lf 87970325725196) (lf 11208532131) (lf 11208532131)) (lf 123709622493337) (lf 3473785) (lf 1026926274868150330))) (node (node (node (lf 1335443) (lf 1130494775062216712) (lf 1335443) (lf 1335443)) (node (lf 12282388627) (lf 8191327255104513048646) (lf 12282388627) (lf 12282388627)) (lf 66527500738633) (lf 1117019160485757030)) (node (node (lf 1140957193) (lf 1130514567479771162) (lf 1140957193) (lf 1140957193)) (lf 55531042054213) (lf 2023543) (lf 1035927976698888220)) (node (node (lf 86871821664394) (lf 1130534361507938372) (lf 86871821664394) (lf 86871821664394)) (lf 1966284) (lf 3293463) (lf 8265096202707324796972)) (node (node (lf 1368103) (lf 7305631310497920057364) (lf 1368103) (lf 1368103)) (lf 12913153249393756454942) (lf 83572212711448) (lf 119853881704506))) (node (node (node (lf 13221568645) (lf 1130493675819008012) (lf 13221568645) (lf 13221568645)) (lf 9076653868811560468630) (lf 1957999) (lf 7084360455804573614104)) (node (node (lf 117110136283283) (lf 1130496975964553252) (lf 117110136283283) (lf 117110136283283)) (lf 12027628456416746422278) (lf 206716307046488) (lf 918839882200645660)) (node (node (lf 6375596059) (lf 1130534363252768862) (lf 6375596059) (lf 6375596059)) (lf 121510599237829) (lf 3350935) (lf 1035926877187407924)) (node (node (lf 1908901) (lf 8191327227616722354196) (lf 1908901) (lf 1908901)) (lf 15101321377) (lf 94567328710700) (lf 1144019866924679232))) (node (node (node (lf 1122313) (lf 1130496974890811412) (lf 1122313) (lf 1122313)) (lf 69823350956091) (lf 1144046262788341934) (lf 954846691000483864)) (node (node (lf 6715326495144419672198) (lf 1130525563401519142) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1663051) (lf 1148555360443678910) (lf 1144040757645852700)) (node (node (lf 35736342732825) (lf 127552476479496) (lf 35736342732825) (lf 35736342732825)) (lf 1108007568218308758) (lf 3440993) (lf 8486367065097252634678)) (node (node (lf 11611234469) (lf 107762877497376) (lf 11611234469) (lf 11611234469)) (lf 1603338648727093284) (lf 7114014727) (lf 1008922871206674504)))) (node (node (node (node (lf 286739) (lf 9150621013826612281444) (lf 286739) (lf 286739)) (node (lf 16174669997) (lf 118760544075846) (lf 16174669997) (lf 16174669997)) (lf 9076843046387410583718) (lf 1035947770123173978)) (node (node (lf 94567463469188) (lf 1130522263792844822) (lf 94567463469188) (lf 94567463469188)) (lf 12953567392) (lf 2023603) (lf 819754091852234780)) (node (node (lf 972865490711117960) (lf 1130512370872401982) (lf 972865490711117960) (lf 972865490711117960)) (lf 13758931085) (lf 3293453) (lf 1080958476085575724)) (node (node (lf 15235113123) (lf 118756651761676) (lf 15235113123) (lf 15235113123)) (lf 9224371956933029675210) (lf 3416479) (lf 116553870278714))) (node (node (node (lf 1089541) (lf 1130507969201946632) (lf 1089541) (lf 1089541)) (lf 134152566751380) (lf 16175145191) (lf 83566776254488)) (node (node (lf 1543675923) (lf 1130493677161185312) (lf 1543675923) (lf 1543675923)) (lf 125907840311491) (lf 8523800631) (lf 105557411708956)) (node (node (lf 18143888236565) (lf 1103503967784779846) (lf 18143888236565) (lf 18143888236565)) (lf 1745107) (lf 3178785) (lf 1035922479409578028)) (node (node (lf 10847144912192639614982) (lf 8191102047635353419796) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 15101321435) (lf 94567328481308) (lf 1144039658134208570))) (node (node (node (lf 11074183301) (lf 1130507969470382092) (lf 11074183301) (lf 11074183301)) (lf 532539) (lf 62129856929839) (lf 1008889885857628184)) (node (node (lf 810731505810817156) (lf 1130512369127571492) (lf 810731505810817156) (lf 810731505810817156)) (lf 15503777987) (lf 2056411) (lf 105560230330396)) (node (node (lf 10805829787) (lf 7305577260705321746440) (lf 10805829787) (lf 10805829787)) (lf 9003002018649834406084) (lf 3227975) (lf 8855473082258443518004)) (node (node (lf 1400875) (lf 87970996813846) (lf 1400875) (lf 1400875)) (lf 1013431976714764448) (lf 1008905281637974068) (lf 8412697187890150195264))) (node (node (node (lf 9740205138888510980100) (lf 1103489670777962516) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 96114251527134608856825886) (lf 202317723713640) (lf 1026904285038542872)) (node (node (lf 48929945346069) (lf 1130507971483648042) (lf 48929945346069) (lf 48929945346069)) (lf 58829979607107) (lf 3227907) (lf 810742494819418156)) (node (node (lf 87045020344130017658339344) (lf 7969885227341442498568) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 53332287332377) (lf 3506533) (lf 981884781439172662)) (node (node (lf 1433647) (lf 127554087092256) (lf 1433647) (lf 1433647)) (lf 9003074085041039229092) (lf 136348770959418) (lf 1117015860944044104)))) (node (node (node (node (lf 1106053) (lf 9150666050922397696102) (lf 1106053) (lf 1106053)) (node (lf 1974445) (lf 118760812511306) (lf 1974445) (lf 1974445)) (lf 62129454243941) (lf 1144034161448697946)) (node (node (lf 647185) (lf 1130493676758532122) (lf 647185) (lf 647185)) (lf 5033746499) (lf 1859795) (lf 954862082686615580)) (node (node (lf 50029725442067) (lf 1130531062570352702) (lf 50029725442067) (lf 50029725442067)) (lf 6375989323) (lf 3244303) (lf 8412580083304722071596)) (node (node (lf 12148121765) (lf 82473304375316) (lf 12148121765) (lf 12148121765)) (lf 14832853205) (lf 83571943637016) (lf 126450682888250))) (node (node (node (lf 4630585349) (lf 1103503963624030216) (lf 4630585349) (lf 4630585349)) (lf 34638307581975) (lf 61030076604459) (lf 1008889885857382424)) (node (node (lf 12013707411) (lf 1130507970812559392) (lf 12013707411) (lf 12013707411)) (lf 125907840311429) (lf 17114783927) (lf 119852807700508)) (node (node (lf 18143888187405) (lf 1130534361642156102) (lf 18143888187405) (lf 18143888187405)) (lf 1794259) (lf 3227943) (lf 7084369478396991160372)) (node (node (lf 15503581351) (lf 7305793440084505690132) (lf 15503581351) (lf 15503581351)) (lf 17114587355) (lf 119856096296988) (lf 131948912394298))) (node (node (node (lf 73735) (lf 1130514566540247052) (lf 73735) (lf 73735)) (lf 532533) (lf 110621361578709332299202606) (lf 8265006119719660945432)) (node (node (lf 1237015) (lf 1130496976098770982) (lf 1237015) (lf 1237015)) (lf 40136939708425) (lf 137455329968348) (lf 125351037042716)) (node (node (lf 10671579287) (lf 91268592222216) (lf 10671579287) (lf 10671579287)) (lf 14967054487) (lf 3195211) (lf 100060390441014)) (node (node (lf 90068884532267570048622602) (lf 118757322850326) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 15504023779) (lf 100064886734902) (lf 8855464081656258527296))) (node (node (node (lf 221195) (lf 1130534358286712852) (lf 221195) (lf 221195)) (lf 140200686117039) (lf 16175194345) (lf 1143997876692402200)) (node (node (lf 18143619751945) (lf 1130522265135022122) (lf 18143619751945) (lf 18143619751945)) (lf 99740291233317385788735498) (lf 3482023) (lf 8855247897879028072492)) (node (node (lf 123708011454623) (lf 8560262102494514708488) (lf 123708011454623) (lf 123708011454623)) (lf 66526963769417) (lf 3408241) (lf 9371981917422762115126)) (node (node (lf 4228243495) (lf 7305793449980110340134) (lf 4228243495) (lf 4228243495)) (lf 1892455) (lf 105562444988480) (lf 1080990361923141704)))) (node (node (node (node (lf 1204359) (lf 1130485978969063432) (lf 1204359) (lf 1204359)) (node (lf 12282405043) (lf 7305793463174249873470) (lf 12282405043) (lf 12282405043)) (lf 62129454243913) (lf 1117015861950873696)) (node (node (lf 1302663) (lf 1130507970409906202) (lf 1302663) (lf 1302663)) (lf 13624729795) (lf 2040053) (lf 100059450884124)) (node (node (lf 85231410240267290920763402) (lf 1130514570298343492) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 7449862223) (lf 3227925) (lf 1008900880974020652)) (node (node (lf 15369281669) (lf 7305604288900155785236) (lf 15369281669) (lf 15369281669)) (lf 14832804045) (lf 1008889888475185176) (lf 139646433034298))) (node (node (node (lf 4630814725) (lf 1130484879725854732) (lf 4630814725) (lf 4630814725)) (lf 1107989974220161190) (lf 16175177901) (lf 7084324427007554584600)) (node (node (lf 1220629) (lf 1130522264463933472) (lf 1220629) (lf 1220629)) (lf 1026932878448541828) (lf 2039929) (lf 131948912001052)) (node (node (lf 4228128799) (lf 1130534361910591562) (lf 4228128799) (lf 4228128799)) (lf 1531272257522516036) (lf 3244331) (lf 864790089333997620)) (node (node (lf 15637733541) (lf 7969885233938512265236) (lf 15637733541) (lf 15637733541)) (lf 193520556818520) (lf 136348502523932) (lf 981890277923422272))) (node (node (node (lf 1122439) (lf 1130488178797658132) (lf 1122439) (lf 1122439)) (lf 434205) (lf 139654084813030) (lf 1008889885857742872)) (node (node (lf 10256632915856606773254) (lf 1103490771497566246) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 48933166948361) (lf 1720444884563640382) (lf 119853881704476)) (node (node (lf 14966579351) (lf 108860778528776) (lf 14966579351) (lf 14966579351)) (lf 999917878626533526) (lf 3277151) (lf 100062672142390)) (node (node (lf 94569476931722) (lf 8560181045397803286550) (lf 94569476931722) (lf 94569476931722)) (lf 15504007331) (lf 119855827861562) (lf 9371981922920320254016))) (node (node (node (lf 1269899) (lf 1130496975025029142) (lf 1269899) (lf 1269899)) (lf 864796144030826654) (lf 1974505) (lf 864785690750451740)) (node (node (lf 119307280507029) (lf 16443293766) (lf 119307280507029) (lf 119307280507029)) (lf 119860392116362) (lf 3211529) (lf 9371765739143089799212)) (node (node (lf 1335331) (lf 7969660049559096819724) (lf 1335331) (lf 1335331)) (lf 15101272277) (lf 3375481) (lf 918839882200645690)) (node (node (lf 1433767) (lf 108863060230186) (lf 1433767) (lf 1433767)) (lf 61029808136231) (lf 125353654517832) (lf 9150593983432754987092))))) (node (node (node (node (node (lf 286725) (lf 1144034160576118874) (lf 286725) (lf 286725)) (node (lf 16040452263) (lf 127556503011396) (lf 16040452263) (lf 16040452263)) (lf 9076870068535266394310) (lf 1008922873824018516)) (node (node (lf 80999653353768227677749252) (lf 1103490770423824406) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 1581121) (lf 2056439) (lf 1080958476085461020)) (node (node (lf 7969714099905612644488) (lf 16846225512) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 13758980237) (lf 3195149) (lf 1026915279751823404)) (node (node (lf 11476967587) (lf 7305631306099873546252) (lf 11476967587) (lf 11476967587)) (lf 1117015867454554264) (lf 3506553) (lf 105560230330426))) (node (node (node (lf 1597587) (lf 1130496974085505032) (lf 1597587) (lf 1597587)) (node (lf 1482805) (lf 8560262136579375169606) (lf 1482805) (lf 1482805)) (lf 66528037642313) (lf 1117024658312331376)) (node (node (lf 2214731789) (lf 1130525562596212762) (lf 2214731789) (lf 2214731789)) (lf 55531042086981) (lf 8523817079) (lf 100062672109596)) (node (node (lf 119857371897994) (lf 1130514570432561222) (lf 119857371897994) (lf 119857371897994)) (lf 1966304) (lf 3326231) (lf 8486484153190006341676)) (node (node (lf 30239724199971) (lf 7969714097152671875092) (lf 30239724199971) (lf 30239724199971)) (lf 105785658228184424664121374) (lf 1116976279532273688) (lf 1144034160575987770))) (node (node (node (lf 10000375941) (lf 1130494775330652172) (lf 10000375941) (lf 10000375941)) (lf 4228341787) (lf 62129856929895) (lf 819738698957897752)) (node (node (lf 99516071190661) (lf 16845668388) (lf 99516071190661) (lf 99516071190661)) (lf 98531217785703672605851654) (lf 136905708437736) (lf 954868679756480540)) (node (node (lf 4228112407) (lf 1130534363923857512) (lf 4228112407) (lf 4228112407)) (lf 121510599237781) (lf 3178821) (lf 1080962874132201524)) (node (node (lf 15637717129) (lf 8560262109091584475156) (lf 15637717129) (lf 15637717129)) (lf 15101305049) (lf 1026915282369413164) (lf 8855355995265201438784))) (node (node (node (lf 40133852274697) (lf 16442884116) (lf 40133852274697) (lf 40133852274697)) (lf 69823350956087) (lf 139654017630382) (lf 9150539907251877609496)) (node (node (lf 1253401) (lf 1130531060959739942) (lf 1253401) (lf 1253401)) (lf 50033081294923) (lf 1148555360443547838) (lf 131948912394268)) (node (node (lf 53328528777241) (lf 130851011411976) (lf 53328528777241) (lf 53328528777241)) (lf 1777753) (lf 3514795) (lf 864791191127326774)) (node (node (lf 11611234445) (lf 108862389141536) (lf 11611234445) (lf 11611234445)) (lf 125909316706469) (lf 9060565050) (lf 1117009263874179144)))) (node (node (node (node (lf 548883) (lf 1144039658134257764) (lf 548883) (lf 548883)) (node (lf 1581231) (lf 122059079008326) (lf 1581231) (lf 1581231)) (lf 9076870068535266164902) (lf 1035947770391609434)) (node (node (lf 112159649513604) (lf 1130525562327777302) (lf 112159649513604) (lf 112159649513604)) (lf 1597507) (lf 2056419) (lf 98959939239964)) (node (node (lf 1269787) (lf 1130514569895690302) (lf 1269787) (lf 1269787)) (lf 14832738445) (lf 3326221) (lf 1116987273641410604)) (node (node (lf 1351717) (lf 127552744914956) (lf 1351717) (lf 1351717)) (lf 9224371956933029675162) (lf 3359103) (lf 119852807815226))) (node (node (node (lf 872488965) (lf 1130512367248523272) (lf 872488965) (lf 872488965)) (lf 1098977826827436180) (lf 16175145189) (lf 864774695634042904)) (node (node (lf 1812127763) (lf 1130494776672829472) (lf 1812127763) (lf 1812127763)) (lf 125908377182403) (lf 2040055) (lf 4832313372)) (node (node (lf 18143888236557) (lf 1130525565549002822) (lf 18143888236557) (lf 18143888236557)) (lf 14698586323) (lf 3244321) (lf 8855473077860397006892)) (node (node (lf 10847144912193109417990) (lf 107762072190996) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 17114603743) (lf 9328607260) (lf 126450951569466))) (node (node (node (lf 13221666949) (lf 1130511268005314572) (lf 13221666949) (lf 13221666949)) (lf 483381) (lf 69826572574823) (lf 1143997876692008984)) (node (node (lf 954846693886673028) (lf 1130514568150859812) (lf 954846693886673028) (lf 954846693886673028)) (lf 126457193447558) (lf 2056429) (lf 1080969471201902620)) (node (node (lf 10805829783) (lf 82472499068936) (lf 10805829783) (lf 10805829783)) (lf 9003002018649834406036) (lf 3260743) (lf 9371981916323250487348)) (node (node (lf 58827831877675) (lf 7305658333195195957270) (lf 58827831877675) (lf 58827831877675)) (lf 6913040483) (lf 1026919680415924276) (lf 8855419045659984740416))) (node (node (node (lf 10268778629) (lf 1130512368053829652) (lf 10268778629) (lf 10268778629)) (lf 96114251527134608588390430) (lf 24696987752) (lf 1035911484293300248)) (node (node (lf 18143619768329) (lf 1130511270018580522) (lf 18143619768329) (lf 18143619768329)) (lf 99739700883462732043010058) (lf 3252619) (lf 7084360466799689891884)) (node (node (lf 87046200935750735069642768) (lf 8191246156226359771144) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 66526426865737) (lf 3391851) (lf 9371927874227233570870)) (node (node (lf 3154468903) (lf 108862791794726) (lf 3154468903) (lf 3154468903)) (lf 9003056068993060733092) (lf 139647037456442) (lf 1035953265466703944)))) (node (node (node (node (lf 1204357) (lf 1144046255204073578) (lf 1204357) (lf 1204357)) (node (lf 16174817453) (lf 127556905664586) (lf 16174817453) (lf 16174817453)) (lf 66527500755045) (lf 1026943869403299936)) (node (node (lf 647215) (lf 1130494776270176282) (lf 647215) (lf 647215)) (lf 13356277955) (lf 1859763) (lf 1026919677798285340)) (node (node (lf 50031738724379) (lf 1130534361105285182) (lf 50031738724379) (lf 50031738724379)) (lf 7449731147) (lf 3260687) (lf 864785693569187884)) (node (node (lf 15369347237) (lf 7305586274501646270484) (lf 15369347237) (lf 15369347237)) (lf 14832853197) (lf 83572212072472) (lf 7114129466))) (node (node (node (lf 1409392645) (lf 1130525561388253192) (lf 1409392645) (lf 1409392645)) (lf 105015642841239) (lf 1630363545429098570) (lf 1026904284635299864)) (node (node (lf 14161191059) (lf 1130511269347491872) (lf 14161191059) (lf 14161191059)) (lf 125908377182341) (lf 2023655) (lf 123151745237020)) (node (node (lf 1302559) (lf 1130522267282505802) (lf 1302559) (lf 1302559)) (lf 1728707) (lf 3260711) (lf 864790088797077556)) (node (node (lf 15503646887) (lf 7969876226739257507860) (lf 15503646887) (lf 15503646887)) (lf 17114587295) (lf 123154362794012) (lf 139646433312826))) (node (node (node (lf 188423) (lf 1130525561656688652) (lf 188423) (lf 188423)) (lf 532525) (lf 140203907735783) (lf 8412580072309605793816)) (node (node (lf 84022336846697872777953286) (lf 16845684774) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 57730333745223) (lf 2089087) (lf 126450682888220)) (node (node (lf 12819095707) (lf 7969741112153366380552) (lf 12819095707) (lf 12819095707)) (lf 14564253847) (lf 3391829) (lf 981884780365168694)) (node (node (lf 90068884532267569981440010) (lf 127553416003606) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 15369789635) (lf 1144014369366392843) (lf 9371972915721065496640))) (node (node (node (lf 352267) (lf 1130488178931875862) (lf 352267) (lf 352267)) (lf 140200686117023) (lf 1974511) (lf 810742494416699420)) (node (node (lf 48930482233353) (lf 1130525563669954602) (lf 48930482233353) (lf 48930482233353)) (lf 981896882577490058) (lf 3514795) (lf 819749694074175532)) (node (node (lf 123708011454617) (lf 8781623031379431981064) (lf 123708011454617) (lf 123708011454617)) (lf 53332287234073) (lf 3457393) (lf 1144014369366818870)) (node (node (lf 7449468967) (lf 8560181054193896308774) (lf 7449468967) (lf 7449468967)) (lf 61029942616135) (lf 1026926277485690944) (lf 1117019159478976584)))) (node (node (node (node (lf 1335431) (lf 1130488177992351752) (lf 1335431) (lf 1335431)) (node (lf 12148170915) (lf 7969885260326791331908) (lf 12148170915) (lf 12148170915)) (lf 66527500755017) (lf 1144037459715145824)) (node (node (lf 1433735) (lf 1130511268944838682) (lf 1433735) (lf 1433735)) (lf 8338874188302428700867) (lf 2007269) (lf 864791188308672540)) (node (node (lf 85232590831888008332066826) (lf 1103500669115629636) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 16175079629) (lf 3162391) (lf 1035922479140896812)) (node (node (lf 99517413499013) (lf 7969687075554907602964) (lf 99517413499013) (lf 99517413499013)) (lf 1826911) (lf 1026904286984699928) (lf 112157300195386))) (node (node (node (lf 9463472261) (lf 1130485979237498892) (lf 9463472261) (lf 9463472261)) (lf 1107989974220161174) (lf 15906676941) (lf 774702703623634968)) (node (node (lf 46732801155093) (lf 1130525562998865952) (lf 46732801155093) (lf 46732801155093)) (lf 1026937276495052932) (lf 1693419988264484952) (lf 136347495383068)) (node (node (lf 6375612447) (lf 1130525566756962392) (lf 6375612447) (lf 6375612447)) (lf 1531272257522515988) (lf 3260715) (lf 7527136372163099492404)) (node (node (lf 1368201) (lf 8191246162823429537812) (lf 1368201) (lf 1368201)) (lf 193520556769312) (lf 139647305891868) (lf 1008911876090298432))) (node (node (node (lf 1237127) (lf 1130491477332590612) (lf 1237127) (lf 1237127)) (lf 368669) (lf 1144046262788341934) (lf 83569997840408)) (node (node (lf 12282175639) (lf 1130512369261789222) (lf 12282175639) (lf 12282175639)) (lf 57729259970569) (lf 1720444884563509310) (lf 1144034160575987740)) (node (node (lf 14966841503) (lf 111059801817096) (lf 14966841503) (lf 14966841503)) (lf 1108007568621060246) (lf 3318163) (lf 1144014369366425654)) (node (node (lf 95668988559498) (lf 7305631313796454940698) (lf 95668988559498) (lf 95668988559498)) (lf 1876069) (lf 119856096297018) (lf 1080969471202246720))) (node (node (node (lf 1400971) (lf 16442900502) (lf 1400971) (lf 1400971)) (lf 1144019871287656622) (lf 974931) (lf 94562832187420)) (node (node (lf 88520954929289) (lf 16845946950) (lf 88520954929289) (lf 88520954929289)) (lf 1679437) (lf 3227913) (lf 864785690750566444)) (node (node (lf 2617548835) (lf 82472767504396) (lf 2617548835) (lf 2617548835)) (lf 14564368537) (lf 3408249) (lf 954868679756480570)) (node (node (lf 1564847) (lf 127554758180906) (lf 1564847) (lf 1564847)) (lf 65427854647335) (lf 9329000520) (lf 1035947768177016922))))) (node (node (node (node (node (lf 548869) (lf 9372026973210245202010) (lf 548869) (lf 548869)) (node (lf 16040583343) (lf 130855037943876) (lf 16040583343) (lf 16040583343)) (lf 9076870068535266394278) (lf 1035944471588290644)) (node (node (lf 81000833945388945089052676) (lf 1130512368188047382) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 4362592289) (lf 2023651) (lf 1116987273641295900)) (node (node (lf 972865490711134356) (lf 16846274670) (lf 972865490711134356) (lf 972865490711134356)) (lf 14832738501) (lf 3244301) (lf 1035922479140782124)) (node (node (lf 11476983971) (lf 7305658327697637818380) (lf 11476983971) (lf 11476983971)) (lf 1794139) (lf 3187075) (lf 1080969471201902650))) (node (node (node (lf 1597603) (lf 16442785800) (lf 1597603) (lf 1597603)) (node (lf 99517816152213) (lf 8560289158177139441734) (lf 99517816152213) (lf 99517816152213)) (lf 132506789404901) (lf 774702701744455704)) (node (node (lf 2214731785) (lf 1130531060154433562) (lf 2214731785) (lf 2214731785)) (lf 97926090784102505085681668) (lf 8121147495) (lf 1080963973643681820)) (node (node (lf 119857170497674) (lf 1103500669249847366) (lf 119857170497674) (lf 119857170497674)) (lf 6107603027) (lf 3195163) (lf 1026915280154820652)) (node (node (lf 10846928735012479320070) (lf 8191075026037589147668) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 12913288357932668928030) (lf 1143997877296545816) (lf 1144037459110920250))) (node (node (node (lf 11074117765) (lf 1130496974353940492) (lf 11074117765) (lf 11074117765)) (lf 3959775259) (lf 69826572574827) (lf 7084369463003828371480)) (node (node (lf 117110136316053) (lf 1130507971080994852) (lf 117110136316053) (lf 117110136316053)) (lf 12027736546106405347334) (lf 136905708437720) (lf 1008911876090232860)) (node (node (lf 6375596055) (lf 76974940848136) (lf 6375596055) (lf 6375596055)) (lf 119311307415701) (lf 3162439) (lf 1116991671688036404)) (node (node (lf 1908873) (lf 8560289130689348747284) (lf 1908873) (lf 1908873)) (lf 15101304993) (lf 1035922481355735084) (lf 8412670166292385923136))) (node (node (node (lf 9739988966106397196292) (lf 16845537300) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 69823216705591) (lf 1974385) (lf 9371927857734559154200)) (node (node (lf 18143619768341) (lf 1130534359494672422) (lf 18143619768341) (lf 18143619768341)) (lf 58829979623499) (lf 3187075) (lf 139646433312796)) (node (node (lf 53330676293661) (lf 7969876220142187741192) (lf 53330676293661) (lf 53330676293661)) (lf 53332287332425) (lf 3375461) (lf 8855301946572114755638)) (node (node (lf 11611185293) (lf 118757993938976) (lf 11611185293) (lf 11611185293)) (lf 128108474179749) (lf 9329000506) (lf 119853881704520)))) (node (node (node (node (lf 548899) (lf 9150666049822886068324) (lf 548899) (lf 548899)) (node (lf 1974447) (lf 127556637229126) (lf 1974447) (lf 1974447)) (lf 9076870067985174806694) (lf 119856096428122)) (node (node (lf 918828891447050372) (lf 1130534358420930582) (lf 918828891447050372) (lf 918828891447050372)) (lf 4765294659) (lf 2056403) (lf 864790088797028380)) (node (node (lf 50029859676187) (lf 1130522266477199422) (lf 50029859676187) (lf 50029859676187)) (lf 15906480269) (lf 3162383) (lf 1144008871808286764)) (node (node (lf 12148056227) (lf 7305793435686459179020) (lf 12148056227) (lf 12148056227)) (lf 9224362949183415074970) (lf 3383707) (lf 123151745351738))) (node (node (node (lf 1409359877) (lf 1130514566271811592) (lf 1409359877) (lf 1409359877)) (lf 134152566636692) (lf 16712081641) (lf 83567715778584)) (node (node (lf 10134659219) (lf 1130496975696117792) (lf 10134659219) (lf 10134659219)) (lf 125908377247941) (lf 17114783975) (lf 112155286781980)) (node (node (lf 2214830107) (lf 1103509465343000646) (lf 2214830107) (lf 2214830107)) (lf 14295916739) (lf 3277089) (lf 1080958476085968940)) (node (node (lf 88859811120685952352403462) (lf 108861583835156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 15101321375) (lf 9060286492) (lf 1080990361923141690))) (node (node (node (lf 13221798021) (lf 1103490769752735756) (lf 13221798021) (lf 13221798021)) (lf 483373) (lf 69826438324327) (lf 864774696171208728)) (node (node (lf 954862087049461892) (lf 1130525563267301412) (lf 954862087049461892) (lf 954862087049461892)) (lf 48933166964805) (lf 2056413) (lf 1116998268757737500)) (node (node (lf 12819112095) (lf 84671522357256) (lf 12819112095) (lf 12819112095)) (lf 9003002017000365523092) (lf 3342663) (lf 9150666023434607001652)) (node (node (lf 90067113590792198824411146) (lf 107762206408726) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 7181475939) (lf 1116991672695062580) (lf 9371927879724791709760))) (node (node (node (lf 83572078723204) (lf 1130514567077117972) (lf 83572078723204) (lf 83572078723204)) (lf 106115691372719) (lf 16175194349) (lf 1080947480969691160)) (node (node (lf 48930482233367) (lf 1130512369530224682) (lf 48930482233367) (lf 48930482233367)) (lf 99740291179273090748661770) (lf 3260675) (lf 810742495758942252)) (node (node (lf 87046201075363972919787536) (lf 7969903241739952013320) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 48933972287513) (lf 3285391) (lf 1035927976967716918)) (node (node (lf 4228243499) (lf 118758396592166) (lf 4228243499) (lf 4228243499)) (lf 9003074083391570215076) (lf 139647305891898) (lf 1080989262411497544)))) (node (node (node (node (lf 1335429) (lf 1130480481410842632) (lf 1335429) (lf 1335429)) (node (lf 1974465) (lf 127557845188696) (lf 1974465) (lf 1974465)) (lf 57731273498697) (lf 1035951068658057312)) (node (node (lf 81605370723245044590002182) (lf 1130496975293464602) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 13624713411) (lf 1728691) (lf 1035926877187244060)) (node (node (lf 50031738740763) (lf 1103490773510832196) (lf 50031738740763) (lf 50031738740763)) (lf 6375989319) (lf 3293455) (lf 8855301941074556616748)) (node (node (lf 12148056197) (lf 7969669061156398088212) (lf 12148056197) (lf 12148056197)) (lf 15101305045) (lf 83572212318232) (lf 131948912115770))) (node (node (node (lf 2483134469) (lf 1130531058946473992) (lf 2483134469) (lf 2483134469)) (lf 105015642742935) (lf 16175177957) (lf 83569997479960)) (node (node (lf 10403111059) (lf 1130512368859136032) (lf 10403111059) (lf 10403111059)) (lf 1026937276964839618) (lf 16577781943) (lf 125351036928028)) (node (node (lf 2214846491) (lf 1130525565817438282) (lf 2214846491) (lf 2214846491)) (lf 1728659) (lf 3309863) (lf 98960878813236)) (node (node (lf 8486322024707295297670) (lf 8191237155624174780436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1144037465621479582) (lf 125353386082332) (lf 1144046255204073530))) (node (node (node (lf 319495) (lf 1130534357749841932) (lf 319495) (lf 319495)) (lf 532509) (lf 132507192058031) (lf 864774698452910104)) (node (node (lf 10256524826167014998022) (lf 1130507971215212582) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 48933166964745) (lf 69826438225983) (lf 131948912115740)) (node (node (lf 14966579355) (lf 104462731952136) (lf 14966579355) (lf 14966579355)) (lf 14966907031) (lf 3490133) (lf 1008906378532044854)) (node (node (lf 783720904639398026) (lf 7305793441184017317910) (lf 783720904639398026) (lf 783720904639398026)) (lf 15369789603) (lf 9060286522) (lf 1035933474525855808))) (node (node (node (lf 614411) (lf 1130491477466808342) (lf 614411) (lf 614411)) (lf 140200551833775) (lf 16175177961) (lf 819749693805658140)) (node (node (lf 88520954929301) (lf 1130534359763107882) (lf 88520954929301) (lf 88520954929301)) (lf 112163810721930) (lf 3383707) (lf 7084369473998944649260)) (node (node (lf 105563922088088) (lf 8560289124092278980616) (lf 105563922088088) (lf 105563922088088)) (lf 66526963769369) (lf 3482023) (lf 9372026953419035902006)) (node (node (lf 7449600047) (lf 8560262118987189125158) (lf 7449600047) (lf 7449600047)) (lf 61029942616103) (lf 1035933476472012864) (lf 139646433312840)))) (node (node (node (node (lf 1597575) (lf 1130491476527284232) (lf 1597575) (lf 1597575)) (node (lf 12148170899) (lf 8191246189211708604484) (lf 12148170899) (lf 12148170899)) (lf 66528037642341) (lf 1080989264223535204)) (node (node (lf 1433759) (lf 1103490770692259866) (lf 1433759) (lf 1433759)) (lf 1613893) (lf 2007253) (lf 100060390408220)) (node (node (lf 85232590957989897477251082) (lf 1130522266879852612) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 16107962572) (lf 3227927) (lf 1080958476085690412)) (node (node (lf 125906229502117) (lf 8191048004439824875540) (lf 125906229502117) (lf 125906229502117)) (lf 69825498701915) (lf 1026904287253135384) (lf 1008922871206674490))) (node (node (node (lf 10000343173) (lf 1130488178260787212) (lf 10000343173) (lf 10000343173)) (lf 1107986125593821334) (lf 15906676909) (lf 7822194189957278826520)) (node (node (lf 83418980732527781374738436) (lf 1130534359092019232) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1026937276964839556) (lf 206716307161192) (lf 139646432919580)) (node (node (lf 2080595991) (lf 1130534362850115672) (lf 2080595991) (lf 2080595991)) (lf 12544182333624451366932) (lf 3244351) (lf 7822284277342989189172)) (node (node (lf 1908903) (lf 8560181044298291658772) (lf 1908903) (lf 1908903)) (lf 15101321437) (lf 94567328596012) (lf 1035933474257174592))) (node (node (node (lf 1368199) (lf 1130493676355878932) (lf 1368199) (lf 1368199)) (lf 1564735) (lf 131957436235950) (lf 1116976278525247512)) (node (node (lf 12282159251) (lf 1130514568285077542) (lf 12282159251) (lf 12282159251)) (lf 57730333745161) (lf 140203773386943) (lf 1080989262411497500)) (node (node (lf 8191210140627843104918) (lf 118756383326216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1108004269683425430) (lf 3342687) (lf 864791188845625398)) (node (node (lf 1417261) (lf 108861986488346) (lf 1417261) (lf 1417261)) (lf 1603338648727339076) (lf 125353654517818) (lf 1144019866924957760))) (node (node (node (lf 1663115) (lf 16845553686) (lf 1663115) (lf 1663115)) (lf 1144019871287656606) (lf 811091) (lf 954857684640038940)) (node (node (lf 119307817394325) (lf 16845979722) (lf 119307817394325) (lf 119307817394325)) (lf 13758980293) (lf 3260681) (lf 94562832302124)) (node (node (lf 2885984291) (lf 7305586270103599759372) (lf 2885984291) (lf 2885984291)) (lf 16711950553) (lf 3424633) (lf 981890277923356730)) (node (node (lf 1958063) (lf 108864805060676) (lf 1958063) (lf 1958063)) (lf 131407143526599) (lf 131950724382792) (lf 8855473103149164445786))))) (node (node (node (node (node (lf 286731) (lf 8855473108646722584676) (lf 286731) (lf 286731)) (node (lf 1433773) (lf 111063962566726) (lf 1433773) (lf 1433773)) (lf 8781695141208057757862) (lf 1117009264881107028)) (node (node (lf 81000834017446539126980612) (lf 1130514567211335702) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 12953575585) (lf 2023635) (lf 1144008871808172060)) (node (node (lf 972865490711134344) (lf 1130511271360757822) (lf 972865490711134344) (lf 972865490711134344)) (lf 15906480325) (lf 3260685) (lf 94565114003500)) (node (node (lf 12013887651) (lf 108861046964236) (lf 12013887651) (lf 12013887651)) (lf 52232909840411) (lf 3219847) (lf 1116998268757737530))) (node (node (node (lf 7158066364012550996100) (lf 16845438984) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 134152566751396) (lf 15638257893) (lf 819738698689249304)) (node (node (lf 1204243) (lf 1130534358689366042) (lf 1204243) (lf 1204243)) (lf 117111747289283) (lf 8121147447) (lf 1144014369366392860)) (node (node (lf 981871590588432522) (lf 1130522267014070342) (lf 981871590588432522) (lf 981871590588432522)) (lf 5704933395) (lf 3244315) (lf 8855464070661142249516)) (node (node (lf 10847144907794593103878) (lf 8191093040436098662420) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12913288357382577569822) (lf 1143997877564981272) (lf 1080989262411497530))) (node (node (node (lf 13221601413) (lf 16845471756) (lf 13221601413) (lf 13221601413)) (lf 34638576050203) (lf 62129856929871) (lf 864774695634288664)) (node (node (lf 117110136283269) (lf 1130511269615927332) (lf 117110136283269) (lf 117110136283269)) (lf 12027736546106338197510) (lf 2089211) (lf 1026926274868150300)) (node (node (lf 6375858207) (lf 81372987424776) (lf 6375858207) (lf 6375858207)) (lf 121510330671253) (lf 3211591) (lf 1144013269854912564)) (node (node (lf 127554490237064) (lf 7305604289999667413014) (lf 127554490237064) (lf 127554490237064)) (lf 15101272225) (lf 1080958477897957420) (lf 8855392024062220468288))) (node (node (node (lf 79791760533807327459983364) (lf 1130507970007253012) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 96111964126363120197550110) (lf 202317723713640) (lf 9150593950447406153752)) (node (node (lf 13745439023113) (lf 16845717546) (lf 13745439023113) (lf 13745439023113)) (lf 58829979639883) (lf 3195139) (lf 1144046255204073500)) (node (node (lf 53330676293657) (lf 8191237149027105013768) (lf 53330676293657) (lf 53330676293657)) (lf 66526963769429) (lf 3391845) (lf 8486484158687564480566)) (node (node (lf 1062944631225090188) (lf 122056528871456) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 9003074085041039229124) (lf 131950724382778) (lf 1144034160575987784)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144040757645885542) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1581229) (lf 130855172161606) (lf 1581229) (lf 1581229)) (lf 1908841) (lf 1144034161180262490)) (node (node (lf 112161729912970) (lf 1130491477735243802) (lf 112161729912970) (lf 112161729912970)) (lf 5033730115) (lf 2056371) (lf 918833285130780700)) (node (node (lf 32437539397651) (lf 1130525565012131902) (lf 32437539397651) (lf 32437539397651)) (lf 5302214727) (lf 3211535) (lf 864785691287486508)) (node (node (lf 15369281699) (lf 8560181039900245147660) (lf 15369281699) (lf 15369281699)) (lf 15101305051) (lf 83571943604235) (lf 125351037042746))) (node (node (node (lf 2483101701) (lf 1130522262853320712) (lf 2483101701) (lf 2483101701)) (lf 1499191) (lf 1117024664621465828) (lf 954846689523630104)) (node (node (lf 10403094675) (lf 16845635616) (lf 10403094675) (lf 10403094675)) (lf 117111747289221) (lf 2089207) (lf 116553870163996)) (node (node (lf 15944730714125) (lf 1130531063107223622) (lf 15944730714125) (lf 15944730714125)) (lf 14295916691) (lf 3211559) (lf 1144008871808679980)) (node (node (lf 12282355879) (lf 127553281785876) (lf 12282355879) (lf 12282355879)) (lf 140202833862815) (lf 116557292929052) (lf 1144040757645852730))) (node (node (node (lf 1105927) (lf 1130512367516958732) (lf 1105927) (lf 1105927)) (lf 483357) (lf 69826438324303) (lf 7822284261949826400280)) (node (node (lf 954862087250813060) (lf 1130534359360454692) (lf 954862087250813060) (lf 954862087250813060)) (lf 57729259987013) (lf 1941725) (lf 119852807815196)) (node (node (lf 14966595743) (lf 87970057289736) (lf 14966595743) (lf 14966595743)) (lf 14967054535) (lf 3457353) (lf 864791188308705334)) (node (node (lf 90068884478223274941366282) (lf 108861718052886) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 7181492323) (lf 100059450884103) (lf 8412724209487914467392))) (node (node (node (lf 106507) (lf 1130525562193559572) (lf 106507) (lf 106507)) (lf 140200686117047) (lf 16175194345) (lf 1116976278525526040)) (node (node (lf 48929945346057) (lf 1130514568553513002) (lf 48929945346057) (lf 48929945346057)) (lf 99740291233317385855918090) (lf 3318163) (lf 8486313016404165951532)) (node (node (lf 123705863954585) (lf 8191327221019652587528) (lf 123705863954585) (lf 123705863954585)) (lf 66526426865689) (lf 3309935) (lf 8855473083357955145782)) (node (node (lf 7449468971) (lf 127554489745446) (lf 7449468971) (lf 7449468971)) (lf 9003074085041038983332) (lf 105562176553024) (lf 1117018059967332424)))) (node (node (node (node (lf 1597573) (lf 1130484879457419272) (lf 1597573) (lf 1597573)) (node (lf 131954281660588) (lf 130857453863016) (lf 131954281660588) (lf 131954281660588)) (lf 66528037642343) (lf 123154362876000)) (node (node (lf 1302667) (lf 16845586458) (lf 1302667) (lf 1302667)) (lf 14161584323) (lf 9224480056518695862450) (lf 1080962874132037660)) (node (node (lf 50031738707987) (lf 1130512371275055172) (lf 50031738707987) (lf 50031738707987)) (lf 7449731143) (lf 3326223) (lf 954857684640268332)) (node (node (lf 15369412773) (lf 8191029990041315360788) (lf 15369412773) (lf 15369412773)) (lf 15101305037) (lf 954846692946640920) (lf 136347495497786))) (node (node (node (lf 4630618117) (lf 1130534357481406472) (lf 4630618117) (lf 4630618117)) (lf 855784546461073558) (lf 16175177933) (lf 1116976278524887064)) (node (node (lf 12013756563) (lf 1130514567882424352) (lf 12013756563) (lf 12013756563)) (lf 954875284410613892) (lf 2023607) (lf 7114014748)) (node (node (lf 2214846487) (lf 1130531063375659082) (lf 2214846487) (lf 2214846487)) (lf 1744981) (lf 3195179) (lf 1026919677798334516)) (node (node (lf 1368229) (lf 8560172037099036901396) (lf 1368229) (lf 1368229)) (lf 1843297) (lf 126453166161948) (lf 954868679756546112))) (node (node (node (lf 581639) (lf 1130485979774369812) (lf 581639) (lf 581639)) (lf 434221) (lf 140203907735727) (lf 954846689523990552)) (node (node (lf 10256632915856673923078) (lf 1130511269750145062) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 57729259986953) (lf 1720444884563640414) (lf 1144026463994478620)) (node (node (lf 12819095703) (lf 107761266884616) (lf 12819095703) (lf 12819095703)) (lf 1108007568621060294) (lf 3244383) (lf 1035927976698921014)) (node (node (lf 95669055742090) (lf 8191246163922941165590) (lf 95669055742090) (lf 95669055742090)) (lf 15504007363) (lf 9328721978) (lf 8855473088855513284672))) (node (node (node (lf 1155211) (lf 1130494776001740822) (lf 1155211) (lf 1155211)) (lf 140200551833759) (lf 1974509) (lf 94561892663324)) (node (node (lf 84122774184073) (lf 16845881406) (lf 84122774184073) (lf 84122774184073)) (lf 119860459298954) (lf 3178761) (lf 819749697295401004)) (node (node (lf 123158188531864) (lf 7305577262904345001996) (lf 123158188531864) (lf 123158188531864)) (lf 66526426767385) (lf 3252619) (lf 105557948629050)) (node (node (lf 1433771) (lf 8781623047872106397734) (lf 1433771) (lf 1433771)) (lf 57731273252903) (lf 1116998270033264704) (lf 1117024657037197384)))) (node (node (node (node (lf 1204363) (lf 1130493675550572552) (lf 1204363) (lf 1204363)) (node (lf 12282388643) (lf 8191327254005001420868) (lf 12282388643) (lf 12282388643)) (lf 62129454227529) (lf 1117018061242564708)) (node (node (lf 95668115947654) (lf 1130512368456482842) (lf 95668115947654) (lf 95668115947654)) (lf 46734412161093) (lf 2007221) (lf 981884780365135900)) (node (node (lf 85232590957989897410068490) (lf 1130525565414785092) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1835212) (lf 3277079) (lf 1144008871808401452)) (node (node (lf 125905692565637) (lf 87970862596116) (lf 125905692565637) (lf 125905692565637)) (lf 69825364451407) (lf 1035911486239457304) (lf 1035947767908483130))) (node (node (node (lf 11074084997) (lf 1130491476795719692) (lf 11074084997) (lf 11074084997)) (lf 1107989974220062870) (lf 15906480301) (lf 810731499703140376)) (node (node (lf 99516071190675) (lf 1130494776941264932) (lf 99516071190675) (lf 99516071190675)) (lf 1630279) (lf 206716307161176) (lf 105557948629020)) (node (node (lf 4228112411) (lf 1130531064717836382) (lf 4228112411) (lf 4228112411)) (lf 1531272257522401300) (lf 3277119) (lf 8412580087702768582708)) (node (node (lf 1351817) (lf 8191264177221939052564) (lf 1351817) (lf 1351817)) (lf 15101321433) (lf 94567060275244) (lf 1080969471201968192))) (node (node (node (lf 1630343) (lf 1130494775867523092) (lf 1630343) (lf 1630343)) (lf 35738356244535) (lf 139654084812974) (lf 8265096191712208519192)) (node (node (lf 12282224791) (lf 1130522264866586662) (lf 12282224791) (lf 12282224791)) (lf 12101532535098123534404) (lf 1148555360443678942) (lf 126450951569436)) (node (node (lf 1318945) (lf 122054918258696) (lf 1318945) (lf 1318945)) (lf 1108007568620961942) (lf 3408225) (lf 8043645207327418089526)) (node (node (lf 24741897609229) (lf 7305793443383040573466) (lf 24741897609229) (lf 24741897609229)) (lf 1603338648727339044) (lf 126453166161978) (lf 9372026958916594040896))) (node (node (node (lf 24740152582149) (lf 1130507970141470742) (lf 24740152582149) (lf 24740152582149)) (lf 1144019871287591070) (lf 2056437) (lf 1026915279751708700)) (node (node (lf 119307817394313) (lf 16443441240) (lf 119307817394313) (lf 119307817394313)) (lf 14832738507) (lf 3293449) (lf 954857684640153644)) (node (node (lf 2886000675) (lf 7305604284502109274124) (lf 2886000675) (lf 2886000675)) (lf 15101272217) (lf 3449251) (lf 1008911876090232890)) (node (node (lf 11745452199) (lf 118760409858116) (lf 11745452199) (lf 11745452199)) (lf 135805726941383) (lf 136348770959432) (lf 9371981937213971415130))))))
set_option maxRecDepth 524288 in
private def p18222 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b8e039806f10f2078c41d4ae189920c4418a8887148e221256fc14902a601441188acd11620294075806509ee161428d858c95bb076c01081248b1b054c0a488b101d604cc028858d10ce02a406a458d812e163256dcadb114d07860c181e095b7091c47a4aaf83ee23422a6c5410a99078e03b81e303ad28ee55780949173029456888aa914b01ec0c248898256011442341e180f607840ec472d8e5e1cb2409c48b0906131c570480f848e0462405c0ab01a51f760fd827e8a130144052813702d2034c3ed852a83ff156c284404580ee07940224185830a07fc0ed47d580260492397c72f10ea03cc40c472f81de03b440e472d911222e4075882e8e5303d4144458988e6117a279c32506de13ca2bfc4a3097915f62bf857c8aa716242a9472585f2242a389c2830fba2b7451d46f780aa29940d28aa11129162e29881a48247048c2478483098e1bdc0fd8713112e049c56a815304fe08f4107821503661cb422d858b0e511c4e37b81fb08fe123c2458483098e132c3978211041e204c13d827f02a6055c392823c8def2b6c23f848f0916120c26384cb15be226437b8211041e1f743898261102608e4392c1b7037a06cc45283e9101e1044405471395b62b7c44c86f7041e1f741038211091e120c38981b304711c4e263845b0faa229a37bcadf11322b6c23f848f0916120c26384cb0e5e098413287130dee08543968239036e06f40d988a507d21ca420887248fbb131c571825f04ca1f72571c4c70ee609843b14adf824e2b6c2478483098e08ec56f820f0e5e2b8c37b4adf891e120c11d8adb098e2b7c3b187dd15c7099447b4adf891e120c11d8adb098e23dc130825f0ee52b6e247848314761c1c10782070f062b7c44b812704762b6a570c45f08092b7e263827f02a6225a091c48f0906131c1268a3b024607ec44b812715aa054c13f823d042a06cc3d887ab08b6162a091c24d0246225a56ec2630eb12b660db8238824728ec2478483024e08ec3ac812315b21e0a091c5e509920a240a4812295b71d6456cc26311ed2b5e485831312252b4e03c8ad295ab131c0fd815305012b4e0ec81d70042027452c4ad1829229ea093c151024d2b3e03c858d89921632566c079099200b4433858d815e04922c5c44b1209136e2c6858b09b52b2e44a8431114128e651c881a959313242638a30958f122c24184c7157b118c22f84290811298618a83111579216604b8a6090732b1c42c8839025220f242cc13102562162563c85b111e04bc41f4abb957621cc09a8874958b13244778a4711d92b0e26482f70fae0bec560c02b010913ee2bb84fa957f13241898317157b237452388da89d7014c275492f87ea0fe449747d7899201f452382f70606213a3eac4c70faa1f5c22587dc89d7025428884eb0a3a036255dc137027a223a07fc0ff06b52ae6263848f0906053411e8280956f23741fc89228a07161c2814ab594d2210a559c4c9112622841fc8a47113d15963658564848b09143d0452f80e601540bf8a9f039e14bc2c38536951b2a342984045808a0222558c135025602540428aaf8a1a16142804aad8612022a555c07700760222554c4c70f5e11143d54aa786260c5c4914aa582ae016c04f4aa380aa015c46d4aa182f2076a54fc17f034d2a761fc8a9a94d301dc2648a6895370a441634a99878e0d6a54bc43105220e1c178412780f2049a54ac3f905892a4e523892a952314740694a8f80ca000406947df951e02523edc5770a391f5e26387df0fb611343eb4a8f8a3a2a362bb8510951710c44434a8980e201cc44a4a878b0a146a42ec07702520224021885c94f3014c53c4a8580a600bc05280eb14c7019404a8a6309ed231e463881f05a2232201cc17d00e60c241818921127200e4147800e95070fc41634a8183f6131c107827e94ff0a0c117827a94fb053426381fb050e09fa53ac0ab00a629d253dc4c900f2048a438c871025601dc42a4573891e120c02d805d047a15ca272c4e509ee019253cc0ab14ef025453ac51114e713ac538c51d01a929be05680e094db147c2b6853294d7034c032851b0b0a13da100c07b040129a618182f694cf291c1b0456b8b1215aa277c535012a13bc28a41278992049a100c20103ad29960bf81a4824f02d40934a638b0a1432438c129025621c442a8a618086022252fc4c9062a0c4452ec931148e24e22b9c4c70132026c14044f189e215ca52dc197148929662648a5780f2049a13eca3306b909ee13e809d04f519fe22984e08b07093c33f44f38676155425f84f30b0513d627a858a94ab036c11e4a53894a106c25d44db8946136a528c49f14a113d627a8579097d294610c8228949f1c441248702949b128c25f44c589321312525c3b9149315f42bf85608193089405880c8948f01f414c82f8948b127c1134a438ada147a1acc4b306b2290602f82ca82eb052c07d817481ff016407f806c947f03f41c14a3d815a032a51dc4c70f650bce03e82f2890f120c1ad435f86be121c1ac43c5878a134251cc82d070e20ca51bc49f032e0fba51ac35b06b212cc5194a2b80fa0a545154a3380be0a4c1654a31829e0f041da4a2f80b20b2a516c05900d928ae17e82f29453129c1ba84be944f15ec2b3c5890acd1b2e2c6858a8893112412482550d711126365824f0f09111e22384490129) (ReplayFast.packedGroup 6 0x8c40f88133013a014426381ff0eb605dc2ad853503560fc42268463128105de02885211016038c077893b078e05da0ffc07103e2027404b8051048e044c47981db03ae078c0bc81dd10a60694050802b010607fc29a45d3846207c42e9464383ba07322e9c14f0b1702ac099805101b2147c2b685330df113fe451814f111d0e7e389823115ce07c412e80d1000e120c246839b02ba0e7c27f8261073a2a643aa44ff898e174c1cd80d1000e04cc02884c9090612341ad8361148e228418884ff012a13ac28880090aee162a27fc4c9148e001c04e80a1107a078c1e38acb064611cc453439f84ba0344003839b02ba2b9c263816f04c2044c353416f815601c409984c70eb60e7c1ce84eb0eaa05bc32180630ea1099e26484c715ce097c13187a284cb1324263875f0f9a09943be4125824a099c469815b01d60294003813300a2225c48080ab09fe230c3ba840089ff001c44b807101d60294099809700a2078444488e702d229d40f5852d012a15b418883150a0e2b0c47e440180a21002133c12501d60294003813300a213fc13388990156202c284851b025616140af884909ee019c022802f1189099e09984ff04ce03ac05281f10341099e27f8007024a03ac099809d00a2224c46a880b0fbe147442185770a7a078c46881ed048e099a3efc007112601c409280eb014a04cc04e809700a204ac0b484e50a5a091c2b688d10a0e075c0ee802b01051396055807109c904962638283024a08bc13d84ff91a608c40af8007113202ac07580a50266014427f80670eeb13dc2c2851b01a913fe04b8029005600c44248aad120d057e0af80d1000e057427f890705a20b64484834f121913fe0038899015601c407580a50266014406a851b0b0a140429484ff02d60edc18f82fb06122b0442444ff812e04a409588671092010c55644e5823206a65398526824b03ac05280070266014409288931016146c2c284f7035222fc200c02f00c906a6052805100ca00ac0228842830300ac200412581d602940038133030206a444881e1024a22520d4c0eb014a001c099809d00a2131c0bd81a109fe07cc2ad88a70a6a06a20c0c05101d604cc405851f0ada14cc28d858509ee029404e84c70302068403281f3000600bc16181a983520fc423144018256020a161c8f503c2233a0c0c0eb02660294092c1eb0341001e04e809709920554003812510b62382092c155024e027426388a5151e060409283190b12297a0c0c4c909061234039807514ce23ba092c8a503021dd40a4815502a6049c0998051024a23a445680a501d6100404a8511058615dc0008a908803229404e8483098e12340fa840111e90b0e3ba8149114a22b407580a509c904963ba8149024a03ac4574125858606043ba8153026601440928001159a034c0f687de824b0b0c0c087750266025c02884c9024a029c53542c381420b0a200c46308020d82272c05109c90b0e08581230292027426380a5107e29a416188b6951f0554480418182aa06044804a83813a131c187831312562504530c40108c522e64a0885f886224d20c0c007013a025c264818110b7216c56e88d090b7001c42f885b0eea052445580eb02a6235445c813300a201cc0f68a6290bf00b4567885e90b713245304181813a025c26484c703020c4418c831514be118c200892305f2008c092458d83ea23d2161c43115d506063ba88a511ce06042a5856d0a3e15242bb8511029204cc16188fd00ea163402881ed115e029404a42c382aa049c2648483091a299a0c0c22f013a026404b80510992216c54188c7030206d447e81b907e2291c17c890311f60a2c16b82c2918f025c02880610992232c52382f911920a2c14a88c705812a0e0288153045e216c54188a5151e239a541c09d0132025c264890b148e0be4484802505162a0c0da4a8f80e61dd40a4813303da2a14457485b914a042c091885b151b10c44734a6d950a230242dc22f00a2216c53683f11536241420088fa94db027404c84c7036a118c0c088ce90b701d445287750292054c099809d098e29b42318075114a01441f88a9b0802242445a885b11d929b648988bd11ea216e0f68a8490af0b441614775824e21f2003c14902aa054c0938133013a014442b800710ea21fc44580a503e22b8457180950a2215dc298809d012e29940d28aa110f11be604e809714ca069455088ac8343014427f855b0a6a0694004800314d5001e42b814902aa04cc04e809700a22ba40f881a1000e22ec07584ff0ab614d453281a5154223ca27fc05109fe148454741a195d207c442b81490266027402880a5014220fc56781e310b622b407380a914ca29b4069400795d207c442b8133013a014426381a10ada144c29981a50356001c1f8809508c6111e18c8a5e83432ba40f88857024e054c2478483034209040858123029204cc04e8051098e2b7c57685d30df2084422f8775117a110c2238a8d03551be6263875b15a61be40e588ac95db052404e84c709aa2bae2c488bc95d3215c0a981490266014456688b1014a03ac03284f70b0a146c06b4ae78992131c3b582610ea52b9645b8a4711692b7e28f813300a203ac06b485795be215a272c4e50a19215e093815511162b840a9887f03e2052443a80a50266014404e8ae3012a14342c284f7159e215c01680f100c9)) (q (ReplayFast.packedGroup 6 0x161c29280a70096011c46b888b10de214c055812f0231029e0a7814b0b160a945308247000e04944528a89111204cc028858d012a143c2c38537014e05e40e988d71171029e0a7814b11ae162c1528a61048e04cc0038125114a2a2444480510b1a025428785870a4a02644238097004e029c08c893b0aa214dc533893510a60a4453548478b160a945308007024a22945448889026601442c680950a1e161c2a885370a4a0afc245848d002e0a2c14d884b048e22cc53388470296053c4458935015610c408c8a7384b60742423c247000e04944528a890266014404a850f0b0e14dc292884702b224d453988ba908f091c0038125114a2a240998051012a143c2c385370a4a211c443887514e710c40e98009025a0462423c247000e04944528a890266014404a850f0b0e154429b85250156046449d8847107e22dc535c43103a20204176484782660144075884694cf04cc0288941029e056445e888d01d624ec42348b3857e120c246839b1166052c1b04a61824a22940038a5f82462b2c45348b384ba04cc459893b14be04ac12288bc94bf214442a838705e310c4178493b812e2ab2459c247098e04741c3893909aa1af2425c48b057e0a94246829b002e001c09288a51512222409980510b16163404a85130ada156428885770a3a14342c28529012e23d444a88ef0df22ab427246f784be1bdc479425f800e049445288950266014412f44e5824a22944568007112a04cc02888450256212c479825f82b221e4075880b09ca097c0b4484b8992131c26a83870db51be6099814f0df223ca2c6c1ed0b190a96444858b000e04944528a890266025c02884c905ee0be417e8a6905f60a9447a88eb03ea150c04a42a58516005c0118889000e04944528a89026601440f68095054a150c44d884b0056235c558814b1165235e1cd88c3857e20e6241848d06c1150e286858509ee01442a142a5800e04944528a89111204cc02881ed012a14342c284f7054a053c48f854380620cde1688068854b001c09288a515122224099805103da025428685850a8613dc28088c3116620fc01882d1054a021403383371072038c06548c383da22240038125114a2a2402888c302b2228c48f88d710a5230e0f68889000e04944528a8900a2230c440883b10e6235e0188ab09187001c09288a515122224099805103da0254286858509ee03ac423889b00620b440334847848e139409588469113162c18b890490b703ac2724857898e16223efc12b0d551dd621881d303a2002412d81188ebf131c53045d383da091c005800d023e0ba40e94319862613242e98319062e053c2774725948e24d20e7c125114a23a40038a89012e0144264802f02fa003c0e7828b08621c923aac0eb0a111d465538931061e24e2165c90f02b221fa135c50d012905be534890a824b162c092815702de07fe0ff81f303ea23520ffc8e503e2244a0b7c16f12090606534885482df09ac092815702de001c264818111c2243c45181ff11e6091c1658313062e13be5498934859707fc479817f000e228c0388133012e014426480950a1e14442c385770a6e15240e98431126a291c17c892b05160a541fc8857123d07fe00388a300e204cc04e8099012e014426481db004a05e417c89350626069c1f883f9059624aa0c0c31904d6001c099809700a213240c08123112607fc5448895159602542188a4705f21444559889f05160a542bb889b0a92215a0ffc0070266027404c809700a2076c0f1802502f220f403781a707e20fe4165889e83030c6413581250296055c099805100e2025428885130aee15b42a4855903fe13bc0c088b1116e1be626a8387074d060618c826b0266014403880950a2215dc2a481ff09de144c2b685590a1a1614280812502ae027404b875109aa1be41c388ef03ae078c0ee818110a11d46038809d012e23a40eb81e303ba060442446f982660e9a37bc4d5070e14f612187a289df027404b805109920b8417c802505160a540ed88eb11a20a1456241ff863209ac099805100e20254289856d0a7e14442bb85310a9214342c28501024a052c0ab8097099207fc52382f705f20bec145829514d213bc37b853d109e04ac56146f780e2235c42180310256021229ec05107f22a7a277c051115622d4459828587f2215a0ffc1330992091414281ff12150a1626a8247050a09a2122c4c9048a22c21cfc4310f4109ae092814b02ae05bc003809d09920294050888f116222ec45e883f03c629a44568245916e091c21883870f41069e27781a6824b049443e41ff870e05de218824482df04940ac887c824b123c24180d1024a234c0bb81ff04ba0904118826b015607c412e80d1000e04cc028853d02ba24040b7817b073d174e2648313062e2b9229ec2310ba609ae0f880070266027404b84ff0dee14c42bb853d04d61354453858b898e02742c4416f82de091c47381e1118505be264816f0ea507fe0ff88f68a6b10c447441ff813a03440928ab9115d05de09280d1000e02740bb81ff11322ae44474521829e056c45841ff82ee0a0c0ff88f6873f06ac0d241ff91a60494068809d098e2ae413d822f0b1607ac0f988ad117a0804108845e835714d42ad852101b105de14188d3024a0344003848f09060974118824115ce1c4c1cf84ff0ba60974068800702ba) (ReplayFast.packedGroup 6 0x27402884c9012a143c2c385250a6e01a4523875f02fa045c08c80090156074c545888c822f000401c817d0a2215dc28e815b073604cc08b8247059622c20bec5110aee147428685850a52056c09288a511d2097c4564069910a23b448480ab101d00e6000815900d2162c01c8093863222f201cc125114a000c09680930222044c0038a8902660144094812b00720c4c3eb888710da21440228859119607740be81cd0a7215dc28e80a6807304ac04981110226073c438885505ce0b8c0ee81e50f36074446780390a720a3e2bb84e8825b2b1418988f480d300040ac815b024a2294034812d048b1634454412d8002056c0ac80690226000c0038125114a2a24099809700a2132404a850f0b0e149429b855101f206f4523812d117a148445b85d308620bb40e882fb01020774047883e837b22d4094812b10d6213c0228859051e232207cc007024a2294544813300a2025428885770a3a14342c28529000623a456288ad10f223d4272804514d901a60018007024a22945448133013a1d7c45a888511da242409581ed109e011454288c88003000c0038125114a2a240998051098e034419b800102ba162c48281ef012a143428885850aee14a428e806901f2222c40588ba81f30494452800301a2001c000858b120a07bc19b8a89026613241c381bd148e22dc07c8886837b000c0038125114a2a2409988b5110a03e60758a7880d3001c09288a51512000c19b813300a203442c5890503de025428785870a6e13240898069048a24aa034c113000e04944528a8900060cdc099805101a200042c5890503de025428885770a3a152428785870a6e13241c38069148e22dc094812b10da2144022864310b101a60888133116a029c4424001824a000c19b88a501a2001c544813300a213240ab810f048e07b404a80f90a1e161c29285370b1604640008009039a074c0ee806912562504523885e80d3001c09288a5151204cc02880950a2a156c2b785130ada14fc286858509ee000c04e847f0916131c2658387039e13541348283042e06dc0de884108ca01a41f48451082a1ea219bc09d0992215c223892b15061c9207cc125114a000c0688157021e07b41238007151204cc02884c9012a143c28985870ada14dc29f858b01f224ac4a082459176291c094812b126a21bc429843110b207740e840f9821e07b412384c9070e073c26a826901f222d4523824481f31334263812902ca05843d2864b079203e443241cf89922972087c4c91212243c523838712150346562838711e5000e0038125114a2a2409980510b16222400188a7112a0cdc0f780948007000c2c58125114a132437b810f039e1e84068815b11d2244c44d85438862242a068c0d11185073e37b810f01a2000c0998051039e150c0ad852110b621fa2a1c6f701a222242c58007024a2294544813300a224142a1809503de152c430c0ab10f1150e0e786f70a85073e37b80d11112162c08881cf02b6152c43046f781a21bda087c10f01a2000c444858b000e04944528a890266014444088b9012a22cc46148b981a2001c09288a5151204cc28785870a4a046c055887c9103043c06880031112162c0038125114a2a240998051022e220404a854b1167056c454c8e903de244a2a5c125114a04cc04b8051099224140f788ad10f223cc1c380a711de147c17c856d05160a542a582c105a223aa440c003026614442bb851d0a860e6c0ad85210597029c16545438a2215dc28e850d0b0a14a4068800702660144263815d115e150c405c0eb02d229fc405454381a2025c264888b070e221c17c8543052a2202068c0031112162c0038125114a2a24099805101a2055c16588e9122607bc04a850f0b0e154444d8a971215226e0038125114a2a24444813300a2000c2c5891311d207bc04a809709920be42a18295120d043e15f8483091a043c44d814b029e0d8244dc1cf02b6073c0ab88c290c3073c0ab81251112001c4528a890266014404a85110aee1474457885d814e21f20e7c0031112162c0038125114a2a24099805111d2244c45881ef025204ac04a88671092143c02288590b0e23140ee84e70a6e073a425c4d5074d190e0ee86428df3052c37bc14f1185190e0038125114a2a240e681d102fa233c21888c6866f162c00380970992298417c8543052a226a152c8ad02522182147c17d0c85029e02880eb01a9000e0038125114a2a24444813300a2162c2c680950a2615b42ac85110aee147428685850a52132426382a514c2000c47a88ef0df222b427286f70a1a161427b8125114a0144094804510c22304021802f12760cdc47540038b160a945308007024a22945448889026601442c680950a1e161c29b8247000607340ee80a68007162c0038125114a2a24444813300a2163404a850d0b0a13dc001884105ae01a2053c0a70b160a945308247024a0a3c423c2d7108306f4481428f800e04944528a89111204cc028858b0b1a025428785870a4a14342c284f7036e01a4000802b005e0464454885d1081029e2c582a514c2091c0038125114a2a24444813300a2163404a850f0b0e154429b8525012e052c0a780a711ae247c4458941126a0a3c05584310232074417681dd05f602040478852814f053c0a5858b054a29841238007024a22945448889026601442c680950a1e))) (q (q (ReplayFast.packedGroup 6 0x22345188713015608c445e875902261d52134c8f500f60614472825d03fe04fc0388051012a14442bb854904d224c41aa8069111909a600084c9098e0a4413482d5127a0efc1da426980a20b0212fc5110aee14c4286858509ee23d403d818511ca09740ff800100a20b0c0fb817b0802076c0d280e300360084117823101c222320d0c2310341078e034887883a70efc4784069815608c4275400780d201c409f800680d3028403440078992291c0e9894112560c5c0f78051012a14442bb8549000e2504495831700a22a5447041d38992291c49582d11456247a0dec3f30f5506a647089410916120c495840d02fb0fe43d5411f83ee078a002c901023e001c002415d83f2018a003c1f9000d00160ae811f00ce05f40d481bd014207ec00241bd80ce047c0ae817d035201f426482f9052a0a2c0f48447028201c402880950a2215dc2a481fb00ce2414028810f11aa0a1448341a980fa132417c8295051607a42418a4709161034223814100e2014426382470352025405087d7030213543d783f9156906a6241848b081a131c0d484d50f5e1ecc221820d0f6906a628885770a92111c028893112420b44160417d823e001e264807d0002001a0aec8e703ee239c08f84c900fa05720b7c44508962aa40b1c1130dbd057e0ed801b013d05760ed802505f103e61c388dd02fe1354123814100e2143c28985870ada14dc29f80f8824b23bc263824709aa17b42f5809e823f0e1c47e411b9272122c24184c7081a2adc3d740f9839a094c134409183fa018e264806280cf07f442b406380fa001e17c801d013d000e23183f1034d0006263809d000e00040508003107a29a42c48a6080070004050809d0992000c0a6814f01f21f5c08d88570122018c48789351282091c1cf40638122046c00080a101f21f5c001814d0992131c08f87a10f46018c26a854280c7047c0998007024a2294544811b0006052c0a68091013a000442b80670a4e15dc28e888d0156014426480d500c61e2a08fc003029e052c241848d06b6000c0a6809d000203e442b8091048e244c05087d7121610c4424811b09920f1c3f2831f06460c2423c890705b62442048c09d024a000442b88a511ea000c0a688e9029e23cc26a814b10f202ac08d80910266014426484c7074e155c3f3857700c629c208dc003029e052c241848d06b603e4001814f013a049400080a110ae00e40a6810f0fae046c49a84d510a222940688247098e0f1c3cc831f06460c2423c891905b624da08dc0f90006053c04e812510ae00e445280d1029a043c123814b091a0e1c21884870002053c0508853078e1e4c18f8323061211e448f82db127d03e637c800280d329a44294005921e21241c3816e8007000405288ae80030494003809d0992000c000889f148e1d7c53040018006001c09288a5151204cc04e8051000200140a5814d029e074419b80950a1e161c29285370aa201a43af811f023603e4430411f899201a4523815d00ce047c0b14067911a019c489415d90f2047e055824f023d01a644288ed1212019e0558043848e047a002c0010006001c09288a5151204cc04e80510992131c021815b02b207442c5800500d2291c03380f90a4a161c287809503ca2b5c12387a30f4206a422788bc81f3046c08e80ab048e21fa033c09d024a000c0ad81d1000e2294544813300a204b40be8094800b162c021815b0002000c26484c701f200140048a4715ae091c3d187a1089e2412004c8b50ea204ac3eb400581f2162c04e81250006010c0ad81d102b2000400388a5151204cc02884c9012a143428785850b0e13dc29285370aa200240ae8a4702c602ac08f82471162242c0af80eb05e20014033416390fe221c2e982f082bb242412381bc81f3162c04e81250006010c0ad81d102b2229409680f88087049445280430b1624140f788e68087162c0928003066e000400388a5151204cc02880950086055c4828007024a2294544813300a2025428785870aa20004264815d02c6291c0e9800b01560bc444341d3915e001c09288a5151204cc02880950a2215dc28e885c82c7000c47d415d824a229447340438a2615b42ac850f0b0e154429b8525151204cc264815d0086047408d800b02c6091c4848913148e0bc448541638a2615b42ac850f0b0e15444748ac511e623d417584d505f60e8c1db831e808704cc04b84c902c600240e989091162291c094812b1216219c424843100860bbc17d808a83a713242638247037a1e8c3d08a4702cb135442f4009917a244c438824703ba047c00481cc82c7132426388e9115a0a9447988f509aa0e8c0b281630f9a1ca433241178a2e0252000c003000e04944528a890266027402884c90002052c0a6814f021e07440688337048e025428785130b0e15b429285370a7e162c47d8a470072024c08b80ab0231045e1238117126a135412a8268822f091c2188a728127222c1c38886807325041c381ce8003000c0928133013a1324000815b02b200e40e8811703a601a4523875f15ae091c0f281a9012507964468313110d06a6028885a80d305640ad8003000e04944528a890266014445a888500d202ac07581a883a72294476875f025907460e881ed03de24243af891283a3229447488ed0ebe163208bc039000205640ad8003000e04944528a890266) (ReplayFast.packedGroup 6 0xc4254081827e01c402880950a1e161c2a885370a4a000c264825f039e091c0bf85d305d6176c08e81cd05f602040ee808f10a90b8e0ff8003000213242458483098e10340f182e307f218243cf87ff048e0bde26a81f583ea23ca171c50f0b0e14dc292813f000601c412f824702fe0b8c08e42c58a8e0a2e2c38550840701f417b41e38992131c495893109aa1e8c307824703ea23b20e9c4d50a790686468811f1085043615f82c1058a0a2c14882f9156e24e2002c849023e23a2001c001000a000c08680a5014206840e981fb00ee0e9a086c451099200142638001076a01840fc8ac9021a0a0411a83bf0e5a041c0f185950226164a086c10d08a207e442b800102ba000c56b820288cb14a40b6445188a204342648005098e00041da848f09062b240fd83bf050215cc11e809f06aa036c03b88b5124e213c079812b0b2511462328441021a000c264890908a2291c56b446580ce2412101c1d1040511460ff8203821a0014001807100a224241aa834f10fe2434055813d01de29da0d0c4c9098e28c4458410d857e132400284c700020ed4001807100a2120c246810d02ba07e45648203120a1d440f481ef08c6025422881a11215118e08584c7026a2aec45882350501114614880510a2215dc2a48847058107a645284c9098e0ed4241848d11d206861df8281046a0d72086c2bf00060014038800100a20244482831703d20a142a485770a22025409a810d159222dc45881fb00c5043615f8091120a0c5c038800103d2014400282850a9215dc2888095021a045409a85450b0a140417081a1030200ac04282e50d6d0a1618b82bf0992131c00083b500a20a14145829105f22adc17682c485f3132403e82f883d307a40f781f303fe234403d83a78ae6027a142c3170992131c00083b500a20b0416382d507f20a1218cc465098e1ecc22582cb95521eb2001c005000213242478483098e097400180a50142060412381d300ee0b2c0f187d7146222dc45a88ab00be0d5418c824110ea22f41d1c231066f10c43ac42cb800a000c05280a103a601dc0c082470002078c53481a083c7017419b41d38992131c518883e83430afc264848b0906131c048840d146222dc45e88ab086205f20c0c4c9098e28c4456811f107d044647a811f10a902462458483098e078a006c5250a6e0b2a001c0010122091c001800d0222057403e84c9000a0be42638001076a007418c807d09920bdc52382e10916120c26381cf081a28c418d80090d7205bc35e4111801a000c0488247062e044403e84c905f20074000831882330b54168891c822301f4264800505f20a54263892103020b4451887df117900362648005098e000400183b500fa0be414a828b012207b409f807100a2025428885770a921474006811102ba0a92088c00300fa132400282f9052a291c2638001076a0a2c04881ed00e204fc02880950a1a161428885770a92003448b80310a1e161c273850102fe003c0888ac2801b014416082d505a20efc48e40038122091c09f800500e2000402884c9098e000c00681d31246017c1aa834f110e24cc05580ef01aa14742bb85270232068451888b70256214403b83368343221c0f681a111b9074e002809100060034000824706260b9c2f185e503a60cde0fc809e83a717942f1800104ba123c24183190ea2074c4728355046209043ac431983fa027a006c2bf00ce1d42001c09103da04fc002807100a2025428785110b0e15dc29285370a3a003400182cb12460d5444380ab069e035407789328007003404881ed00e204fc02880950a2215dc28e800505de080c00142ef80a224c40e9834f01560354077893c8007001404881ed00e204fc02880950a2215dc28e8247054a05fc03481d303fa000a0e9c93106aa2232034c13f00e201a2001c25d0002123c24180031262017c1aa809f0482223411885d0800701442638002801b02440f68071027e014404a85110aee152428785870a6e149412380050002132426381d305960ed4176800d05810bb616a83bf1265003629b852500e2002c006811905c7096c0e642cb848e07b409f80710ee9080e101885683a7074c0fc82cb10ae24e2165c09103da01c409f8051012a14442bb85490a1e161c29b8525000a174c09641d3857e122c24184c703a624e40f1c1fd1579074e04881ed00e204fc02880950a2215dc2a4850f0b0e14dc29280050002132426385d3025a0ed40fe82c1077e061616a893c825b000402884c9098e0ed416082c705aa0fc423183bf1279024609f800500e21324096807d05f200940c281d300020b845628317012223d20c2c4c900fa0be4012818503a707dc0ed41858992000403e82f905160b840288ac503a615242bb8511012a07a4031412d8002019c0c281e3062e1d44096805f03eb01ec0fb809e83c706140fa813f000a01c402880950a2215dc2a4851d03c622944778269058723b41aa887901560d3c06a80ef11e109a6452829103a7000402884c9098e0ed416082d503a5078e0c2800504d2078a152c05111b60d5443b80ab069e035407788de850b0efc46f426980f600040afc1f702bd078e0fa8071027e014404a85110aee152447788d104d223b41aa81e284d3014454e4185800a019c12e84c9091e120c26388f5127201ec0c288e504d21d4417383550482)) (q (ReplayFast.packedGroup 6 0x221c49c805502fe02ac118875b0eb211340d581ac8053123c2418241000e00a4469823110f9002e034804300162412034c387012608c44704029848e13242e785d10ea61d64173800308620ba405588e502fe01a406c851f0ada13b429d800f039a00a403f81dd01122152068c231110a2234001817c812b00044108819074620da040c06714be00340038001104623a4468887900aa02ac11880d90a3e15b429981bf00c723040bd81a480c3132426388f301a2011626a876a803f122c24188ed081a02041218756801b239c0338a5f028e007c473806714be01141aa82bf028e016c00384c9001a242c458810f120a0184218809f02821b640958848801b0d5415f8a5f151203ec00688dd116e018c02a8447001603e409280950282028c428400d848e0d5402d84c9062610c42f087a10bca0e1c006809f1176161c28780950146050442940fb848e0d5415f805b099222f401c85db013e0504358812b10a9007e0ba80fb00b6123c241823901c2007c105809e808b120c245840d028e057448588d51212241402283f90862058a0aec4830916103402d824702ba2374491893907f20b2c2ef816d841a027a0aec2470906122c206815d06a207140b684310f5624bc46d83f311c505b6241848b081a2394498893d12860b4c1fb879082bb091c263815d08621ecc26a81a882bb120c245840d126225041c381c502b9059618c87b082c7058c3d5415d8992091c005879f11ca0fdc4a14147800213242458483104220a44168837048e10c43d08a3906aa10340be882a8283081c5554007800e07b40f588d4800f001c474412d870e240208cc81308b5043611e8ad48007043444640018002000c44b4001800229ea086c43110f1020647a83f911a1001e0f888d0800b050c0a3888b024e228a001c003000e02940404003800a000c00380a100ce13240868849120a29a408c411191aa2414264848b0906103448483f90ff5043626480010006001412385db0bb2027c103820b0e02094c3be40058002000c00380a100ce02940c080050222017445281f9021a23ca088c00701420684052818100ce044400080030992123c24184c7025a078c02f81f509aa184404f820b04720472096c4c90916120c26382bf07f2103430482f70ffd0476133826480c7132427740098992131c4028801089a1ff2003c00300021324263800900ba07e40038857120a027c308844f0c19001e00481f90002001c09f846314fa2b240794007801207e4452805d0006000426484c7000e29f413f8281050608bc11a8857120a0474031809f00ee183421885b1116e04ac428411d800222b443c80eb0156027c284807702562112003c007001207e4452805d000601c4000805110ae074404a85110aee14740968141023a0432096c90500c605b404f411d89920592086c4c9098e23d447484d50c22027a005c4c9098e091c26a87a2800f00240fc80710002131c15f800704ba0a04117823500ce241400580ab11ae24040f481ef09d5002e00380090002131c0fc8281046a2294001807100a221e403181ef110e025408e828b0a1d001e00481f9114a000c038800100a213242638067048a025428785110b0e15dc2a88549030a05dc0058007076a057408682ed05220474096417780e2014400488a503f2019c122809500ba000c00084c902ca05da0c2c8e9120a018c08e890a82ef000c26484c703a6097a0b6c061121505060fc88a500ba000c00084c9008605040b2c2470bb6027a0a0c0510585010e264892b11e625045238247073e24d2005c5110aee152428785870aa2149400488a5000601c40008051000e0574160810d0016010a003c00300e225044798007126a047614882f0823305dc485410d8a2215dc2a488a504d223ba079c13f0282243a004c00903f600042b98003099203cc0318067013e2374482807b0c1a10c446840f38012000c033890503f600042b984c901e623ec52388fd013e01ec546860c81e700240fd80010ae6000c264848b09060afc0488905081a0fe4305809e810329f445740098012000c00084c900ce2414022890900be291c4858061013e07dc0bb88e880c3132403d85350c19011648288d50992122c24184c7057e0fe420686090c161fec3cf87ff013e11140fb87fd11d208240e587228013000c00084c9091e120c263813f008a02041da8067076e03cc0048a4706aa0d3c12081e504ce018455f82310ed6113c3b4406180c2132426382ef127a28c428d872f117a161423240098992131c00083b500061d445158a31077e245c004892705b21b3a079c4c9098e00041da800302160afc18b875100c628ac1df81f702322b6c3c540818992019c2238941062e0c4c39281e2808b04fc03880510102019c0ff80950a2215dc2a4851d021a0a141528081027e01c402880010006019c0ff80950a2215dc2a4851d021a0a1428685850a5213dc26484c7076a0edc030848f090601a451883bf008a0d5412088750e5a099c0b64045916a249c079816b080204ac4648045109d043626484c700020ed402882ef077e0614086408f8426075a040c0030002132426380670102238447284d50f46183c308809f048e2aba040c13f00e2014403381ff012a144c2b685590006132426382e3057e291c040808f048e1e840b287a2811f017c00081f5027e) (ReplayFast.packedGroup 6 0xcc41c783a9011d0506057814900c104fe1e184d0827b0ff41ff849682730ca4038413384322912096c4af07560252045c1590115049e23b84d0819f07ec0ad809e8163032c06780b1148904460888504824b048c191400d801a048e23a84d0823b047427b403f807e28b2090c3e5057503fe05581350a0a141c3ed80ff01a605a4117828304f1047e27d8050823b2a1c032411b8fb6014a08cc27904f6081408ac4af0756025a006c323001a0c8206ac237091208fa053c35906b5001e09b800680cb04dc053405180a20192043c06f010d015e02b82c680a7014c06a40d380a6034a089c07505d502160378084801f15dc00741118aee1462087c58504d504362b18554821715d42a741058a82157207fc56d0a5903ee2c380fa801f13a400740fb89ce003a07cc4c70cfd032602480c8811b01dc04640f589360fa2079c49f045501f603e82f481c301740da40d980f6076a06bc07b03a9034603d81d8819b131c2704097898e137a04ac4c709c5024e24e834a812313241c5408f89920e22045c05b01c1022603b808a8107126c1f3408189360fba03fc49b07d501e624d83ec80e312741a4406d893a0d32034c49f0451019e24f822c80c71264261406180f20482002c2e1000901560008832808b00044174043800220b2020c001105500ee00088228073000440b4035800220d2014c43b09a100560a5805b01ea29ba006c30d078900261da833107190016001848f09060014093810c800b000c0fd84c7000a09ec264848b090600340048803004a08540e2845f1002101401a890480130034091800303f6131c0028008801b225c001800503f6131c012827b0992122c241800d000607ec26380098502056c0964005800607ec2478483098e08f40ab827f000a083c1004005804a000c0fd84c70906123c11e815704fe122c00a8005024600a41aa8091081a241410a84c9098e00240b284c702261b940b786e28053048c0fd84c702ae09fc0fd84c90916120c2638215037e071401c8405120a00a41c380099006002401ac44b0ff500a647088f310a6233449f81eb03be0fd429740158906123c11e8aab0006055c54040058006120c247823d02ae15cc53e81fb091600141aa8091081a241452f843111a222b442288ed02560fe42db809e800b00140338a5e800b000c01281fb098e120c247823d02ae09fc264848b000a003610a81c5007210144828009088a0052002c38700ce0012003c0a901ca034a001c001000606ec4134005801a23ca001c00515a223dc00280790992000c0fb8adc80070014093848f090609040038067037e07fc01d80e311fa049c014810b0246000c0a1803511a6035c28f856d0a662994031403b945a01e426487d48073131c08c40358462234a014c05300aa21da003c10b0246049c03c80010992131c410882d103a206402a81f100ea04e41188067106e0c4c218882315a6078408f81f703b6077440f88150042028c01a800714b20b940aa876b09aa20ca002c005037600960008826803f0104516401588861ffa006c4311281002e12686a8800b0004241848d000a025c04e813300162264450881b112601d402a81f100ce297c45381e1023e075c0ed8313112220f40ee8015006a003400380a309fe223c1cd814b01fd003617d82110641002e47b88fd00ce07fc0068005013a025c247848b090601fc120800b029e007c0f0811f03b6009401c8071000213244108819106e207440f881500aa08c418980350256028c3518ab105ca1a7a00fc0050016053c247848300fe0904033800d0132133423f848b091a00a400f803b038a06fc0368405145e28cc1138023069e0d240668104803f123c2418241003e091c02184310e260a243c1404391ca22f442a888d046204ac34c401f91a2211443c88ad046204ac12186988017123c241807f0482019c00682bf000a027404b848b0016076c012801f007307142028a2e803f000426484c71042206441b8a39106608c4022400b8072091c005801e807323d446888790462018200fc4c90eb21d4c2188038801b23dc24180050122122c206809d012e123c263800d11ba24e455b8069012224e455b84830916103426484c702b224d426a811b0ffe044c370400d800a02440ff8483091610343a88aa300e204cc04e8097091e01fc1208081029e023c00f81c903c2047c0eb81db03ba05e4021808911b621dc45581a1117e0a44055812b006a028c007800d01050226118888510ea20ec1fc80a3034d010e00080890086236c41083f3038a238a021c08900860714497408989920222021c0011056205440e83f902561a8200fc48309161034014801f038a010c46d88d111c6091c21881bc811f120c245840d0002132441b88e5111a24c40e2823112860fdc044c7570ece044c3504081907201fe2418005091e052c0ac8239051204b408e40698482221c11887570eda1dc41238261088a23bc3b0808f0edd010e11880d1048e21e200fc01f048e0cda014c0011046091c04a4005800a01ec0af400d851e1412003ca3b010d00162458483000e001452f813f027a03cc48588d511d2241443f835508621034484811107f204543d54005805222640a18005001a21ca014c13f027a03cc43f800d86aa0242003ca89001a019c52f808111ee123c2418241000e131c123802911ba)))) (q (q (q (ReplayFast.packedGroup 6 0x44601782ff022104e621583228223042c18f83990271042e00482830c3200bc02f8059003a0044085860305760dac088802b947e2564133802a82230a0c191861900be10ac51182a508361852085c009005e0a0c30c831f060a0c8c088805f093a0d141568613084203bc0918a2281df00241418619005e0ddc2cc80c50b6609642e440ab8af6154c19f402f80b2017c0178949137602ac1df89b905b226c402c805f1292016c4c983bf137203bc1e0810313420074008820107520adc165830913320d2c4bb40ab801200bc055840f00b2017c4a482830c320c8c18f842b0852184c30a810b06c60b641b589b10c060c140b2410b8506186425284bb0b02042c16f829d0542180c090c399065201b2055c05900be25244dd89bd05ba26e41df82830c3200e6191841b08420742017c05900720cec16882d705aa050401789c3136e27141df8336805f0a1419d82d105aa017402d804f003a00441008359138226a44cb89b506fe0f1c0e78121134a09f417e89a7014a10042c78147137e00bc0bd84f905960a444ce80ab01f50d6610083a900b2016c00e8011077e0f044d989951346040c15b80eb06120b2c4bc899b069704ac2c8433b80b2251a0e8c61504ca184a004c059076e00244a383b70012017c02c895905060d2c0e842ff86860cea0e8c2830012017402c895103a20c8c4b0822905fe258a0e8c05900120c8c4ae805d12a20a0c00e8011059e0fdc4ab83450576099431081d10c0909a62d184bf14a61304250859f081e1084134435187a203d21a7c491090a0d721a6c0190022032a17fc3f908520bfa1a5c37106ca0dcc30385a3018a173412c85b8869310a419142bd89660af219dc49d02220a3a152c05f14420c8c13c84b305490cde18f828b04d50bfe17f862082270a44187809907e209e41da83850226015a18cc40b090a101a189c39902c90bfe52584c082830074008849d09360aec43440fd85fe048a004c11100be00244d6886306460c7c16882d7135626bc071c30502450026071800901fa0b8a004c11100be002447f8a0905a20c7c145826b13fd002602f8111050602641b882d506ca0b64505860713fa0c7c17e8305058e050400442f785ee0b7416a8a0c85ef282416b8a1485c70a0c02f8383068a049614282ee81c70a0c02d812501c60dcc13382d105c60e0c1a282f5939a03ac4f042e393a203ac4f241258506017c02d8059024a041c2d1837114120b5c191847914290496088828300be0b8c1c1849d068a0d0c09282ef85de0bc616d82d114190bbe4fe82d714050b8e1bd82e30055048600e801102410b8e19182d705a2017402c801d00220bbc15d82650856071c4f7819308e6085450b83f905c50bbe1918479140500ae088805f00b6273c4f1831f014a0bbc4ee80ab00ca290c27e8051005600c44c3830913f90bbe165831f0646017c47c8393024d02f609880bc85db0bb44ed812f13050bb6098812912fd0bae21582b885d30e4c1654265884a12cc13242e78946135a162c01d002210dc21a82b884f312b413c4113858a044a171c5f504a61712165c0990032295a163c4af0579044604c8059098e13241da8054817b021408880bc83e707cc2388962858710d404142b580b6016415a42c189560af215fc05f00b225cc1fc8968854b026402f805b054a0ed215ec05f00b60ca41ae42a586620d72076c2a500b601644ae80ed12950ad614b82b5128e016c02c80e581ca252a15ac05b052e0a9602c894e852f0a5c07580f113210a5e4cf80e713910a3e268828b864610dc18f428588f20c8a141c4ab044d09f607380eb1349018e255806284f3017c02e8453081509ae18284d084d309942cd426780be016c02c89cf12b203ac4f14227844e018a132c05f00ba08ce1e88408844f10b419141f78756045409684c706f208040fb8227002a08cc194849d06ae01c451983fd092d098618d82b8812f114c256809684bf129425d4247865212dc24b42458542090e1e683dc847f12c4137809483030a840c04237896e0d5a11ac21d018203ca118c443079e10ca117ca0512c60b44507422d841e0822115c07700f610f40ce81e6841308242de825b0b5503e625680f8845311bc19141a186fa0682104c24d0411089e19483ab095e0d6a086c10d0671083621a84d08413093c2d44201872a0de40b241ff879a0f7a0fdc49301e507e60c881e683ef0eac1e441f5849217da0f7c0db065209f40384187830e062424b41ed87f2015a0f4c0c300cd07960a9806083c7108420e87f083bf105c20d84130fd9076e26d857883b310741f081d7944e12f20eac05b00be0d7a0e9c3d7096a125a0e8c3b90abe15842a9857d067e0cec167847b0975073e1bc82b6839b07ec14041c98d96135a0dec6af04aa1dea0dac3cb07bd06b6062806883570e5426841a9872a01c20d3c331012102be0578060834b111426c4017856a005c15e41a1895613120c2c3910656024a0c0c5530ace0f7423e833882fb126c268417981b605de25b836082eb12dc11d416f832e019a0b4c49101ea020c0268297056d0596194809282c712dc06d823a82bf127c268415d87aa009a014c49b005105661ea83d3004d0556195808e82a3115c04f414f840a11720a5c14f013d05260fe847308b902d60a880b500c102de05b80608287050c11880d2828f) (ReplayFast.packedGroup 6 0x274c00383c701520c7c17d82fd0612284c4c58291010e01540ee80d713f500a6014800701de01640128075078e0c7c0718322800f13dc54384f9000200b400c82d50172017402d8059009e04042c7806513ca27444f68073000e04dc0548a11061e0a4402b80fa80cb016400080b900b6040407784f90a06006401682d502f6022418f859905f60c24046806507360a0c5258268811b272401b897a81130164012813e80cb000427b8a87015201944f3814500a5019600080a90239015e0d1810e805313dc543801905a20b54000805b13fe27340548285078e01944f0401980be015c014808900320bbc042c3c70509006604480570002016c02f89cf01ce00a4016809900320f1c18f82fb0612261c050805109f2140c042812f00c22772044c05700be00a417b807580820a12039c01d00220bf45158185056d01061e081d48053017c4f18029026e016c02f813b13ae04d44e38057000203c402c80b900820efc03981030b21010602d805f110603c4052802d00b2010418f832305f601d44ec82db13aa014418484f912fa140c01b407585d2048a014c057000203c4052802d0132017c00c8075063e0a2c19182fb0112023405e802907320e4c1828a5705da16bc07582db054216d40768505006e10ac4c740ed81e20294016811e81d7026c04c805f00b626344ea89df006e02a407f850514321f6c0a140bd80be016c24d80ef1106245442680a9026202f415085b4811b0c8c145831f00be0c241858029122a0b6c23c892c81130c8c18f805700be0164020800100ba2364044898506120c2c4f8812305b627ca044c05b00be01744e580a9063e0bec01680370a0a1f6c032407580ae000407880a5005a01d408f852a80eb0edc02b800101e202940b5807380be000402b80730262261a039c12900be01640208099003200440448397061201cc52b808d122a01d2046c01101120c0c1cb805f00b2010416c808d090224941df808e811b0044044839700e901ce02f80590082227403a405780be01644ac4037826200da02ac07302fe03ea01bc0a3010900c600e8011072a03b2015c083092201b2004c1210705000600483230002015402f805912b211e40854009801200040158059078e253a004c031076e000402a802b0012017c02c813b004a20944ac8957062a042c14683c3007200dc03a8944806f142c02c804f003201bc0518037022e07cc0f8832112aa0bec042812b03ca253201cc05900be256418a809b0a9a041402b83a507e20fe4269803912c501d6268830d011a0c8201cc46f08c100c6000805d00b22542000c05f00ba03ac4f580eb000200ac02f8031024a0f0c47c84d08063044c01880eb00aa00ac004809b00be016c027801b05de273c23a8039027205141908a0704ce278c21f80750622029406b89f903d6298a09cc3c70515044e02f805513fa03ae02a802b00b60b44089812501d62732092c05500be0492089c2d705a2002402a802b00be044c1778285062a0dfc0a28363076e0df41bc85a30b2e13042bd8553067a0c9c192805307420414291411380b62732075c0eb02230f1c4f0405581de01540bd8059004a134202ac02b003a00441a08305056d00be16a82cd12ad00ae004839b03a900a602f805900821342004c02f001200a402a802b05a20b540898111000207244ff411382720ef450f411181de246a015c02900be2824004802f0052015401583c100be016c02c82d905ee27f4083834d02260c6c1568110839313440bdc307058a0c820a0c4b703dd02ae18384d08057000402f8a2112520b6416e8a1d144a02ac0154139803a00441a380ed872e0ada02ac02f001200a402a805f00ba016c02c83c112b225444ae810701da0b4c1d581a10b4a168c251857f06d615e42cb86cb057a135c1fc859e82270c84008801d05d50236008808d08721342088c2bd058210ba077c01d0022127424d82ba80ab017c02c896f12d60b344b38055015700740088305068e0ada02ac05900be25ac4b782cd12ce0b4c4ba8055106200ae09184d1060e0c82014c00900b200a41df895e805300240158028807311d4180832080570b4402f83bf141500a600483bf07860de45008001003a004415d8029056d002601780090506186401580ab06c600e430a841b094a12ec2bd855302220b44171836306f603ba088c009007218541418619083601644b0800900721854015805d00b225441fc822912c503be19f8602807302ac0178009069203bc14180388217258416789568073186402c803912c103be02f801d00220d2417783450646099415d40ab8056002405580ef05ae0b54088805d021627d416382290c3627dc226861681df02ac00482830c32016408982bd0c2a106c0778970822702ac015800900ba016420780ef12a6042c088c2bd0c29042e141861907f60fe425d82c70af2072430d40ab80560024141861900ba0164301836b0156254c0858965059e0a844b8861302220c8a085c00905061864301836b00b202ac4b7802b003a004415d82b705f6017402c895306460bf44b6810b022308a421282bf0c29042e02e805912a625c408983f70c2902ae00482830c32180c1b5802b05a20b5c30180ab098100ae00482830c3200bc02f805902160444301836b005625a450d82db0542288c09c861280570a0c02f80590055)) (q (ReplayFast.packedGroup 6 0x75621e807700f607520fac07700f6082421e81d480c7018c30f85ff083e188c0d281f50bd1044621d81108547122452242a1884204720bec43d02f90a6e1518242834b084c104415182a204520aec15d03490a662218466852f1924127863085230e641568070814b0294013428f895e0ecc04a428d896e036c1ae428b873a0b9a142c1e3052a000a08ec10b06d60472141c201072a0de4025807084ff10ec040427d843e0252102c20508bd06ae24e81aa824f049c190427384961c22048c3d1012109c606d810684d70314033426984ca05140c24063881e018a133c1d7004e02fc034426587ae0b242044263892a12241ad425f88760c72028c44b00a1014e0cb813280a31044029856700a102a6054843280330e4400c41878482097404c40d9830e0362092c4c70249023621f808c80df094403741e5871e079203ec31b00f9091e2208466848b012c15b422f870200ba114c6a304aa1d8a110c21f019a0254144814b83fa052a10fc27304e2027a02ac39500a9027604e845e841b065c0ed41f781ba29041ae40a5828a029209bc435056204da0f9c3d30556020a0f8c08101ea0f4c15b41ef8926121411d41ed82b609fa069c0d301b107ae199829a828312dc0a041e58752069a072c297129e03944a341838e96106c3a340d1830603420eec1dd0f1a0dac3ce41dd86ce07720f1c2f90005077e14981d683bb0dc43c440a5896e02920edc0f5092629120ecc71906ce1c5a0ebc21b043a009a0a2c21f0442009a097c12f0cae0dd43f0412f86de0d9c32c40078946001a095c12f025605143fc40d581b603520bcc179070505de06f8176829b053413f41d58326079a0e9c2570e8507460e8836b06de18ea0e8c71706ee18f20e7c4b30809022e1ae808b06ad068e0d1874c8393105440841bd894e04320dac1891489068e20f8744833f12cc24b801187ae004204cc4a3013106260c68195004d061625b8a5482ff0ccc0e9417b88421eea067c0cf012d05ae25d8a2703fd05762b281fe823f095c395410f821e047c39c410f84a2043a0a2c3730fc5050e0cb807e82830ccc24b40d7888a035a09fc3d100fd03ee21a80fa82770a7c0064139888a119a09bc42b0332020209ac2a900f104be097812a82630d9c1b5836f0cb104be1b4836d0fd1005600a8a348257199c32e83650cc504a62118740824b126c1064123896a06cc1e884270809048625184a70ee5044e08986ee823f095c387411d944e12ea08dc3d5031e03d208bc43507a21094041410d83ae090a082c2a1048a04342b440ff81fe040e1288259020903fe07f81028227096c34a4111810203d4158815c821f094c376410b88420912082c2570cf1040e33982530d1903fe12a825b0dd503f6210873881f70f4421280f481ef1a3c12a873a81e30a6403e40ef898e12bc24b40ed89661032075c41d08421d0a074c41d08421b52032c06504a2092c3bb40e7800217ba071c333004d02ee05d84f281af12a413184d881a706240c180f4817b105c12f40b987a2109c20140a98ad60142052c335092d028e19a80dd02ed028612c869a81370eec52484c08133076c25f4091884e03d2046c2b1033e01e2044c2a103b101b6039806c810f093c34640858e7e0954349407580ea096412886c280eb1a4412a873c80e7094412c824b0d5101b6036806f84aa0924345406d8d1a093c39940658e72092439a405d86f6050202dc49d048d015e20981e280ab12bc0fb4053882206d2028c57108d1013e25780cc802702b4009802305760c4c15c40418762069a01cc24b0492190201bc1bd0492093c36140339426285c21889fa806318bc316836b0c6d00be1ca8092805b107c20c8423101100a625b835504790096208841f083a1fca00ec7ef03be1faa00dc03d015a03dc065401986560242008c3d9004d003e1cc806c801b0c9419c400789ea135a000c00100b2001c006800f01ce03a44ae400f801a006402d805912960b544e8400d800202e400382b500b2009400c805b001e252c43d82d1001a2732007c001000e039c0078059000202e400382b500320214085400f80b2001c00080e7004a02e415a8825001b04e41e3826b063d001e02c805b000e252c02e895100320044017810b12ae2574146800d0a461534007894f026e006c1db83bf0072257a00dc05900320a14085400f803201644ab828d005e2574085805d12a2017c1e38229045e0c5c0f6400d80b2001c00c8011005e257400d83c7063e006402c8011000e042c017895d00360f1c1918825004a00344a280fd001d0036185800c80370164003800100b6252c054894f026e014a007c01900b2001c4ad830f05f600040088957051a00bc4ae810b00b6252c02e8951009e003c042894e802301640038825004a0044182801b051d003e019806f015204dc01b80a30a0a14043ed800f021e068c069401b80220bec0008059000e0094412801b128a00cc02d894b015200744a78137006e046c282401d878e0102008c00101720074008831f04020ada00dc17b06120c7c01884d0800f006402f82d7000e0284052801b05de0bdc4c589e906120f1c18f401b800e0294050801905a20b5423c83210646006c184811113fd006e4c083c71311001e000802d00a2006416b8001005a026c02f805d00b6013c00d84f90a0600a417782f713de) (ReplayFast.packedGroup 6 0x36c21a849b00c6103c035809505860ac408d8a33000102561e981a280d7001c0228215097210d4031840f00d60aa415881450236061401381af02c60cd451981ed02f101ae06d84b7008a001c21a84b900c6103c041849109260f4c0c2823b035e290407b8178809b1f6420d87c0808b12e4003831f022e03ec0268063055a0aa40a2806b070604ac022804d07a2126c031818f0149011601f804480fb12c413b809480ef092c3c8406184aa18ca014c24f0d8d00661268780800f001c00c825104921cdc0d282530e05006600c878104961cfc0d282d4800f001c210841300ee006610a80ea8017002c12a825b049e1bea009c0c705ad00260608010800f03ac10a80eb0012001c07e824905b500260d9840f043203e4229809700520c62003c0eb00d6103c0d98265000e0d8c12880d506ea0dbc0bd806104f209840b3400781d6018c06780eb00d6103c0d98265096a094416c84a301aa002400382950632052c03e8147035202ec09e8060800f094400480eb00d6035416c8a4d0af21b2c251840f0366099425a806308821364003825d0736078c00c81a90176018424e832904f20de40b38145033e004c1ad40618f6e10843e2401980fa051a004c2d901d601ac20784b5036612e40bd8061052a0c640a580df07060d4c120825d01320e740d4801902aa054c07882fd015e002206fc4b5036603ac2078061052a0c640a5810081ab194c210864c80c305ec075806b149a15e436584b90882001c145839b0352037c1c180d500c1037e198845500c6037c04f413d86f204f20a5c39b06aa061a09ec1b3081e04060e7849100c6037c0b64061865212742648019027a028c0bb806081ab123c24e8391029501ae0d984b500c6103c06d818504d2035410a829500d6114c22a81c7029a012408040fd81fa1cfa16dc73508421cda07cc1b3096a086407c417b82f61f3a16cc7c108421f4a07cc239047a055c3ee40f782b6027a075c4b9003a12dc07c84210972018c20781b304ca0b4407b824b01d50b5e0608026810b094404242d385a61e0216ac24d0e2103e607c86dd08461b42169c24b0e7d03e607c824f0f4d0b4610c8a5105a202b411e42d1831204ca167c2cf0eb9074e0e9871c859f095434e42cd853a0b2e1bc8166802b0e54194820106f20052163c445058d0b163a082570e35084e10982c4812b0ebc04a42c5859a1bf200fc01f038d03de162879680b301640e34001800203da110c0010441029600080a482db00040b641fb800207ea016c001005902ce00080b280230004008419f8002067a134c00104d105d6000817482b300040ac41518002054210fc001043d099e000826683af00040eb4145800205120c4c001031104460008110813f000404f40278002009a13ec001095a09f2109c24d04250aee16581df83be0aea166c2570e690b2e107807a819b000406642c58f1e10743ca407b858a01ea163c4f108d10b16124824f0d7d01ee03d8776845f1e54126871c83b7076c12682490e1d076e37e82530eed06d600081b481cf067421e81da8003000407385ad041e08ba160c17305110afe21d82bd872e057a117c25b0b7d00be0798495005d039e0738001049217520d6c37b035903a612780e8835b03140d6849501260e6411782150639077e12681de85771aac12d86fc856f1c0c12d86b4805710ec156839900550a3e13b828e856b092c3d64141849e17b207bc4b706ba0d3c2468495014b050405240b781ee094405b42af86d60d9c38c423f849e096c37f40e381c61aec1268684819b08fc13780cc852b12242498404819f10a40674291875a037a0d4c7b908421f220d1ca41069d059e19481a881d703ac0d1416182ce058435940ef8fa209243d340b784b21b02020c33107620104257809501de054c05b42838f02095435a40e981d21b7207cc41d08461e3c12786d0819f033c07c41d589660752102c4dd04090996259826482ab0e440aa427986520a0a067c279019d04be062812e83cb06bc0d9845c82770dac09d4015802a06a2038c39900e1029e1958379075207940a38295016a029a00ac0150791084e12586ec81170d74056808a841b10d407a41df849e19ea0a5c46d09a10336144814b0199002e0058679049219da005c2530015038e12d824f0e15017e02f81de816702cc07141c9835e09b406a402d82b2067403c401d803a00b40e484210836201a0e4c02d101a0f6c01681c883f7075c07941f983f601fa007c2af001d07d6099804914a107561eb82c9080506960c881328337086456c813282cb0ecc0bb413186520a42097c37b02c901e621e80788123066c06380f280af10f40c98090804b07f42398216803b007402b80250fed016602c809e825704ac097813106ee0dc432f4175828a05d206fc0df096e0d6a01cc0390c8e094431f407b84aa092435540778f7a09243c8406380c601ec21a840f041a01ec03b821101fd01de0d2807a80c707540318077084208b42f841d583aa092412985bc83ab084403d407780ee172c0ea82510be5075603b85cb00f6084c12b85c280ef177403d8077049a170a03dc07b03f207540fa85c683f30754031842303f209342eb41f980c6108c2e0407b80f6018c21084230c3901ee03185fd083a17e203bc07700f610e40fc42a580ee01ec0fc41f5849a179a031c1f500c5))) (q (q (ReplayFast.packedGroup 6 0x31424f8001148a019c24784930436004c164808b06860d1402f81eb00ba0b8403b804102be0c041014077879a02a4127825b0de601dc38640a98152111435e824d0d0d031e0a085ba80ff12cc04582c900fd0316062825b049a1ada062c707049e1a02059c20f00ab0154059800b032209ac01b836b057502ce00580550002015c0c8826b013200dc01480a58576047423d81048147028c1b7836b0c99028e32783770f6d015602a800a80bf109c09f4055814a01540d2800100f6017c05180af1452026e2c0809b0422112204dc4f108d5017e052837704aa09240b0809b0d65015602a803700be0dbc052c0a504aa0924314405f806e015c0148001098202cc2bd4055834a064402b84b304020ca402a8235018e0de4045827b02ce0b2415c8285087e0a9402f40bb8c56096c31c40b58d36096c37a40b383020aea057c74f049e1a6a052c62b049e191a051c6c5049e1dfa04bc0970ef2093c360409981321e0c12786c88133095412486b6812f095412486ac812b12cc249809503ad00460fa81b3096a0b44008809585921032047c1330316086425a81b30472128c12e800106c6020c04783770b4205742ce4083826606340fa8a510166020a047c5fb02ba17e2041c1f5043212d40d9823905a200441648237040a03b201dc13301a206cc25a87f50c021c7c3cc82d10102072c13281c30075020610c84b5036608f424f80dd02fe0622003c37f045a011c1608021039a0b24003405f893e017c0cf407f845a017c0da400f8436004c00781d680fb0dc41bb829680ef129c25d82c70b0100860eb8020801312b42638063093e29140348497032a0022031c495065e0cb40da405d856e09342c1402980520a0a02dc05b0d720934341405b849e096c3844029849200a2010c267004206d2027c4af044101360628200808f06540f4402b82e60422013c12d029e0452012c76104aa1a8200cc331034e023c05a80f106bd001e0ad815706bd000625c840f00020064013801d01ce00040138007004a105c11740258e36093401240078002009c25c801d0032103c07380270002108c20d872b049a001a013c019004e103c0cb820d0926296a00cc001008e006403f82590055011e0008423083600643a4824b000d00661088019042500ae36984170da9009600384170f210066000841b015e044a000c2bb0032015c00c8001009e018c03b816f14b6007e155821b0025006600c8423084200ac00c8421004900561d680148033084402382150031000600f805703be0004026842300b60924129870880b71c5412687848003007c026805b000201740cb8a45043a103c09f83d100c6291403382a30096032c02f82c10806082c102827d013a0a0202ec05b009a007c0cb840f04be0d4202dc213009f013421180a2809b007c02b801f008f03ec0cb8045808a0934127824b0ce5011602286e904b219da022c25b04ae1a2a015c20f01dd007e15d801f0846009c07487a6804f084401340258576108c0124027804e0aec00cc421149e0aec21082530031009e15d842308420854012c727049a1e9a00fc4210575001e3d6841b0f2900060418001000e007c029807e8003001c00084b100c6048c02b80cd0049007e00084c7000e018c02e80470652009c15982ab028a016c0ac8045068205f40008047009a103c0038027098e018c15982ab028a016c1f1805d0056007c040404d808e0ca400380270566018c00084c70556051402d815900ba01141a08124808f01740008047025a045403e827508ba018c0a84047804e001c02e82230106025402381930131011e25c8383000e103c026809703e2011c02740978176001a027c007081e02640f3820701a5007e137804f03ca007a026c2a9009a0cd40224095804e001c02e8001098e126c0318095032606640c783e3014a12540a2829302ca025c040409581b6020c013800700ba088c0008063012a0ac4154817504de01ca04ac0070002103c04a80bb887a026204ac0db0962131c24d80f503e205a40f7804704de09d406c81e7042d013621d804c810702540004027800212c40318027019a001c21e805d0103088c057841b021d009e003840f0102020c24983d300c6009c00084b101ba08ec137819302050256031828f02d90176003800100c612c402b80cd0205000602e8001000e014c04a807f8176105c0944077832e01fa02ec05d0846105c0008007012a01da02ec05d08360004125879480bb000406482b480570dec02e802b099e07ca064c001012a001a05dc74908361d0a057c25704961c12051c0a30de2096c34b40a384ae09ca04cc099082e108c16240998132106c0e94099823e1d2204bc0630392027a04ac12303fa117a013c199031e009a03fc063081e01fc0fc83d307aa004a035c32906f20a42000c211000e10d4000831b00d6085407f406b881e046c0318219032e28dc07a80f307a6004c122400180020c7a022c4b703ed00ae1948a41051900060158045000e10d4031840f023604dc00080dd004e056415482c2800304dc20784350236126c0318095000228cc161404d80c6103c04082a9022100ae03580450972001c21a8063081e0d8c1c181f3055a00ac25b827f0106290402480c907aa056400980dd01460e6c10a823b04ba02640268251030501ae003806b06f604c2035c007008a) (ReplayFast.packedGroup 5 0x67411580f303f6124c046401180260004001800d801a00a425382a100f5003601b8399025d000e00f80730e6500060058013002a000c0068211094e000425e857b04920dfc00c85790d961604278856b04aa004401680250dad00b606b86b8804b1b9c36d82e500ae08c43704011804a1ae2006c4a7000212f42bd8013002a003402680370ace012c014400d894e000c00084bd0af600540068567008d003603a80b7094e12f42bd856705360212001c003002600541bf84a70002084400c803700f6025c1b584bb06d60a7c000857b0b02154c2788011004a04e400687cc804b091c08a4019871e0ea400c40118f8e1efc3e1813b0f95000e00a82cb053a004c0268001037a0b4c21e82ab014e0bcc0d580110232000a00fc24b010d005600582110639004e009804f0caa095431a40138026005432282550c4d00560128377059e004e00f8013002a004c05d801f802600941bb81da8027009425c804f0026007c12a8030803f00940518013807200941b1803b005a0674115802f0026007c522402d8076013c2538001005a12f42bd856705960a741218060805b00ec02784a7000200b201dc04f004a00ec12a863106e218b2027c02506ee01ea01cc039004a0ddc032404785960a741218084805b00b4329403b8ca20dc4326402d859a0432012c0470452011c01d8047042200b402a8001004a1d843b280bd0b0213c414c403b807602d2012c4c10b0213c412a802505321a92016c047005a0284398404b82160aea023c00b094e000404d84ba808309541248698807709541298674805b094412a8688802b09541298624802708d4004807909260242007c495001d00460358014801308ac01640078012001c10c81b30309001e02a8009035a08b4008804f0166001c0ee824d03b20abc1b887208023002402a8215008e08b401082c9096606b400080b3018a0044052805d084e08cc05c81b10442117a004c055042a004c10c84b500aa06cc11e8a51015a08e4137805300120d8c059805b0106023c01d83770b4d004e00480b30026074412d824d0d560dac357401380120d8c02a801300fa0aea009c22d00c6080413c8167018201fa004c0b30012004c02e8011018a00040524013884e0f440cb814302de012c0584011847e1abc126867c801302cc0628055000212cc00482190366014c0998a51047201740c5826f02d6128c0638219096606cc11c826d01820204168801105922b1a004c0b3018a0154000822d042a016c009818b032e065402e81ff02d6159c25184a70ae2119c22080410012075c04a81b903a90106353824f0eb5004e0598055042a016c11683290966)) (q (ReplayFast.packedGroup 4 0x291400a81a1042a1324523848b0906131c10581c108be00d4201801c8007000c25b8007050e066a003c003002a127c003800906fe09c2004c4b7043204cc00481b70479001e1ca82cb0156007a001c215002606441048003002a001c1bf802a800f0054034820b002608740c48021050e06840cb81c1036e099400e81e10402062c19082bd013e0c04013814902ae0394019800e8007004c1048015032e00340018017060e0af2001c209004a0a1c105801500060dfc5528106800700541048013004a0a1c00680490196008c11280090382082c0cb81b7031606840f082bb06420af4180809f043e027400180071481000e18c801d00320044001402584160054010c28902e2027a009c20f002a082c00982bf0641004e00a81a1000e004a006c49f06f2003400fc395024d001602181b70009006622c8032800f001c0714015842a0c8a009c42f002500460088960802729140e3821b01c1004617882f4800719b4001866a801f19bc336865b0cc219a40908088801b0e64031807101260a9c060800f036900265228069009228f2001c66900a219c2000c001008202ba000c09900160004009800d0012000a006c00100260034001c06f0016004c0008003002200261158015018602fc00482a9004100560ce843f01e600542498134802b) (ReplayFast.packedGroup 2 0xc10780010089000e0368001800212ac0d082268003000400180068003000c00281a50001001e0038249049e1b32003c6bb04aa1e1a002c00b000700540018005035a0dfc0df81bb038a082c0338a45003608b413183ad00b1001601f8a2d007a019a001c003091e29140cb8003091e29140028003091e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18222 : (runProg 6 (evenMask 217) (s18222,get4 s18222 0) p18222).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h64 h78 h84 h88 h92 h93 h100 h103 h104 h107 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u88 (R u71 Z370 71) 88) 104)
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s18222 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5832 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1169 71),(R (R Z7745 u28 28) u92 92),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2658,(R Z4512 u100 100)⟩,⟨⟨Z267,Z6204,Z267,Z267⟩,(R Z1605 u93 93),(R u121 Z2952 121),(R (R Z4933 u78 78) u117 117)⟩,⟨⟨(R Z593 u92 92),(R (R Z6560 u28 28) u92 92),(R Z593 u92 92),(R Z593 u92 92)⟩,(R u104 Z1953 104),Z3372,(R Z5227 u93 93)⟩,⟨⟨(R u65 Z840 65),(R (R Z6936 u28 28) u92 92),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2281,Z3862,(R Z5515 u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5980,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1277 121),Z7827,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2680,Z4702⟩,⟨⟨(R u7 Z335 7),Z6272,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1726,Z3018,(R Z4961 u78 78)⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z6628,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),Z3428,Z5270⟩,⟨⟨Z917,Z7075,Z917,Z917⟩,(R Z2423 u43 43),(R Z4036 u117 117),(R (R Z5562 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6048,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1393,Z2825,Z4786⟩,⟨⟨Z476,Z6356,Z476,Z476⟩,(R Z1787 u43 43),(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z4980 u78 78)⟩,⟨⟨(R u7 Z720 7),Z6708,(R u7 Z720 7),(R u7 Z720 7)⟩,Z2173,Z3613,(R Z5358 u100 100)⟩,⟨⟨(R u88 (R u84 Z1009 84) 88),Z7167,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,(R u104 Z2489 104),(R Z4208 u100 100),(R Z5597 u100 100)⟩⟩,⟨⟨⟨Z141,Z6124,Z141,Z141⟩,Z1557,(R Z2876 u103 103),(R Z4864 u117 117)⟩,⟨⟨Z540,Z6440,Z540,Z540⟩,Z1871,(R Z3259 u128 128),(R Z5050 u78 78)⟩,⟨⟨Z770,(R (R Z6846 u28 28) u92 92),Z770,Z770⟩,(R u107 Z2241 107),Z3760,Z5438⟩,⟨⟨(R u88 Z1103 88),(R (R Z7445 u28 28) u92 92),(R u88 Z1103 88),(R u88 Z1103 88)⟩,(R (R Z2586 u54 54) u58 58),(R (R Z4405 u93 93) u117 117),(R Z5665 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5855,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 Z1212 88),(R (R Z7750 u28 28) u92 92),(R u88 Z1212 88),(R u88 Z1212 88)⟩,Z2663,Z4630⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z6220,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R u121 Z2957 121),(R Z4937 u78 78)⟩,⟨⟨(R Z598 u92 92),Z6576,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u104 Z1963 104),Z3378,(R Z5232 u93 93)⟩,⟨⟨(R u65 Z856 65),(R (R Z6997 u28 28) u92 92),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2342,Z3875,(R (R Z5522 u93 93) u100 100)⟩⟩,⟨⟨⟨Z35,Z5996,Z35,Z35⟩,(R (R Z1337 u92 92) u94 94),(R u84 Z2699 84),(R (R Z4737 u78 78) u93 93)⟩,⟨⟨(R u1 Z389 1),Z6296,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1744,(R u57 Z3031 57),(R (R Z4966 u78 78) u93 93)⟩,⟨⟨Z653,Z6642,Z653,Z653⟩,(R u121 (R u107 Z2112 107) 121),Z3469,(R Z5303 u117 117)⟩,⟨⟨(R Z941 u20 20),Z7104,(R Z941 u20 20),(R Z941 u20 20)⟩,(R u107 Z2428 107),(R Z4056 u78 78),(R Z5576 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6068,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u62 (R u30 Z1504 30) 62),Z2829,(R Z4819 u93 93)⟩,⟨⟨(R Z487 u78 78),Z6376,(R Z487 u78 78),(R Z487 u78 78)⟩,(R u107 Z1805 107),(R u126 (R u121 Z3156 121) 126),(R (R Z4987 u78 78) u117 117)⟩,⟨⟨(R u71 Z733 71),Z6741,(R u71 Z733 71),(R u71 Z733 71)⟩,Z2183,Z3645,Z5409⟩,⟨⟨Z1023,(R (R Z7192 u28 28) u92 92),Z1023,Z1023⟩,(R Z2503 u128 128),Z4286,Z5626⟩⟩,⟨⟨⟨(R Z164 u20 20),Z6138,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1577,(R (R (R Z2900 u24 24) u54 54) u64 64),(R Z4890 u117 117)⟩,⟨⟨Z550,Z6460,Z550,Z550⟩,Z1888,Z3321,(R Z5194 u93 93)⟩,⟨⟨Z779,Z6865,Z779,Z779⟩,Z2255,Z3782,(R Z5484 u117 117)⟩,⟨⟨Z1129,(R (R Z7451 u28 28) u92 92),Z1129,Z1129⟩,Z2608,(R Z4416 u93 93),(R Z5691 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1221 84) 88),(R (R Z7755 u28 28) u92 92),(R u88 (R u84 Z1221 84) 88),(R u88 (R u84 Z1221 84) 88)⟩,Z2667,Z4648⟩,⟨⟨(R u7 Z306 7),Z6240,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u1 Z1672 1),(R u121 Z2961 121),(R Z4942 u78 78)⟩,⟨⟨Z606,Z6596,Z606,Z606⟩,(R u7 Z1992 7),Z3385,Z5241⟩,⟨⟨(R u84 Z901 84),(R (R Z7043 u28 28) u92 92),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u126 Z2380 126),(R Z3974 u78 78),(R (R Z5527 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6018,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1358,Z2735,(R Z4744 u78 78)⟩,⟨⟨(R u65 Z421 65),Z6316,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1757,(R u121 Z3057 121),(R (R Z4971 u78 78) u93 93)⟩,⟨⟨Z663,Z6652,Z663,Z663⟩,(R u121 (R u107 Z2121 107) 121),Z3501,Z5314⟩,⟨⟨(R u84 Z950 84),Z7145,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u107 Z2439 107),(R Z4092 u78 78),(R (R Z5581 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6080,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u62 (R u30 Z1513 30) 62),Z2850,Z4831⟩,⟨⟨Z493,Z6404,Z493,Z493⟩,Z1822,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z4996 u78 78) u100 100)⟩,⟨⟨(R u71 Z742 71),(R (R Z6808 u28 28) u92 92),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u107 Z2222 107),Z3663,(R (R Z5419 u93 93) u100 100)⟩,⟨⟨Z1047,(R (R Z7253 u28 28) u92 92),Z1047,Z1047⟩,(R u121 Z2535 121),(R Z4316 u93 93),Z5640⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6168,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1588,(R u88 Z2911 88),(R Z4900 u117 117)⟩,⟨⟨Z557,Z6480,Z557,Z557⟩,Z1897,Z3335,Z5205⟩,⟨⟨Z794,Z6879,Z794,Z794⟩,Z2259,Z3827,Z5502⟩,⟨⟨(R u7 Z1146 7),Z7605,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2613,(R Z4424 u100 100),(R Z5699 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5964,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 Z1265 121),Z7769,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2672,Z4666⟩,⟨⟨(R u71 Z327 71),Z6260,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u65 Z1698 65),(R u126 (R u121 Z2992 121) 126),(R (R Z4952 u78 78) u93 93)⟩,⟨⟨Z620,Z6608,Z620,Z620⟩,(R u7 Z1997 7),Z3415,(R Z5251 u100 100)⟩,⟨⟨(R u84 Z906 84),Z7061,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u126 Z2391 126),Z4022,(R (R Z5531 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6032,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1389 u92 92),(R u126 Z2813 126),Z4771⟩,⟨⟨Z440,Z6336,Z440,Z440⟩,(R Z1761 u100 100),Z3071,(R (R Z4976 u78 78) u93 93)⟩,⟨⟨(R u7 Z713 7),Z6672,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z2157 u46 46) u58 58),Z3521,(R Z5340 u100 100)⟩,⟨⟨(R u84 Z1000 84),Z7154,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z4114 u78 78),(R Z5590 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6108,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u62 (R u30 Z1519 30) 62),(R (R Z2872 u103 103) u117 117),(R Z4842 u100 100)⟩,⟨⟨(R Z519 u43 43),Z6422,(R Z519 u43 43),(R Z519 u43 43)⟩,Z1833,(R (R Z3233 u61 61) u64 64),(R (R Z5032 u78 78) u117 117)⟩,⟨⟨(R u71 Z749 71),(R (R Z6841 u28 28) u92 92),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u107 Z2237 107),Z3754,(R (R Z5427 u93 93) u117 117)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z7276,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R u121 Z2548 121),(R Z4390 u93 93),Z5646⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6188,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R Z1600 u93 93),(R u104 (R u88 Z2923 88) 104),(R Z4924 u78 78)⟩,⟨⟨Z576,(R (R Z6542 u28 28) u92 92),Z576,Z576⟩,(R (R Z1923 u103 103) u117 117),Z3352,Z5221⟩,⟨⟨Z811,Z6897,Z811,Z811⟩,(R u107 Z2269 107),Z3858,(R Z5510 u93 93)⟩,⟨⟨(R u88 (R u71 Z1161 71) 88),(R (R Z7645 u28 28) u92 92),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,Z2632,(R Z4492 u100 100),Z5772⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5834 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1174 71),(R (R Z7746 u28 28) u92 92),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2660,Z4562⟩,⟨⟨Z268,Z6206,Z268,Z268⟩,Z1606,(R u121 Z2954 121),(R Z4934 u78 78)⟩,⟨⟨Z594,(R (R Z6564 u28 28) u92 92),Z594,Z594⟩,(R u104 Z1954 104),Z3373,(R Z5229 u93 93)⟩,⟨⟨(R u65 Z843 65),Z6939,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z2294 u100 100),Z3863,(R (R Z5517 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5984,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1288,Z7828,Z1288,Z1288⟩,Z2683,Z4724⟩,⟨⟨(R u7 Z336 7),Z6284,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1729,(R u57 Z3019 57),(R (R Z4962 u78 78) u117 117)⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z6632,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),Z3430,Z5287⟩,⟨⟨Z928,Z7078,Z928,Z928⟩,Z2425,Z4042,(R Z5565 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6052,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u30 Z1450 30),Z2826,(R Z4799 u93 93)⟩,⟨⟨Z480,(R (R Z6364 u28 28) u92 92),Z480,Z480⟩,Z1788,(R (R Z3119 u92 92) u128 128),(R Z4981 u78 78)⟩,⟨⟨(R u7 Z722 7),Z6712,(R u7 Z722 7),(R u7 Z722 7)⟩,Z2175,Z3632,(R Z5360 u100 100)⟩,⟨⟨(R u84 Z1012 84),Z7168,(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u104 Z2491 104),Z4232,Z5605⟩⟩,⟨⟨⟨Z159,(R (R Z6130 u28 28) u92 92),Z159,Z159⟩,Z1560,(R (R Z2877 u103 103) u117 117),Z4866⟩,⟨⟨Z546,Z6444,Z546,Z546⟩,Z1873,(R Z3260 u128 128),(R (R Z5051 u78 78) u117 117)⟩,⟨⟨Z771,(R (R Z6847 u28 28) u92 92),Z771,Z771⟩,Z2242,Z3763,(R Z5439 u117 117)⟩,⟨⟨(R u88 Z1105 88),(R (R Z7446 u28 28) u92 92),(R u88 Z1105 88),(R u88 Z1105 88)⟩,Z2596,(R (R Z4406 u93 93) u117 117),(R Z5670 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5859 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z7751 u28 28) u92 92),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,Z2664,Z4632⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z6224,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,Z1659,(R u121 Z2958 121),(R (R Z4938 u78 78) u93 93)⟩,⟨⟨Z599,Z6580,Z599,Z599⟩,(R u104 Z1965 104),Z3380,(R Z5233 u93 93)⟩,⟨⟨Z864,(R (R Z6999 u28 28) u92 92),Z864,Z864⟩,Z2344,Z3880,(R (R Z5524 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6004,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1339 u94 94),(R u84 Z2705 84),(R Z4738 u78 78)⟩,⟨⟨(R u1 Z398 1),Z6300,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1746,(R u121 (R u107 Z3047 107) 121),(R (R (R Z4967 u78 78) u93 93) u100 100)⟩,⟨⟨Z654,Z6644,Z654,Z654⟩,(R u121 Z2115 121),Z3471,Z5304⟩,⟨⟨(R Z942 u20 20),(R (R Z7129 u28 28) u92 92),(R Z942 u20 20),(R Z942 u20 20)⟩,(R u107 Z2433 107),(R (R Z4068 u78 78) u93 93),(R (R Z5577 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6072,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u62 (R u30 Z1507 30) 62),Z2830,(R Z4825 u93 93)⟩,⟨⟨(R Z488 u78 78),Z6380,(R Z488 u78 78),(R Z488 u78 78)⟩,(R (R Z1814 u100 100) u103 103),(R u126 Z3197 126),(R Z4988 u78 78)⟩,⟨⟨(R u71 Z736 71),(R (R Z6754 u28 28) u92 92),(R u71 Z736 71),(R u71 Z736 71)⟩,Z2185,Z3647,Z5411⟩,⟨⟨Z1032,Z7220,Z1032,Z1032⟩,(R u57 Z2509 57),Z4292,Z5629⟩⟩,⟨⟨⟨(R u84 Z181 84),Z6144,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1578,(R (R (R (R Z2904 u24 24) u40 40) u54 54) u64 64),(R Z4894 u117 117)⟩,⟨⟨Z551,Z6464,Z551,Z551⟩,Z1893,Z3322,Z5195⟩,⟨⟨Z780,Z6866,Z780,Z780⟩,Z2256,Z3803,Z5487⟩,⟨⟨(R u7 Z1141 7),(R (R Z7590 u28 28) u92 92),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2610,(R Z4418 u93 93),(R Z5693 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5870 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1223 88),(R (R Z7757 u28 28) u92 92),(R u88 Z1223 88),(R u88 Z1223 88)⟩,Z2668,Z4650⟩,⟨⟨(R u7 Z316 7),Z6244,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u65 Z1689 65),(R u121 Z2962 121),(R Z4946 u78 78)⟩,⟨⟨Z609,Z6600,Z609,Z609⟩,(R u7 Z1993 7),Z3386,(R Z5243 u117 117)⟩,⟨⟨(R u84 Z903 84),Z7046,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u126 Z2382 126),(R Z3976 u78 78),(R (R (R Z5528 u93 93) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6020,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1379,(R (R Z2740 u54 54) u61 61),(R Z4745 u78 78)⟩,⟨⟨(R u65 Z422 65),Z6320,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1758,(R u121 (R u107 Z3058 107) 121),(R (R Z4972 u78 78) u93 93)⟩,⟨⟨Z705,Z6660,Z705,Z705⟩,(R u121 (R u107 Z2123 107) 121),Z3503,(R Z5327 u93 93)⟩,⟨⟨(R u84 Z952 84),Z7148,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u107 Z2446 107),(R Z4094 u78 78),(R (R Z5583 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6092,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u62 (R u30 Z1515 30) 62),Z2856,Z4832⟩,⟨⟨Z514,(R (R Z6412 u28 28) u92 92),Z514,Z514⟩,Z1826,Z3211,(R (R Z4997 u78 78) u100 100)⟩,⟨⟨(R u71 Z745 71),Z6814,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u107 Z2224 107),Z3708,(R Z5423 u93 93)⟩,⟨⟨Z1049,(R (R Z7255 u28 28) u92 92),Z1049,Z1049⟩,(R u121 Z2541 121),Z4367,Z5642⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6172,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1589,(R u104 (R u88 Z2914 88) 104),(R Z4921 u78 78)⟩,⟨⟨Z564,Z6484,Z564,Z564⟩,(R Z1919 u103 103),Z3337,(R Z5208 u93 93)⟩,⟨⟨Z803,Z6880,Z803,Z803⟩,Z2260,Z3829,(R Z5505 u117 117)⟩,⟨⟨(R u7 Z1148 7),Z7616,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2619,Z4448,(R Z5700 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5968,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 Z1270 121),Z7799,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2674,Z4670⟩,⟨⟨(R u71 Z328 71),Z6264,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1706,(R u126 (R u121 Z2996 121) 126),(R Z4953 u78 78)⟩,⟨⟨Z621,Z6614,Z621,Z621⟩,(R u104 Z2070 104),Z3422,(R Z5253 u100 100)⟩,⟨⟨Z907,Z7064,Z907,Z907⟩,Z2401,Z4026,(R (R Z5538 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6036,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1390 u92 92),(R u126 Z2815 126),(R Z4772 u100 100)⟩,⟨⟨Z456,Z6340,Z456,Z456⟩,(R Z1762 u100 100),(R (R Z3092 u58 58) u64 64),(R (R Z4977 u78 78) u93 93)⟩,⟨⟨(R u7 Z714 7),Z6692,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z2159 u46 46) u58 58),Z3522,Z5341⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),Z7155,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z4120 u78 78),(R Z5591 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6112,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u62 (R u30 Z1520 30) 62),(R Z2873 u117 117),(R (R Z4845 u100 100) u117 117)⟩,⟨⟨(R u107 Z529 107),Z6424,(R u107 Z529 107),(R u107 Z529 107)⟩,Z1834,(R (R Z3234 u61 61) u64 64),(R Z5035 u78 78)⟩,⟨⟨(R u71 Z751 71),(R (R Z6842 u28 28) u92 92),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u107 Z2238 107),Z3756,(R Z5430 u93 93)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z7300,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,Z2560,(R Z4392 u93 93),(R Z5647 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z6194 u28 28) u92 92),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R Z1601 u93 93),(R u57 Z2940 57),(R (R Z4925 u78 78) u100 100)⟩,⟨⟨Z577,(R (R Z6544 u28 28) u92 92),Z577,Z577⟩,Z1924,Z3353,(R Z5222 u93 93)⟩,⟨⟨(R u1 Z814 1),(R (R Z6907 u28 28) u92 92),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u107 Z2272 107),Z3859,(R Z5511 u93 93)⟩,⟨⟨(R u88 (R u71 Z1163 71) 88),(R (R Z7650 u28 28) u92 92),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,Z2633,(R (R Z4500 u100 100) u117 117),(R Z5828 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5836,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1175 71),(R (R Z7747 u28 28) u92 92),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2661,Z4570⟩,⟨⟨Z269,Z6208,Z269,Z269⟩,(R u30 Z1609 30),(R u121 Z2955 121),(R Z4935 u78 78)⟩,⟨⟨(R Z595 u92 92),(R (R Z6568 u28 28) u92 92),(R Z595 u92 92),(R Z595 u92 92)⟩,(R u104 Z1961 104),Z3375,(R Z5230 u93 93)⟩,⟨⟨(R u65 Z849 65),Z6964,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2295,Z3866,(R Z5518 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5990 u28 28) u92 92),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1322,Z7830,Z1322,Z1322⟩,Z2693,(R Z4734 u78 78)⟩,⟨⟨(R u7 Z339 7),Z6288,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1734,(R u57 Z3020 57),(R Z4963 u78 78)⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z6638,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,(R u57 Z2089 57),Z3443,(R Z5299 u117 117)⟩,⟨⟨(R Z938 u20 20),Z7079,(R Z938 u20 20),(R Z938 u20 20)⟩,(R Z2426 u43 43),Z4046,(R Z5571 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6056,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u30 Z1455 30),Z2827,Z4800⟩,⟨⟨Z482,Z6368,Z482,Z482⟩,(R Z1790 u43 43),(R (R Z3120 u92 92) u128 128),(R Z4984 u78 78)⟩,⟨⟨(R u7 Z723 7),(R (R Z6721 u28 28) u92 92),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2177,Z3642,(R Z5361 u100 100)⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),Z7170,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,(R u104 Z2495 104),Z4234,Z5611⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z6132 u28 28) u92 92),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1566,Z2878,Z4882⟩,⟨⟨Z547,Z6448,Z547,Z547⟩,Z1879,Z3318,(R (R Z5053 u78 78) u117 117)⟩,⟨⟨Z774,Z6859,Z774,Z774⟩,Z2253,Z3775,Z5440⟩,⟨⟨(R u88 Z1114 88),(R (R Z7449 u28 28) u92 92),(R u88 Z1114 88),(R u88 Z1114 88)⟩,Z2602,(R (R Z4408 u93 93) u117 117),(R (R Z5683 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5860,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z7752 u28 28) u92 92),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,Z2665,(R Z4636 u117 117)⟩,⟨⟨(R Z296 u72 72),Z6232,(R Z296 u72 72),(R Z296 u72 72)⟩,(R u1 Z1663 1),(R u121 Z2959 121),(R Z4939 u78 78)⟩,⟨⟨Z603,Z6588,Z603,Z603⟩,(R u104 Z1966 104),Z3382,(R Z5234 u93 93)⟩,⟨⟨(R u84 Z892 84),Z7009,(R u84 Z892 84),(R u84 Z892 84)⟩,Z2346,Z3881,(R (R Z5525 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6008,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1340 u92 92) u94 94),(R u84 Z2710 84),(R (R Z4739 u78 78) u100 100)⟩,⟨⟨(R u65 Z415 65),Z6304,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1755,(R u121 Z3055 121),(R (R Z4968 u78 78) u93 93)⟩,⟨⟨(R u30 Z655 30),Z6646,(R u30 Z655 30),(R u30 Z655 30)⟩,(R u121 Z2117 121),Z3472,(R Z5307 u117 117)⟩,⟨⟨Z943,(R (R Z7130 u28 28) u92 92),Z943,Z943⟩,(R u107 Z2434 107),(R (R Z4074 u78 78) u100 100),(R Z5578 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6074,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u62 (R u30 Z1509 30) 62),Z2836,(R Z4826 u100 100)⟩,⟨⟨(R Z491 u78 78),Z6392,(R Z491 u78 78),(R Z491 u78 78)⟩,Z1820,(R u126 Z3198 126),(R Z4989 u78 78)⟩,⟨⟨(R u71 Z739 71),(R (R Z6769 u28 28) u92 92),(R u71 Z739 71),(R u71 Z739 71)⟩,Z2187,Z3651,Z5415⟩,⟨⟨Z1044,(R (R Z7249 u28 28) u92 92),Z1044,Z1044⟩,(R u57 Z2512 57),Z4306,Z5631⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z6148,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,Z1584,(R u88 Z2908 88),(R Z4898 u117 117)⟩,⟨⟨Z553,Z6468,Z553,Z553⟩,Z1894,Z3323,(R Z5196 u100 100)⟩,⟨⟨Z783,Z6870,Z783,Z783⟩,Z2257,Z3823,(R Z5499 u117 117)⟩,⟨⟨(R u7 Z1143 7),(R (R Z7593 u28 28) u92 92),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2611,(R Z4420 u93 93),(R Z5695 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5956,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z7764 u28 28) u92 92),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,Z2669,Z4654⟩,⟨⟨(R u7 Z317 7),Z6248,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u65 Z1692 65),(R u121 Z2963 121),(R Z4947 u78 78)⟩,⟨⟨Z615,Z6602,Z615,Z615⟩,(R u7 Z1995 7),Z3388,Z5244⟩,⟨⟨(R u84 Z904 84),Z7049,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u126 Z2386 126),(R Z3996 u93 93),(R (R Z5529 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6024,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1384,(R u126 Z2809 126),(R (R Z4747 u78 78) u117 117)⟩,⟨⟨(R u65 Z424 65),Z6324,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1759 u100 100),(R u121 Z3059 121),(R (R Z4973 u78 78) u93 93)⟩,⟨⟨(R u7 Z707 7),Z6664,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u121 (R u107 Z2125 107) 121),Z3505,(R (R Z5328 u93 93) u100 100)⟩,⟨⟨Z969,Z7149,Z969,Z969⟩,(R Z2451 u103 103),(R Z4098 u78 78),(R Z5585 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6100,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u62 (R u30 Z1516 30) 62),Z2858,(R Z4834 u117 117)⟩,⟨⟨(R Z515 u43 43),Z6416,(R Z515 u43 43),(R Z515 u43 43)⟩,Z1827,Z3231,(R (R Z4999 u78 78) u100 100)⟩,⟨⟨(R u71 Z746 71),(R (R Z6839 u28 28) u92 92),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u107 Z2233 107),Z3713,(R Z5424 u93 93)⟩,⟨⟨(R Z1072 u117 117),Z7265,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u121 Z2542 121),(R (R Z4374 u93 93) u100 100),(R Z5643 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6176,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1597,(R u104 Z2916 104),(R Z4922 u78 78)⟩,⟨⟨Z573,Z6492,Z573,Z573⟩,(R (R Z1920 u103 103) u117 117),Z3341,Z5209⟩,⟨⟨(R (R Z805 u72 72) u78 78),Z6881,(R (R Z805 u72 72) u78 78),(R (R Z805 u72 72) u78 78)⟩,Z2261,Z3830,Z5507⟩,⟨⟨(R u7 Z1149 7),Z7628,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2620,Z4450,(R (R Z5704 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5972,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 Z1271 121),Z7800,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2677,Z4684⟩,⟨⟨(R u71 Z330 71),Z6266,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1712,(R u126 (R u121 Z2997 121) 126),(R (R Z4954 u78 78) u100 100)⟩,⟨⟨Z623,Z6616,Z623,Z623⟩,(R u104 (R (R Z2077 u100 100) u103 103) 104),Z3425,(R Z5255 u100 100)⟩,⟨⟨Z908,Z7065,Z908,Z908⟩,Z2404,Z4028,(R Z5544 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6040,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1391 u92 92),(R u126 Z2816 126),Z4774⟩,⟨⟨Z462,Z6348,Z462,Z462⟩,(R Z1764 u100 100),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z4978 u78 78) u93 93)⟩,⟨⟨(R u7 Z716 7),Z6700,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z2160 u58 58),Z3609,Z5342⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),Z7156,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,(R u104 Z2482 104),(R Z4200 u93 93),(R Z5593 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6116,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1553,(R (R Z2874 u103 103) u117 117),(R Z4847 u100 100)⟩,⟨⟨(R u107 Z535 107),Z6428,(R u107 Z535 107),(R u107 Z535 107)⟩,Z1838,Z3257,(R Z5044 u78 78)⟩,⟨⟨Z754,(R (R Z6844 u28 28) u92 92),Z754,Z754⟩,(R u107 Z2239 107),Z3757,(R Z5431 u100 100)⟩,⟨⟨Z1076,(R (R Z7355 u28 28) u92 92),Z1076,Z1076⟩,(R (R Z2581 u54 54) u58 58),(R Z4400 u93 93),(R Z5649 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z6196 u28 28) u92 92),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R Z1602 u93 93),(R u57 Z2945 57),(R Z4927 u78 78)⟩,⟨⟨Z585,(R (R Z6548 u28 28) u92 92),Z585,Z585⟩,(R u104 Z1951 104),Z3355,(R (R Z5223 u93 93) u100 100)⟩,⟨⟨(R u1 Z817 1),Z6910,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u107 Z2274 107),Z3860,(R Z5513 u93 93)⟩,⟨⟨(R u88 (R u71 Z1165 71) 88),(R (R Z7741 u28 28) u92 92),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,Z2651,(R Z4504 u100 100),Z5829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5854,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u88 (R u84 Z1209 84) 88),(R (R Z7748 u28 28) u92 92),(R u88 (R u84 Z1209 84) 88),(R u88 (R u84 Z1209 84) 88)⟩,Z2662,Z4582⟩,⟨⟨Z270,Z6212,Z270,Z270⟩,(R u88 Z1640 88),(R u121 Z2956 121),(R Z4936 u78 78)⟩,⟨⟨(R Z597 u92 92),Z6572,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u104 Z1962 104),Z3376,(R (R Z5231 u93 93) u117 117)⟩,⟨⟨(R u65 Z854 65),(R (R Z6994 u28 28) u92 92),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2310,Z3868,(R Z5519 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5992 u28 28) u92 92),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R Z1336 u92 92) u94 94),(R u84 Z2696 84),(R Z4736 u78 78)⟩,⟨⟨Z387,Z6292,Z387,Z387⟩,Z1743,(R u57 Z3022 57),(R Z4965 u78 78)⟩,⟨⟨(R Z651 u93 93),Z6640,(R Z651 u93 93),(R Z651 u93 93)⟩,(R u57 Z2093 57),Z3445,Z5300⟩,⟨⟨(R Z940 u20 20),Z7092,(R Z940 u20 20),(R Z940 u20 20)⟩,(R Z2427 u43 43),Z4048,(R Z5574 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6064 u28 28) u92 92),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1461,Z2828,(R Z4813 u93 93)⟩,⟨⟨Z486,Z6372,Z486,Z486⟩,(R Z1791 u43 43),(R u126 (R u121 Z3151 121) 126),(R Z4985 u78 78)⟩,⟨⟨(R u7 Z725 7),(R (R Z6738 u28 28) u92 92),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2180,Z3644,(R Z5362 u100 100)⟩,⟨⟨(R (R u84 Z1020 84) u92 92),Z7181,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,(R u104 Z2498 104),Z4244,Z5614⟩⟩,⟨⟨⟨Z163,Z6136,Z163,Z163⟩,Z1574,(R (R (R Z2899 u40 40) u54 54) u64 64),Z4887⟩,⟨⟨Z548,(R (R Z6456 u28 28) u92 92),Z548,Z548⟩,Z1885,Z3319,(R Z5055 u78 78)⟩,⟨⟨Z777,Z6860,Z777,Z777⟩,Z2254,Z3776,Z5483⟩,⟨⟨(R Z1127 u94 94),(R (R Z7450 u28 28) u92 92),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2607,(R Z4412 u93 93),(R Z5686 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5865 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1219 84) 88),(R (R Z7753 u28 28) u92 92),(R u88 (R u84 Z1219 84) 88),(R u88 (R u84 Z1219 84) 88)⟩,Z2666,Z4646⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z6236,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,(R u1 Z1666 1),(R u121 Z2960 121),(R Z4941 u78 78)⟩,⟨⟨Z605,Z6592,Z605,Z605⟩,(R u7 Z1990 7),Z3384,(R Z5235 u100 100)⟩,⟨⟨(R u84 Z894 84),Z7020,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u126 Z2377 126),Z3895,(R (R Z5526 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6016,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1341,(R Z2713 u100 100),(R Z4741 u78 78)⟩,⟨⟨(R u65 Z418 65),(R (R Z6312 u28 28) u92 92),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1756,(R u121 (R u107 Z3056 107) 121),(R (R Z4969 u78 78) u93 93)⟩,⟨⟨Z657,Z6648,Z657,Z657⟩,(R u121 Z2119 121),Z3500,(R Z5309 u117 117)⟩,⟨⟨(R u84 Z948 84),(R (R Z7135 u28 28) u92 92),(R u84 Z948 84),(R u84 Z948 84)⟩,Z2437,(R Z4082 u78 78),(R Z5580 u93 93)⟩⟩,⟨⟨⟨Z88,Z6076,Z88,Z88⟩,(R u62 (R u30 Z1510 30) 62),Z2839,Z4828⟩,⟨⟨(R Z492 u78 78),Z6400,(R Z492 u78 78),(R Z492 u78 78)⟩,Z1821,(R u126 Z3207 126),(R (R Z4994 u78 78) u100 100)⟩,⟨⟨(R u71 Z740 71),(R (R Z6783 u28 28) u92 92),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u107 Z2220 107),Z3656,(R Z5418 u93 93)⟩,⟨⟨Z1046,(R (R Z7250 u28 28) u92 92),Z1046,Z1046⟩,(R u57 Z2518 57),(R Z4313 u93 93),Z5632⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6160,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1586,(R u104 Z2910 104),(R Z4899 u117 117)⟩,⟨⟨Z555,Z6472,Z555,Z555⟩,Z1895,Z3326,Z5203⟩,⟨⟨Z791,Z6878,Z791,Z791⟩,Z2258,Z3824,Z5500⟩,⟨⟨(R u7 Z1145 7),(R (R Z7595 u28 28) u92 92),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2612,(R Z4422 u100 100),(R Z5696 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5960,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R Z1232 u72 72) 88),(R (R Z7768 u28 28) u92 92),(R u88 (R Z1232 u72 72) 88),(R u88 (R Z1232 u72 72) 88)⟩,Z2671,(R Z4658 u117 117)⟩,⟨⟨(R u71 Z324 71),(R (R Z6256 u28 28) u92 92),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u65 Z1694 65),(R u121 Z2964 121),(R Z4949 u78 78)⟩,⟨⟨Z618,Z6604,Z618,Z618⟩,(R u7 Z1996 7),Z3390,(R Z5248 u100 100)⟩,⟨⟨(R u84 Z905 84),Z7050,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u126 Z2388 126),Z4010,(R (R Z5530 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6028,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1388 u92 92),(R u126 Z2812 126),(R Z4749 u78 78)⟩,⟨⟨(R u65 Z430 65),Z6328,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1760 u100 100),(R u121 (R u107 Z3060 107) 121),(R (R (R Z4975 u78 78) u93 93) u117 117)⟩,⟨⟨(R u7 Z710 7),Z6668,(R u7 Z710 7),(R u7 Z710 7)⟩,Z2136,Z3519,(R Z5334 u93 93)⟩,⟨⟨(R u88 (R u84 Z997 84) 88),Z7150,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,Z2454,(R Z4104 u78 78),(R Z5588 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6104,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u62 (R u30 Z1518 30) 62),Z2860,(R Z4839 u100 100)⟩,⟨⟨(R Z518 u43 43),Z6420,(R Z518 u43 43),(R Z518 u43 43)⟩,Z1828,(R (R Z3232 u61 61) u64 64),(R Z5011 u78 78)⟩,⟨⟨(R u71 Z748 71),(R (R Z6840 u28 28) u92 92),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u107 Z2236 107),Z3753,(R Z5426 u93 93)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z7275,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,(R u121 Z2547 121),(R (R Z4376 u93 93) u100 100),Z5644⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6184,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1598,(R u104 (R u88 Z2920 88) 104),(R (R Z4923 u78 78) u93 93)⟩,⟨⟨Z574,(R (R Z6536 u28 28) u92 92),Z574,Z574⟩,(R (R Z1921 u103 103) u117 117),Z3351,(R Z5218 u117 117)⟩,⟨⟨(R (R Z810 u72 72) u78 78),Z6894,(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,Z2262,Z3854,(R (R Z5509 u93 93) u100 100)⟩,⟨⟨(R u88 (R u71 Z1158 71) 88),Z7629,(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,Z2623,Z4464,(R Z5705 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5976,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1276 121),Z7812,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2678,Z4688⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z6268,(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,Z1723,(R u126 (R u121 Z2998 121) 126),(R Z4958 u78 78)⟩,⟨⟨Z625,Z6620,Z625,Z625⟩,(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),Z3427,(R Z5257 u100 100)⟩,⟨⟨Z909,(R (R Z7072 u28 28) u92 92),Z909,Z909⟩,Z2415,Z4030,(R Z5561 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6044,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1392 u92 92),(R u126 Z2818 126),(R Z4785 u93 93)⟩,⟨⟨Z469,Z6352,Z469,Z469⟩,Z1765,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4979 u78 78) u100 100)⟩,⟨⟨(R u7 Z719 7),Z6704,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z2162 u46 46) u58 58),Z3610,Z5346⟩,⟨⟨(R u88 (R u84 Z1008 84) 88),Z7160,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,(R u104 Z2485 104),(R Z4206 u100 100),(R Z5595 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6120,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1554,(R (R Z2875 u103 103) u117 117),Z4861⟩,⟨⟨(R u107 Z538 107),Z6436,(R u107 Z538 107),(R u107 Z538 107)⟩,(R Z1839 u40 40),(R Z3258 u128 128),(R (R Z5047 u78 78) u117 117)⟩,⟨⟨Z758,(R (R Z6845 u28 28) u92 92),Z758,Z758⟩,(R u107 Z2240 107),Z3759,Z5435⟩,⟨⟨Z1082,Z7370,Z1082,Z1082⟩,(R (R Z2582 u54 54) u58 58),(R Z4404 u93 93),Z5651⟩⟩,⟨⟨⟨Z259,Z6200,Z259,Z259⟩,(R Z1603 u93 93),(R u121 Z2950 121),(R Z4931 u78 78)⟩,⟨⟨Z590,(R (R Z6554 u28 28) u92 92),Z590,Z590⟩,(R u104 Z1952 104),Z3357,(R Z5225 u93 93)⟩,⟨⟨(R u1 Z823 1),Z6925,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u107 Z2275 107),Z3861,(R Z5514 u93 93)⟩,⟨⟨(R u71 Z1167 71),(R (R Z7744 u28 28) u92 92),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2656,(R Z4508 u100 100),Z5831⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18222 ok18222)
