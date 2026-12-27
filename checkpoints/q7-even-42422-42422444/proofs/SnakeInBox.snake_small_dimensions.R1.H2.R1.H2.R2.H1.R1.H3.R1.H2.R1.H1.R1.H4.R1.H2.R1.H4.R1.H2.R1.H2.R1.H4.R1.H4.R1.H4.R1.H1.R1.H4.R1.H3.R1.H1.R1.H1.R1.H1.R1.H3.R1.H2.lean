import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s24236 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15704612970) (lf 155653) (lf 155653)) (node (lf 127555161342088) (lf 15034138710) (lf 127555161342088) (lf 127555161342088)) (node (lf 1728595) (lf 84671790792716) (lf 1728595) (lf 1728595)) (lf 3178773)) (node (node (lf 1400971) (lf 963856087936090140) (lf 1400971) (lf 1400971)) (node (lf 12282388643) (lf 16845537300) (lf 12282388643) (lf 12282388643)) (node (lf 15101305037) (lf 8781532965983954173972) (lf 15101305037) (lf 15101305037)) (lf 3547567)) (node (node (lf 46732801122309) (lf 8412670159695316156468) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953559217) (lf 1130525564072607792) (lf 12953559217) (lf 12953559217)) (node (lf 1071984270166999206) (lf 10335223834) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 112155286503435)) (node (node (lf 6375596055) (lf 125359358771258) (lf 6375596055) (lf 6375596055)) (node (lf 129206375243971) (lf 84671522357256) (lf 129206375243971) (lf 129206375243971)) (node (lf 2007267) (lf 13153894456) (lf 2007267) (lf 2007267)) (lf 15033524282))) (node (node (node (lf 1335435) (lf 918834384642424856) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 15705309290) (lf 24741897609229) (lf 24741897609229)) (node (lf 186922681647172) (lf 936825693676175372) (lf 186922681647172) (lf 186922681647172)) (lf 3440925)) (node (node (lf 7527046286980775231620) (lf 864791195556429868) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 34638441930775) (lf 1130517865746268182) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101321425) (lf 6125057705276382412822) (lf 15101321425) (lf 15101321425)) (lf 3391829)) (node (node (lf 1237015) (lf 1053942375476838454) (lf 1237015) (lf 1237015)) (node (lf 55531042086981) (lf 1130531062570352702) (lf 55531042086981) (lf 55531042086981)) (node (lf 1117020816129425608) (lf 909817289648832548) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 954848892238331932)) (node (node (lf 15235063971) (lf 1053967670016032868) (lf 15235063971) (lf 15235063971)) (node (lf 1495239061920104460) (lf 765686707202113544) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2007221) (lf 1071971067906097208) (lf 2007221) (lf 2007221)) (lf 1026930675532202056))) (node (node (node (lf 9463472261) (lf 1053952271081603096) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488486564) (lf 1130496974085505032) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430134423) (lf 8781325800401094754324) (lf 14430134423) (lf 14430134423)) (lf 3309867)) (node (node (lf 3288473613) (lf 1117010366875484204) (lf 3288473613) (lf 3288473613)) (node (lf 1107989974220062870) (lf 1130496975964553252) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15772475619) (lf 7453277321781414592534) (lf 15772475619) (lf 15772475619)) (lf 3539301)) (node (node (lf 1269787) (lf 112162400469046) (lf 1269787) (lf 1269787)) (node (lf 125908377182341) (lf 1130534363252768862) (lf 125908377182341) (lf 125908377182341)) (node (lf 9224444022773874507946) (lf 1044926379994841126) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 123156845395979)) (node (node (lf 125906229436579) (lf 8634103157169387765832) (lf 125906229436579) (lf 125906229436579)) (node (lf 8707854107422429315212) (lf 7453340364479616499720) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056429) (lf 130857453863016) (lf 2056429) (lf 2056429)) (lf 136353132675083))) (node (node (node (lf 1237127) (lf 15301640216) (lf 1237127) (lf 1237127)) (node (lf 3288702993) (lf 137998104985612) (lf 3288702993) (lf 3288702993)) (node (lf 136354475983048) (lf 7453250299084138692628) (lf 136354475983048) (lf 136354475983048)) (lf 3522869)) (node (node (lf 1812111379) (lf 954862082686664756) (lf 1812111379) (lf 1812111379)) (node (lf 12685058221) (lf 1130534359494672422) (lf 12685058221) (lf 12685058221)) (node (lf 130307766132901) (lf 111060741341206) (lf 130307766132901) (lf 130307766132901)) (lf 3252619)) (node (node (lf 156132597514260) (lf 128655075131446) (lf 156132597514260) (lf 156132597514260)) (node (lf 128106595131529) (lf 81372987424776) (lf 128106595131529) (lf 128106595131529)) (node (lf 1076488969238724782) (lf 107763548586026) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 918834388870463542)) (node (node (lf 15503581351) (lf 126457528238156) (lf 15503581351) (lf 15503581351)) (node (lf 1712209) (lf 6272559594774731063308) (lf 1712209) (lf 1712209)) (lf 3547567) (lf 1835143)))) (node (node (node (node (lf 548883) (lf 1053928081825431576) (lf 548883) (lf 548883)) (node (lf 10994520700901422022666) (lf 126458199326806) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 6107619411) (lf 747674507715854348) (lf 6107619411) (lf 6107619411)) (lf 3162391)) (node (node (lf 80999653353768227677749252) (lf 1117009266290098204) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 31339638464533) (lf 1130525562193559572) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832738461) (lf 7674755343157132083220) (lf 14832738461) (lf 14832738461)) (lf 3457353)) (node (node (lf 117108525670547) (lf 117659824472116) (lf 117108525670547) (lf 117108525670547)) (node (lf 11880144581317376901187) (lf 2007096) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 1908841) (lf 7453340374375221149722) (lf 1908841) (lf 1908841)) (lf 125351036649483)) (node (node (lf 15101075601) (lf 15704342586) (lf 15101075601) (lf 15101075601)) (node (lf 129207314800843) (lf 6493992579054663139336) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023635) (lf 1044942872669356088) (lf 2023635) (lf 2023635)) (lf 16644571275))) (node (node (node (lf 1597603) (lf 119852807700504) (lf 1597603) (lf 1597603)) (node (lf 1351104630041640972) (lf 126459138850916) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 186922681532436) (lf 111060070252556) (lf 186922681532436) (lf 186922681532436)) (lf 3260709)) (node (node (lf 1187979) (lf 981879282807029804) (lf 1187979) (lf 1187979)) (node (lf 93696104730989123407855654) (lf 1130494776270176282) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843421) (lf 7010501420816051503126) (lf 1843421) (lf 1843421)) (lf 3539285)) (node (node (lf 84023517546408279781031942) (lf 918839889314283574) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 125907571876035) (lf 16846143582) (lf 125907571876035) (lf 125907571876035)) (node (lf 1630363545429098538) (lf 107763145932836) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 136349911965724)) (node (node (lf 12013887651) (lf 136355146891370) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082829) (lf 8781415865796572561416) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986667575) (lf 7453367415764194721854) (lf 7986667575) (lf 7986667575)) (lf 136352864723016))) (node (node (node (lf 10000375941) (lf 123158993141784) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488437388) (lf 16845438984) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101255893) (lf 8781343814799604269076) (lf 15101255893) (lf 15101255893)) (lf 3506477)) (node (node (lf 5436219409) (lf 1035951071141085228) (lf 5436219409) (lf 5436219409)) (node (lf 171527639580724) (lf 16845668388) (lf 171527639580724) (lf 171527639580724)) (node (lf 15772442787) (lf 909809593067438102) (lf 15772442787) (lf 15772442787)) (lf 3391851)) (node (node (lf 32437673615379) (lf 116560447045686) (lf 32437673615379) (lf 32437673615379)) (node (lf 8412670170696942895236) (lf 6051162634893771505672) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676941) (lf 111061815083046) (lf 15906676941) (lf 15906676941)) (lf 136350985707564)) (node (node (lf 12148056197) (lf 1117019164847685704) (lf 12148056197) (lf 12148056197)) (node (lf 6376005711) (lf 7674728314962298044424) (lf 6376005711) (lf 6376005711)) (lf 1941725) (lf 136353669611531))) (node (node (node (lf 40133852274697) (lf 2031640) (lf 40133852274697) (lf 40133852274697)) (node (lf 12953460911) (lf 1130514566540247052) (lf 12953460911) (lf 12953460911)) (node (lf 1558295504352788506) (lf 8781442893991406600212) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211577)) (node (node (lf 12013707411) (lf 954868686199095348) (lf 12013707411) (lf 12013707411)) (node (lf 1432179320012849182) (lf 1130511270018580522) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 9003074085041039229092) (lf 7674755344256643710998) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3416479)) (node (node (lf 86322065875085) (lf 123158724673594) (lf 86322065875085) (lf 86322065875085)) (node (lf 1044949476249731208) (lf 8781316786604770230280) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 909361) (lf 882802288551723056) (lf 909361) (lf 909361)) (lf 1026920779927552054)) (node (node (lf 11208532105) (lf 8634040113371674230868) (lf 11208532105) (lf 11208532105)) (node (lf 114912858317001) (lf 5682272791614206427148) (lf 114912858317001) (lf 114912858317001)) (lf 3260681) (lf 136354743804004)))) (node (node (node (node (lf 1138821) (lf 1053936877918584856) (lf 1138821) (lf 1138821)) (node (lf 783720904639398026) (lf 125358956118106) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916739) (lf 7453250294686092181516) (lf 14295916739) (lf 14295916739)) (lf 3293463)) (node (node (lf 112711552868493) (lf 15033663516) (lf 112711552868493) (lf 112711552868493)) (node (lf 1387139475112755220) (lf 1130494776001740822) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 123710025195735) (lf 693636809745448982) (lf 123710025195735) (lf 123710025195735)) (lf 3293515)) (node (node (lf 117110136348821) (lf 125356405981236) (lf 117110136348821) (lf 117110136348821)) (node (lf 15235375299) (lf 138002668585016) (lf 15235375299) (lf 15235375299)) (node (lf 7047258185) (lf 7674755346455666966554) (lf 7047258185) (lf 7047258185)) (lf 1105944)) (node (node (lf 15033958544) (lf 13691781196) (lf 15033958544) (lf 15033958544)) (node (lf 8634058124478226456714) (lf 7674584199774221926408) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2056371) (lf 14898937912) (lf 2056371) (lf 2056371)) (lf 918844284475113544))) (node (node (node (lf 1409359877) (lf 126456722931736) (lf 1409359877) (lf 1409359877)) (node (lf 95119232770189) (lf 16644882534) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832804037) (lf 7674755338759085572108) (lf 14832804037) (lf 14832804037)) (lf 3211559)) (node (node (lf 1433739) (lf 12886310956) (lf 1433739) (lf 1433739)) (node (lf 105015642742935) (lf 1130507970409906202) (lf 105015642742935) (lf 105015642742935)) (node (lf 6913040483) (lf 7453232285785140805654) (lf 6913040483) (lf 6913040483)) (lf 3473755)) (node (node (lf 963870385950048390) (lf 8412616117599299239990) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 117111747322053) (lf 1130517869235929162) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407546245323) (lf 7674755351953225105444) (lf 131407546245323) (lf 131407546245323)) (lf 900814488306286603)) (node (node (lf 55528894341157) (lf 8633995070778330677320) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724033677) (lf 9127264264) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781975) (lf 8191264200311683235902) (lf 16577781975) (lf 16577781975)) (lf 13422911560))) (node (node (node (lf 13221666949) (lf 136353669611544) (lf 13221666949) (lf 13221666949)) (node (lf 16040468655) (lf 1130525561388253192) (lf 16040468655) (lf 16040468655)) (node (lf 16711868617) (lf 7010501419716539875348) (lf 16711868617) (lf 16711868617)) (lf 3244337)) (node (node (lf 1187977) (lf 16644407340) (lf 1187977) (lf 1187977)) (node (lf 32439015923739) (lf 1130496976098770982) (lf 32439015923739) (lf 32439015923739)) (node (lf 1603338648727339076) (lf 104463671476246) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3539307)) (node (node (lf 85232590957989897410068490) (lf 119858981978166) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 57729796874309) (lf 7010393326728413020168) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960551) (lf 792726996664057898) (lf 7449960551) (lf 7449960551)) (lf 954862086377865268)) (node (node (lf 125905692565637) (lf 8634031101774372962380) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449862223) (lf 122054918258696) (lf 7449862223) (lf 7449862223)) (lf 3162371) (lf 1035945571368353878))) (node (node (node (lf 13490004101) (lf 864790094971043868) (lf 13490004101) (lf 13490004101)) (node (lf 1466419) (lf 1130485979774369812) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029609626) (lf 936830091722686484) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3440955)) (node (node (lf 14161207443) (lf 12886376500) (lf 14161207443) (lf 14161207443)) (node (lf 106115691372719) (lf 1130525563669954602) (lf 106115691372719) (lf 106115691372719)) (node (lf 1892455) (lf 7453223280784909303834) (lf 1892455) (lf 1892455)) (lf 94560952975371)) (node (node (lf 12684861581) (lf 136353132675130) (lf 12684861581) (lf 12684861581)) (node (lf 58829979639883) (lf 7231799291609604079624) (lf 58829979639883) (lf 58829979639883)) (node (lf 7047094321) (lf 1071953475719856176) (lf 7047094321) (lf 7047094321)) (lf 136351656796214)) (node (node (lf 15637733513) (lf 15034122324) (lf 15637733513) (lf 15637733513)) (node (lf 114912724066449) (lf 675616913677795340) (lf 114912724066449) (lf 114912724066449)) (lf 3244301) (lf 1053968765970890854)))) (node (node (node (node (lf 1204359) (lf 1053941275965161496) (lf 1204359) (lf 1204359)) (node (lf 1053937981793255562) (lf 1035953273654001764) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14430134419) (lf 7674638245168773726220) (lf 14430134419) (lf 14430134419)) (lf 3244315)) (node (node (lf 6346382602072256233604) (lf 16644276252) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9002857884217955877012) (lf 1130507970141470742) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123160269373654) (lf 7453178242589612261398) (lf 123160269373654) (lf 123160269373654)) (lf 3178833)) (node (node (lf 954862087519248530) (lf 105565330554934) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 46734412128323) (lf 1103492972131467326) (lf 46734412128323) (lf 46734412128323)) (node (lf 15638257865) (lf 7453232293481722200100) (lf 15638257865) (lf 15638257865)) (lf 819740903416971292)) (node (node (lf 2886000675) (lf 14631305306) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 7453232278088559411208) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224480056518695862450) (lf 999910174259494968) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 963880280480464968))) (node (node (node (lf 2483134469) (lf 954873077803057176) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577741) (lf 1130485978969063432) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002017000365523092) (lf 7231799298206673846292) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162411)) (node (node (lf 1695919) (lf 112161729380396) (lf 1695919) (lf 1695919)) (node (lf 855784546461073558) (lf 1130514567479771162) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15504023779) (lf 765694403783507990) (lf 15504023779) (lf 15504023779)) (lf 3391845)) (node (node (lf 31337759301641) (lf 109963377180726) (lf 31337759301641) (lf 31337759301641)) (node (lf 125907571875973) (lf 1130534361910591562) (lf 125907571875973) (lf 125907571875973)) (node (lf 9224444023324234498250) (lf 792724797640802342) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 954857688331354156)) (node (node (lf 11611185315) (lf 116561655005256) (lf 11611185315) (lf 11611185315)) (node (lf 8707854109071898132676) (lf 1044909887320424456) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16712130793) (lf 127556503011396) (lf 16712130793) (lf 16712130793)) (lf 981896878281670732))) (node (node (node (lf 73735) (lf 128657893703704) (lf 73735) (lf 73735)) (node (lf 12819226791) (lf 1130493675819008012) (lf 12819226791) (lf 12819226791)) (node (lf 16711950537) (lf 7453232284685629177876) (lf 16711950537) (lf 16711950537)) (lf 3391797)) (node (node (lf 1712273) (lf 7896026217641687826484) (lf 1712273) (lf 1712273)) (node (lf 1414162721943142426) (lf 16845684774) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 128108474425541) (lf 8781505945485701529622) (lf 128108474425541) (lf 128108474425541)) (lf 3424627)) (node (node (lf 981870491076804746) (lf 8634103147273783115830) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1477237857751474244) (lf 7674476113383164837896) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 131407344877742) (lf 999892582073303082) (lf 131407344877742) (lf 131407344877742)) (lf 12080701492)) (node (node (lf 1324114368157466630) (lf 8634103159368411021388) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 14966972619) (lf 8191264170624869285896) (lf 14966972619) (lf 14966972619)) (lf 3252619) (lf 14630871130))) (node (node (node (lf 352267) (lf 7379517370382741323804) (lf 352267) (lf 352267)) (node (lf 3959840803) (lf 1130496974890811412) (lf 3959840803) (lf 3959840803)) (node (lf 14832853205) (lf 107762072190996) (lf 14832853205) (lf 14832853205)) (lf 3244351)) (node (node (lf 29139004497941) (lf 8412634130898297126964) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819284142) (lf 1130507971886301232) (lf 12819284142) (lf 12819284142)) (node (lf 135805726957799) (lf 7453250302382673575962) (lf 135805726957799) (lf 135805726957799)) (lf 100064886702104)) (node (node (lf 2080595991) (lf 981902372551442490) (lf 2080595991) (lf 2080595991)) (node (lf 113813212455107) (lf 8781325793804024987656) (lf 113813212455107) (lf 113813212455107)) (node (lf 679987) (lf 114361021104176) (lf 679987) (lf 679987)) (lf 112159514787898)) (node (node (lf 15637815433) (lf 128657088397396) (lf 15637815433) (lf 15637815433)) (node (lf 941365585509941392) (lf 6125012663782550487052) (lf 941365585509941392) (lf 941365585509941392)) (lf 3244303) (lf 136355146186763))))) (node (node (node (node (node (lf 286725) (lf 2031751) (lf 286725) (lf 286725)) (node (lf 127555161325704) (lf 8486529212276024311894) (lf 127555161325704) (lf 127555161325704)) (node (lf 5839167571) (lf 7453178237092054122508) (lf 5839167571) (lf 5839167571)) (lf 3195157)) (node (node (lf 1663115) (lf 1053947876390813724) (lf 1663115) (lf 1663115)) (node (lf 12282388627) (lf 1103492969312894996) (lf 12282388627) (lf 12282388627)) (node (lf 15101304989) (lf 111060607123476) (lf 15101304989) (lf 15101304989)) (lf 3457347)) (node (node (lf 83417800140907063963435012) (lf 1117009267900710964) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106115624304816) (lf 1130534360165761072) (lf 106115624304816) (lf 106115624304816)) (node (lf 1108013067185963174) (lf 909811792090693658) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 112159514787864)) (node (node (lf 6375858207) (lf 1835066) (lf 6375858207) (lf 6375858207)) (node (lf 129207314784459) (lf 7453178234893030866952) (lf 129207314784459) (lf 129207314784459)) (node (lf 2007219) (lf 909834881834975288) (lf 2007219) (lf 2007219)) (lf 128652189450298))) (node (node (node (lf 1597579) (lf 981884780365135896) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 2031840) (lf 26941055082509) (lf 26941055082509)) (node (lf 186922681647124) (lf 1044912086343680012) (lf 186922681647124) (lf 186922681647124)) (lf 3490077)) (node (node (lf 139275) (lf 7822239236948668891180) (lf 139275) (lf 139275)) (node (lf 31339772698647) (lf 1130525562327777302) (lf 31339772698647) (lf 31339772698647)) (node (lf 1843423) (lf 6272631657866327261206) (lf 1843423) (lf 1843423)) (lf 3424597)) (node (node (lf 47832447000599) (lf 136351656132662) (lf 47832447000599) (lf 47832447000599)) (node (lf 97926681115943859833552900) (lf 16845930564) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925227) (lf 1044925280483213348) (lf 1925227) (lf 1925227)) (lf 963856091493089308)) (node (node (lf 11476983971) (lf 15302393956) (lf 11476983971) (lf 11476983971)) (node (lf 1495237412451287052) (lf 7231889363602151653384) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023543) (lf 1044957166320730168) (lf 2023543) (lf 2023543)) (lf 1035937874786959432))) (node (node (node (lf 10000343173) (lf 136352864206872) (lf 10000343173) (lf 10000343173)) (node (lf 8707655931444491223180) (lf 1130500272620437512) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14967038103) (lf 6051225691885624573972) (lf 14967038103) (lf 14967038103)) (lf 3375405)) (node (node (lf 5435957261) (lf 117659287601196) (lf 5435957261) (lf 5435957261)) (node (lf 9076653868811560468630) (lf 1130500274499485732) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504007363) (lf 8781442895090918227990) (lf 15504007363) (lf 15504007363)) (lf 3359079)) (node (node (lf 32437673631771) (lf 8412670160794827784246) (lf 32437673631771) (lf 32437673631771)) (node (lf 8412670172896167502018) (lf 1130534363923857512) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906726117) (lf 104464745218086) (lf 15906726117) (lf 15906726117)) (lf 1053936877918584843)) (node (node (lf 12148121765) (lf 1117018065336041544) (lf 12148121765) (lf 12148121765)) (node (lf 8707854109071898083468) (lf 7674701293364533772296) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2056413) (lf 13690830859))) (node (node (node (lf 1368199) (lf 1053968763756265496) (lf 1368199) (lf 1368199)) (node (lf 167129056116752) (lf 1130507969470382092) (lf 167129056116752) (lf 167129056116752)) (node (lf 136354475966664) (lf 792714902036152340) (lf 136354475966664) (lf 136354475966664)) (lf 3424567)) (node (node (lf 1812127763) (lf 981883680853540916) (lf 1812127763) (lf 1812127763)) (node (lf 12685058205) (lf 1130500274902138922) (lf 12685058205) (lf 12685058205)) (node (lf 128108474179749) (lf 114359276273686) (lf 128108474179749) (lf 128108474179749)) (lf 3449251)) (node (node (lf 156132597465100) (lf 16644489270) (lf 156132597465100) (lf 156132597465100)) (node (lf 14027399305) (lf 7453151213295266594824) (lf 14027399305) (lf 14027399305)) (node (lf 909417) (lf 111062083518506) (lf 909417) (lf 909417)) (lf 954863185889493046)) (node (node (lf 15503646887) (lf 128656551526476) (lf 15503646887) (lf 15503646887)) (node (lf 5436465225) (lf 6493920523659648335884) (lf 5436465225) (lf 5436465225)) (lf 3178761) (lf 1835147)))) (node (node (node (node (lf 548899) (lf 136349911056408) (lf 548899) (lf 548899)) (node (lf 10994736873683535806474) (lf 128657222615126) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6107586627) (lf 7453232280287582666764) (lf 6107586627) (lf 6107586627)) (lf 3211543)) (node (node (lf 81000833945388945089052676) (lf 116558702215196) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1387139475112869924) (lf 1130534358286712852) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 8265136760400524181660) (lf 8781587009179482718228) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3490121)) (node (node (lf 117110136283283) (lf 119858847760436) (lf 117110136283283) (lf 117110136283283)) (node (lf 13624713411) (lf 2056248) (lf 13624713411) (lf 13624713411)) (node (lf 7047274597) (lf 8191210137324945391642) (lf 7047274597) (lf 7047274597)) (lf 126453166161944)) (node (node (lf 12886179984) (lf 2031674) (lf 12886179984) (lf 12886179984)) (node (lf 129207314768067) (lf 7231862342004387381256) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023603) (lf 1071964470836232248) (lf 2023603) (lf 2023603)) (lf 1572999))) (node (node (node (lf 7158066364012550996100) (lf 125351036928024) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351106279510409228) (lf 128658162139236) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14295916741) (lf 114358605185036) (lf 14295916741) (lf 14295916741)) (lf 3309861)) (node (node (lf 1187975) (lf 1053936877918699564) (lf 1187975) (lf 1187975)) (node (lf 93696104730989123407855638) (lf 1130496975293464602) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305041) (lf 7453223278585886048278) (lf 15101305041) (lf 15101305041)) (lf 3359063)) (node (node (lf 118209782145171) (lf 1035933479626129462) (lf 118209782145171) (lf 118209782145171)) (node (lf 117111747289283) (lf 16846225512) (lf 117111747289283) (lf 117111747289283)) (node (lf 1630363545428901930) (lf 7674728330355460833316) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 819749699509993516)) (node (node (lf 15235113123) (lf 15705047146) (lf 15235113123) (lf 15235113123)) (node (lf 121509793849541) (lf 96766150443016) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712130791) (lf 111063425695806) (lf 16712130791) (lf 16712130791)) (lf 136352864206859))) (node (node (node (lf 11074117765) (lf 1053954470104891416) (lf 11074117765) (lf 11074117765)) (node (lf 11879702699) (lf 1103492968507588616) (lf 11879702699) (lf 11879702699)) (node (lf 16711868629) (lf 6272631656766815633428) (lf 16711868629) (lf 16711868629)) (lf 3522861)) (node (node (lf 9731940489) (lf 15033794604) (lf 9731940489) (lf 9731940489)) (node (lf 171527639580696) (lf 1130514568150859812) (lf 171527639580696) (lf 171527639580696)) (node (lf 8634112179769926238370) (lf 936831191234314262) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3441003)) (node (node (lf 50031738740763) (lf 8486466144289054965814) (lf 50031738740763) (lf 50031738740763)) (node (lf 8412670172895966150788) (lf 6124949611188743929864) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676909) (lf 114360350015526) (lf 15906676909) (lf 15906676909)) (lf 11543085067)) (node (node (lf 15369412773) (lf 126457259802696) (lf 15369412773) (lf 15369412773)) (node (lf 7449747535) (lf 8781532959386884407304) (lf 7449747535) (lf 7449747535)) (lf 1941693) (lf 136353670062164))) (node (node (node (lf 9739988966106397196292) (lf 7895981168451274506268) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12953460909) (lf 1130517865075179532) (lf 12953460909) (lf 12953460909)) (node (lf 122610245001371) (lf 855765297222058004) (lf 122610245001371) (lf 122610245001371)) (lf 3227961)) (node (node (lf 14161191059) (lf 963875885453852724) (lf 14161191059) (lf 14161191059)) (node (lf 174826577149982) (lf 16845717546) (lf 174826577149982) (lf 174826577149982)) (node (lf 9003056068993060733092) (lf 8560199059796312801302) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3383707)) (node (node (lf 10537312397) (lf 136352864206906) (lf 10537312397) (lf 10537312397)) (node (lf 1663051) (lf 5682272789415183171592) (lf 1663051) (lf 1663051)) (node (lf 7449747505) (lf 11811618864) (lf 7449747505) (lf 7449747505)) (lf 1035927979182309430)) (node (node (lf 15637733541) (lf 117661971955796) (lf 15637733541) (lf 15637733541)) (node (lf 123709085573325) (lf 6051207673089068548108) (lf 123709085573325) (lf 123709085573325)) (lf 3293449) (lf 15301927012)))) (node (node (node (node (lf 1204357) (lf 136350984929304) (lf 1204357) (lf 1204357)) (node (lf 8633859947400709554314) (lf 126458467762266) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916691) (lf 7674611223571009454092) (lf 14295916691) (lf 14295916691)) (lf 3408153)) (node (node (lf 95118293049477) (lf 125354795368476) (lf 95118293049477) (lf 95118293049477)) (node (lf 99517816152213) (lf 1130496975025029142) (lf 99517816152213) (lf 99517816152213)) (node (lf 123710025195727) (lf 7010456384819777716246) (lf 123710025195727) (lf 123710025195727)) (lf 3440973)) (node (node (lf 117110136283269) (lf 126455917625396) (lf 117110136283269) (lf 117110136283269)) (node (lf 1017928978064244931) (lf 138003608223800) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15638257893) (lf 8560199061995336056858) (lf 15638257893) (lf 15638257893)) (lf 1138712)) (node (node (lf 1335331) (lf 1053958873923010644) (lf 1335331) (lf 1335331)) (node (lf 8634058123378647646346) (lf 6272640657369000624136) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1859795) (lf 15570108472) (lf 1859795) (lf 1859795)) (lf 954873081225707592))) (node (node (node (lf 2483101701) (lf 128655746220056) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 16644915306) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832803989) (lf 5682272796012252938260) (lf 14832803989) (lf 14832803989)) (lf 3227943)) (node (node (lf 1695883) (lf 1117002670293975084) (lf 1695883) (lf 1695883)) (node (lf 135802505322663) (lf 1130511268944838682) (lf 135802505322663) (lf 135802505322663)) (node (lf 7181475939) (lf 7674593214670058078230) (lf 7181475939) (lf 7181475939)) (lf 3318163)) (node (node (lf 117659959222406) (lf 8486403093894271664182) (lf 117659959222406) (lf 117659959222406)) (node (lf 125907840344261) (lf 1103509465611436106) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307900334283) (lf 8191264186018032074788) (lf 130307900334283) (lf 130307900334283)) (lf 900814492802809900)) (node (node (lf 10773132750418740527108) (lf 112163608428616) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 121510062301325) (lf 909801896486043656) (lf 121510062301325) (lf 121510062301325)) (node (lf 16577781943) (lf 8560199081786545356862) (lf 16577781943) (lf 16577781943)) (lf 954875276826345483))) (node (node (node (lf 13221798021) (lf 14227767320) (lf 13221798021) (lf 13221798021)) (node (lf 11745452199) (lf 1130534357481406472) (lf 11745452199) (lf 11745452199)) (node (lf 15101239497) (lf 7231862348601457147924) (lf 15101239497) (lf 15101239497)) (lf 3309873)) (node (node (lf 11879456905) (lf 819754092120686644) (lf 11879456905) (lf 11879456905)) (node (lf 1414164371814629418) (lf 1130500274633703462) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1603338648727339044) (lf 7453340372176197894166) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3285391)) (node (node (lf 120407060603027) (lf 1035951071812173878) (lf 120407060603027) (lf 120407060603027)) (node (lf 44535120437257) (lf 7231754255613330292744) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411994831) (lf 7453277332776530870314) (lf 131407411994831) (lf 131407411994831)) (lf 963869285364187188)) (node (node (lf 125906229436549) (lf 1117010369022967884) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027448523) (lf 127552476479496) (lf 14027448523) (lf 14027448523)) (lf 3187075) (lf 14362402902))) (node (node (node (lf 900799099506311300) (lf 7896017197248293535772) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3691421747) (lf 1130488178797658132) (lf 3691421747) (lf 3691421747)) (node (lf 9224362949183415074970) (lf 1044916484390191124) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3473723)) (node (node (lf 12013756563) (lf 109963242962996) (lf 12013756563) (lf 12013756563)) (node (lf 105565935550638) (lf 1130531061228175402) (lf 105565935550638) (lf 105565935550638)) (node (lf 61029942616103) (lf 7453232287984164061210) (lf 61029942616103) (lf 61029942616103)) (lf 94567328481304)) (node (node (lf 14832345229) (lf 13690830906) (lf 14832345229) (lf 14832345229)) (node (lf 58829979607107) (lf 82472499068936) (lf 58829979607107) (lf 58829979607107)) (node (lf 663601) (lf 7453340386469849055280) (lf 663601) (lf 663601)) (lf 12214919222)) (node (node (lf 11879620745) (lf 8634103163766457532500) (lf 11879620745) (lf 11879620745)) (node (lf 123709085556881) (lf 7231799293808627335180) (lf 123709085556881) (lf 123709085556881)) (lf 3293453) (lf 136354878021734)))) (node (node (node (node (lf 1335431) (lf 136351521865752) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 1053967672163516516) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 882782497342423052) (lf 14698569923) (lf 14698569923)) (lf 3277083)) (node (node (lf 7526974222789667537028) (lf 6715425585324827770924) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1098981675319459988) (lf 16845553686) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 123160269373646) (lf 7674539171474529533974) (lf 123160269373646) (lf 123160269373646)) (lf 3244369)) (node (node (lf 954862087049461892) (lf 918834384642457654) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 46734412161093) (lf 1130514569895690302) (lf 46734412161093) (lf 46734412161093)) (node (lf 16712016101) (lf 765702100364902436) (lf 16712016101) (lf 16712016101)) (lf 85771235573788)) (node (node (lf 11208532131) (lf 125359359524964) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 7674593206973476683784) (lf 44535388921869) (lf 44535388921869)) (node (lf 2040053) (lf 1044946171204288568) (lf 2040053) (lf 2040053)) (lf 981894679258415176))) (node (node (node (lf 4630618117) (lf 981894675969933336) (lf 4630618117) (lf 4630618117)) (node (lf 103915460010125) (lf 1130488177992351752) (lf 103915460010125) (lf 103915460010125)) (node (lf 1761367) (lf 82473304375316) (lf 1761367) (lf 1761367)) (lf 3195179)) (node (node (lf 927837190414745734) (lf 1008922876306948140) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1107989974220161190) (lf 1130517866014703642) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15772459235) (lf 7453250300183650320406) (lf 15772459235) (lf 15772459235)) (lf 3424613)) (node (node (lf 31337759285257) (lf 7822338321638029361206) (lf 31337759285257) (lf 31337759285257)) (node (lf 125908377247941) (lf 1130525566220091472) (lf 125908377247941) (lf 125908377247941)) (node (lf 9224444023324234498218) (lf 7453277330577507614758) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 963864884028997643)) (node (node (lf 12148056227) (lf 117661166649416) (lf 12148056227) (lf 12148056227)) (node (lf 8117504253868195217548) (lf 1071931485487300616) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905708437736) (lf 114362765934666) (lf 136905708437736) (lf 136905708437736)) (lf 123158993141771))) (node (node (node (lf 188423) (lf 1835032) (lf 188423) (lf 188423)) (node (lf 16040452263) (lf 1130494775330652172) (lf 16040452263) (lf 16040452263)) (node (lf 123159665344712) (lf 6494019607249497178132) (lf 123159665344712) (lf 123159665344712)) (lf 3424565)) (node (node (lf 14027202705) (lf 8412535051706494795828) (lf 14027202705) (lf 14027202705)) (node (lf 12953559221) (lf 1130514568285077542) (lf 12953559221) (lf 12953559221)) (node (lf 128108474425509) (lf 107762206408726) (lf 128108474425509) (lf 128108474425509)) (lf 3473779)) (node (node (lf 119857170497674) (lf 125356540198966) (lf 119857170497674) (lf 119857170497674)) (node (lf 12101532530700077006856) (lf 5682263782215928414216) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1076488969238724782) (lf 1044928579018096682) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 12080021515)) (node (node (lf 1324114369164140550) (lf 1117018065604477004) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 16040714443) (lf 8781559980984648679432) (lf 16040714443) (lf 16040714443)) (lf 3318163) (lf 125359358771211))) (node (node (node (lf 614411) (lf 7822239228152575868956) (lf 614411) (lf 614411)) (node (lf 12282405043) (lf 1130500273425743892) (lf 12282405043) (lf 12282405043)) (node (lf 14832853197) (lf 7453367392674450538516) (lf 14832853197) (lf 14832853197)) (lf 3277119)) (node (node (lf 46731190542357) (lf 1117004869854134324) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115691421873) (lf 16845766704) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407277777063) (lf 8781415875692177211418) (lf 131407277777063) (lf 131407277777063)) (lf 9328607256)) (node (node (lf 4228112411) (lf 14362001466) (lf 4228112411) (lf 4228112411)) (node (lf 120410416455883) (lf 6272586614173472079880) (lf 120410416455883) (lf 120410416455883)) (node (lf 1666396739890462770) (lf 12751192120) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 116557561364538)) (node (node (lf 96768164659336) (lf 16644735060) (lf 96768164659336) (lf 96768164659336)) (node (lf 1008921229322190992) (lf 6272586616372495335436) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3260687) (lf 136355146457194))))) (node (node (node (node (node (lf 548869) (lf 2031755) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 8634103164865969160278) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 738667308461096972) (lf 6107603027) (lf 6107603027)) (lf 3227925)) (node (node (lf 1155085) (lf 109961632350236) (lf 1155085) (lf 1155085)) (node (lf 819754100241744018) (lf 1130514567077117972) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14832804045) (lf 114359142055956) (lf 14832804045) (lf 14832804045)) (lf 3342661)) (node (node (lf 83418980732527781374738436) (lf 116560312827956) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1597507) (lf 138001460478008) (lf 1597507) (lf 1597507)) (node (lf 1108016365787996326) (lf 999883785980280858) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 116557561364504)) (node (node (lf 12953297041) (lf 15301640250) (lf 12953297041) (lf 12953297041)) (node (lf 120410416439491) (lf 7674539163777948139528) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056439) (lf 936856480001851448) (lf 2056439) (lf 2056439)) (lf 16644137018))) (node (node (node (lf 1335443) (lf 12214255640) (lf 1335443) (lf 1335443)) (node (lf 1351106279510458404) (lf 8634112179761805312100) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1531270608053633044) (lf 1071933684510556172) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195173)) (node (node (lf 253969) (lf 8486322023603420708908) (lf 253969) (lf 253969)) (node (lf 65424767508503) (lf 1130534358420930582) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101321425) (lf 6493992586751244533782) (lf 15101321425) (lf 15101321425)) (lf 3473749)) (node (node (lf 84022336846697872777953286) (lf 12214288438) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 112713432342723) (lf 16845979722) (lf 112713432342723) (lf 112713432342723)) (node (lf 61030076604459) (lf 1071946878650089508) (lf 61030076604459) (lf 61030076604459)) (lf 1026906486276390940)) (node (node (lf 12013854883) (lf 1053968769527660646) (lf 12013854883) (lf 12013854883)) (node (lf 1495239061920055308) (lf 7453250292487068925960) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7986798679) (lf 1071978764487606328) (lf 7986798679) (lf 7986798679)) (lf 1053952271081603083))) (node (node (node (lf 11074084997) (lf 13422362648) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488486540) (lf 137997836550152) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16577650839) (lf 693635710233821204) (lf 16577650839) (lf 16577650839)) (lf 3440941)) (node (node (lf 3288473609) (lf 1117012565898772524) (lf 3288473609) (lf 3288473609)) (node (lf 31339772813337) (lf 137999715598372) (lf 31339772813337) (lf 31339772813337)) (node (lf 15504007331) (lf 882787994900561942) (lf 15504007331) (lf 15504007331)) (lf 3408231)) (node (node (lf 50029725442067) (lf 8486457137089800208438) (lf 50029725442067) (lf 50029725442067)) (node (lf 7822338331541218279556) (lf 5534653800828964536328) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906726093) (lf 7453340380972290916390) (lf 15906726093) (lf 15906726093)) (lf 1053936880133685292)) (node (node (lf 11611185285) (lf 125357748158536) (lf 11611185285) (lf 11611185285)) (node (lf 1695823) (lf 107761266884616) (lf 1695823) (lf 1695823)) (lf 2056381) (lf 123159530078219))) (node (node (node (lf 1122313) (lf 15435874328) (lf 1122313) (lf 1122313)) (node (lf 11879702701) (lf 16845471756) (lf 11879702701) (lf 11879702701)) (node (lf 1794139) (lf 7231916391796985692180) (lf 1794139) (lf 1794139)) (lf 3522871)) (node (node (lf 10134659219) (lf 1053941275965210676) (lf 10134659219) (lf 10134659219)) (node (lf 12684992669) (lf 138000118251562) (lf 12684992669) (lf 12684992669)) (node (lf 130307497435301) (lf 127553416003606) (lf 130307497435301) (lf 130307497435301)) (lf 3187075)) (node (node (lf 10537361557) (lf 119859653066810) (lf 10537361557) (lf 10537361557)) (node (lf 128107132035209) (lf 7674512142180183867400) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449944113) (lf 114360618450986) (lf 7449944113) (lf 7449944113)) (lf 981884783653765174)) (node (node (lf 8486322024707295297670) (lf 16644669516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436448841) (lf 81373255860236) (lf 5436448841) (lf 5436448841)) (lf 3211529) (lf 1035953267949748324)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10469212184) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736881380184383498) (lf 16644751446) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14430150867) (lf 765688906225369100) (lf 14430150867) (lf 14430150867)) (lf 3227927)) (node (node (lf 81000834017446539126980612) (lf 8486466129995403804700) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1387139475112869908) (lf 1130488178931875862) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1826911) (lf 8781695095570539806740) (lf 1826911) (lf 1826911)) (lf 3195211)) (node (node (lf 99516339626117) (lf 15033860148) (lf 99516339626117) (lf 99516339626117)) (node (lf 14161584323) (lf 134703730999352) (lf 14161584323) (lf 14161584323)) (node (lf 57731273498697) (lf 7453367395972985421850) (lf 57731273498697) (lf 57731273498697)) (lf 16644104216)) (node (node (lf 15033663632) (lf 1053952276853243976) (lf 15033663632) (lf 15033663632)) (node (lf 8043708269824413548682) (lf 90169080578056) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056419) (lf 13556596792) (lf 2056419) (lf 2056419)) (lf 1573003))) (node (node (node (lf 1089541) (lf 109964048269336) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 16644866148) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916693) (lf 122055186694156) (lf 14295916693) (lf 14295916693)) (lf 3326245)) (node (node (lf 1433745) (lf 136350985044012) (lf 1433745) (lf 1433745)) (node (lf 105015642841255) (lf 1130500273828397082) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843409) (lf 7674584207470803320854) (lf 1843409) (lf 1843409)) (lf 3408215)) (node (node (lf 100065692762246) (lf 12886392886) (lf 100065692762246) (lf 100065692762246)) (node (lf 125907840311491) (lf 16846274670) (lf 125907840311491) (lf 125907840311491)) (node (lf 1630361895557480490) (lf 111061680865316) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 94561892663303)) (node (node (lf 8338730055520019054755) (lf 2031808) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130305886871693) (lf 7674638242969750470664) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712130775) (lf 127556100358206) (lf 16712130775) (lf 16712130775)) (lf 136352864755784))) (node (node (node (lf 13221601413) (lf 1026937269984591896) (lf 13221601413) (lf 13221601413)) (node (lf 11879702695) (lf 1130514566271811592) (lf 11879702695) (lf 11879702695)) (node (lf 15101255881) (lf 6493992585651732906004) (lf 15101255881) (lf 15101255881)) (lf 3178801)) (node (node (lf 1187981) (lf 126455380754476) (lf 1187981) (lf 1187981)) (node (lf 171527639564312) (lf 1130517866685792292) (lf 171527639564312) (lf 171527639564312)) (node (lf 1876069) (lf 999881586957025302) (lf 1876069) (lf 1876069)) (lf 3457387)) (node (node (lf 85231410240267290920763402) (lf 117659958689846) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8412670172896167501956) (lf 6272523563778688778248) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15906480301) (lf 7674755353052736733222) (lf 15906480301) (lf 15906480301)) (lf 11543863340)) (node (node (lf 15369281669) (lf 128656283091016) (lf 15369281669) (lf 15369281669)) (node (lf 6375989323) (lf 111059801817096) (lf 6375989323) (lf 6375989323)) (lf 1810621) (lf 14228185172))) (node (node (node (lf 9740205138888510980100) (lf 1116987276057215004) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953460881) (lf 1130525561656688652) (lf 12953460881) (lf 12953460881)) (node (lf 9224371956933029675210) (lf 9932570644) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277113)) (node (node (lf 10403111059) (lf 1026926280237154356) (lf 10403111059) (lf 10403111059)) (node (lf 174826577117214) (lf 1130514568553513002) (lf 174826577117214) (lf 174826577117214)) (node (lf 9003074083391570215076) (lf 8781559988681230073878) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 100064618266635)) (node (node (lf 12684861589) (lf 13422362682) (lf 12684861589) (lf 12684861589)) (node (lf 50032947060803) (lf 6272568599774962565128) (lf 50032947060803) (lf 50032947060803)) (node (lf 860241) (lf 936845484885475376) (lf 860241) (lf 860241)) (lf 1053942377691824182)) (node (node (lf 11879637129) (lf 119860995244116) (lf 11879637129) (lf 11879637129)) (node (lf 123709085573321) (lf 6272568601973985820684) (lf 123709085573321) (lf 123709085573321)) (lf 3178765) (lf 15301640203)))) (node (node (node (node (lf 1335429) (lf 11543085080) (lf 1335429) (lf 1335429)) (node (lf 1053937981860438154) (lf 128657491050586) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14698602707) (lf 792710503989641228) (lf 14698602707) (lf 14698602707)) (lf 3162395)) (node (node (lf 112710479093893) (lf 126454307012636) (lf 112710479093893) (lf 112710479093893)) (node (lf 1098981675319574692) (lf 1130500273559961622) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 123710025162959) (lf 7231817313704694988822) (lf 123710025162959) (lf 123710025162959)) (lf 3490125)) (node (node (lf 810733704834072708) (lf 128654940913716) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1613893) (lf 138004682096696) (lf 1613893) (lf 1613893)) (node (lf 136904835915977) (lf 747687701855387684) (lf 136904835915977) (lf 136904835915977)) (lf 774704907143184412)) (node (node (lf 2617548835) (lf 14228652116) (lf 2617548835) (lf 2617548835)) (node (lf 8634058124478159274122) (lf 7231871349203642138632) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1859763) (lf 15972810808) (lf 1859763) (lf 1859763)) (lf 954873077803057163))) (node (node (node (lf 4630585349) (lf 1572888) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577765) (lf 1130480481410842632) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295802005) (lf 6272568606372032331796) (lf 14295802005) (lf 14295802005)) (lf 3260711)) (node (node (lf 1433735) (lf 109962706092076) (lf 1433735) (lf 1433735)) (node (lf 135802505322647) (lf 16845586458) (lf 135802505322647) (lf 135802505322647)) (node (lf 7181492323) (lf 8781397859094644441110) (lf 7181492323) (lf 7181492323)) (lf 3514795)) (node (node (lf 13745439023113) (lf 8633977046484216512566) (lf 13745439023113) (lf 13745439023113)) (node (lf 125908377215173) (lf 1130531063375659082) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307900137643) (lf 765703199876530214) (lf 130307900137643) (lf 130307900137643)) (lf 918828887084204043)) (node (node (lf 10773348923200854310916) (lf 7896161336625625464904) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 130306155323533) (lf 936823494652919816) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577650871) (lf 8781560010671462629438) (lf 16577650871) (lf 16577650871)) (lf 963882476215304203))) (node (node (node (lf 7231862348606289805445) (lf 14362001432) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12819226795) (lf 1130485979237498892) (lf 12819226795) (lf 12819226795)) (node (lf 16711950549) (lf 7453223277486374420500) (lf 16711950549) (lf 16711950549)) (lf 3326257)) (node (node (lf 14026940553) (lf 7379517383576880857140) (lf 14026940553) (lf 14026940553)) (node (lf 1414164371814629402) (lf 137999849816102) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1603336999258325028) (lf 7674701301061115166742) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3482023)) (node (node (lf 85772310036618) (lf 15033876534) (lf 85772310036618) (lf 85772310036618)) (node (lf 57729259970569) (lf 76974940848136) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411994799) (lf 11408965674) (lf 131407411994799) (lf 131407411994799)) (lf 136351522545716)) (node (node (lf 8412526040113556504708) (lf 119860458373196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14966989007) (lf 130851011411976) (lf 14966989007) (lf 14966989007)) (lf 3195139) (lf 14362435670))) (node (node (node (lf 106507) (lf 1116991674103791644) (lf 106507) (lf 106507)) (node (lf 3959857203) (lf 1130493676355878932) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956382669815962) (lf 1071938082557067284) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3506491)) (node (node (lf 7748434236364146507923) (lf 7822338320538517733428) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12886466734) (lf 1130534359763107882) (lf 12886466734) (lf 12886466734)) (node (lf 13208400242012188368994) (lf 8191102050933888303130) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 98965106622488)) (node (node (lf 103914386137229) (lf 123159530078266) (lf 103914386137229) (lf 103914386137229)) (node (lf 99739700883462732043010058) (lf 7453160220494521352200) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811091) (lf 7674728336952530599984) (lf 811091) (lf 811091)) (lf 12885377031)) (node (node (lf 15637815461) (lf 125358553464916) (lf 15637815461) (lf 15637815461)) (node (lf 123709085524113) (lf 7453160222693544607756) (lf 123709085524113) (lf 123709085524113)) (lf 3162383) (lf 15436144742)))) (node (node (node (node (lf 1597575) (lf 12080021528) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 15302656100) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 9395699724) (lf 14698569875) (lf 14698569875)) (lf 3293467)) (node (node (lf 7527046280383705464964) (lf 1116991675177533484) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1499191) (lf 1103492969447112726) (lf 1499191) (lf 1499191)) (node (lf 123160269340878) (lf 8191048005539336503318) (lf 123160269340878) (lf 123160269340878)) (lf 3342673)) (node (node (lf 7822230220957683957892) (lf 954863182198292534) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 55530505183301) (lf 1130517868430622782) (lf 55530505183301) (lf 55530505183301)) (node (lf 15638241481) (lf 792723698129174564) (lf 15638241481) (lf 15638241481)) (lf 900805696441352220)) (node (node (lf 11476967587) (lf 128657894408298) (lf 11476967587) (lf 11476967587)) (node (lf 42336231399437) (lf 8781397851398063046664) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007269) (lf 1071967769371164728) (lf 2007269) (lf 2007269)) (lf 123158724673547))) (node (node (node (lf 2483200005) (lf 123158724673560) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 1130493675550572552) (lf 130303739076749) (lf 130303739076749)) (node (lf 12618104422856248672278) (lf 7453160227091591118868) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3244331)) (node (node (lf 1187857) (lf 1117009267363840044) (lf 1187857) (lf 1187857)) (node (lf 1107989974220161174) (lf 1130525562596212762) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15369789635) (lf 8781415873493153955862) (lf 15369789635) (lf 15369789635)) (lf 3457381)) (node (node (lf 1261038683667218452) (lf 8412634131997808754742) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 117111747289221) (lf 1130531063778312272) (lf 117111747289221) (lf 117111747289221)) (node (lf 9224444023324234301610) (lf 11140530214) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 963864887586111532)) (node (node (lf 15369281699) (lf 119860189937736) (lf 15369281699) (lf 15369281699)) (node (lf 8707800064226900869260) (lf 7231979435594699227144) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056427) (lf 127556905664586) (lf 2056427) (lf 2056427)) (lf 1053954470104891403))) (node (node (node (lf 319495) (lf 1035953265466703896) (lf 319495) (lf 319495)) (node (lf 16040583343) (lf 1130496974353940492) (lf 16040583343) (lf 16040583343)) (node (lf 136354475983060) (lf 765693304271880212) (lf 136354475983060) (lf 136354475983060)) (lf 3473717)) (node (node (lf 1204243) (lf 8486322028001467220020) (lf 1204243) (lf 1204243)) (node (lf 12953559213) (lf 1130517866820010022) (lf 12953559213) (lf 12953559213)) (node (lf 125909316706469) (lf 7453367393773962166294) (lf 125909316706469) (lf 125909316706469)) (lf 3506547)) (node (node (lf 1286173) (lf 8634112154473037873206) (lf 1286173) (lf 1286173)) (node (lf 114912455598217) (lf 6272559592575707807752) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407344681134) (lf 1071950177184972842) (lf 131407344681134) (lf 131407344681134)) (lf 100064886734902)) (node (node (lf 12282290339) (lf 125358016593996) (lf 12282290339) (lf 12282290339)) (node (lf 16040845519) (lf 8781587002582412951560) (lf 16040845519) (lf 16040845519)) (lf 3350935) (lf 128657893703691))) (node (node (node (lf 1155211) (lf 8486322014807327686684) (lf 1155211) (lf 1155211)) (node (lf 12148170915) (lf 137998641856532) (lf 12148170915) (lf 12148170915)) (node (lf 14832853149) (lf 7674728321559367811092) (lf 14832853149) (lf 14832853149)) (lf 3309887)) (node (node (lf 46732801155093) (lf 112162266251316) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953575613) (lf 1130514568956166192) (lf 12953575613) (lf 12953575613)) (node (lf 1108016365787996386) (lf 7453277323980437848090) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 109960223064088)) (node (node (lf 6375596059) (lf 136354072313914) (lf 6375596059) (lf 6375596059)) (node (lf 129206509478091) (lf 693629113164054536) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023669) (lf 909831583300042808) (lf 2023669) (lf 2023669)) (lf 117657073008698)) (node (node (lf 127555161342116) (lf 1117012568717344854) (lf 127555161342116) (lf 127555161342116)) (node (lf 1008921229322158224) (lf 693631312187310092) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3293455) (lf 15704580202))))) (node (node (node (node (node (lf 286739) (lf 85765799510040) (lf 286739) (lf 286739)) (node (lf 58827831877675) (lf 125358687682646) (lf 58827831877675) (lf 58827831877675)) (node (lf 5704933443) (lf 7453223273088327909388) (lf 5704933443) (lf 5704933443)) (lf 3293461)) (node (node (lf 42334217805837) (lf 8634031075386093895708) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 1130517865612050452) (lf 1482805) (lf 1482805)) (node (lf 14832803997) (lf 127553281785876) (lf 14832803997) (lf 14832803997)) (lf 3408201)) (node (node (lf 99516339626131) (lf 8412679166894570913844) (lf 99516339626131) (lf 99516339626131)) (node (lf 5033730115) (lf 138001863180344) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720846502) (lf 1044919782925074458) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 15033491480)) (node (node (lf 15101075613) (lf 15435874362) (lf 15101075613) (lf 15101075613)) (node (lf 129206509461699) (lf 6272631650169745866760) (lf 129206509461699) (lf 129206509461699)) (node (lf 2023651) (lf 999906875724562488) (lf 2023651) (lf 2023651)) (lf 109964048818248))) (node (node (node (lf 1597587) (lf 116553870163992) (lf 1597587) (lf 1597587)) (node (lf 1351106279510458380) (lf 1117019166726733924) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1531270608053633044) (lf 7453340366678639755276) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3227941)) (node (node (lf 9961593097067841011718) (lf 918828887084318764) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 34638307581975) (lf 1130493676758532122) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305041) (lf 738672806019235862) (lf 15101305041) (lf 15101305041)) (lf 3490133)) (node (node (lf 84023517438318590189256710) (lf 900825490804768822) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 117111478853827) (lf 16846028880) (lf 117111478853827) (lf 117111478853827)) (node (lf 1630363545429098570) (lf 7453340379872779288612) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1053928084040663068)) (node (node (lf 15235080355) (lf 15436611686) (lf 15235080355) (lf 15235080355)) (node (lf 130306155323595) (lf 7674611221371986198536) (lf 130306155323595) (lf 130306155323595)) (node (lf 7986798647) (lf 1071984262045827128) (lf 7986798647) (lf 7986798647)) (lf 1053952273296474184))) (node (node (node (lf 13221568645) (lf 954875276826345496) (lf 13221568645) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 1130507969201946632) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1108007568553951382) (lf 7453178241490100633620) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3457325)) (node (node (lf 5435957257) (lf 1026943871886327852) (lf 5435957257) (lf 5435957257)) (node (lf 1405154423445291032) (lf 1130507971080994852) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 15772442819) (lf 10066788374) (lf 15772442819) (lf 15772442819)) (lf 3359083)) (node (node (lf 50031738724379) (lf 8634031089679745056822) (lf 50031738724379) (lf 50031738724379)) (node (lf 8412634141899923931268) (lf 5682227753418909384712) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906726061) (lf 107763280150566) (lf 15906726061) (lf 15906726061)) (lf 136350984929291)) (node (node (lf 15369347237) (lf 8634112164368642523208) (lf 15369347237) (lf 15369347237)) (node (lf 5436465227) (lf 7453367386077380771848) (lf 5436465227) (lf 5436465227)) (lf 2007229) (lf 1053958868151468043))) (node (node (node (lf 40133852209157) (lf 15704342552) (lf 40133852209157) (lf 40133852209157)) (node (lf 106114751783085) (lf 1103492968776024076) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232909840411) (lf 7453277320681902964756) (lf 52232909840411) (lf 52232909840411)) (lf 3178809)) (node (node (lf 10403094675) (lf 900825490670551092) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 1130507971483648042) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229124) (lf 130851950936086) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3219847)) (node (node (lf 10537361549) (lf 16644571194) (lf 10537361549) (lf 10537361549)) (node (lf 15638012041) (lf 8191020976244990836744) (lf 15638012041) (lf 15638012041)) (node (lf 909393) (lf 130853293113386) (lf 909393) (lf 909393)) (lf 123157517262902)) (node (node (lf 11879637157) (lf 8412679184486756958292) (lf 11879637157) (lf 11879637157)) (node (lf 12396576851988690042896) (lf 7453151215494289850380) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3227913) (lf 136354743484427)))) (node (node (node (node (lf 1106053) (lf 1026915279751708696) (lf 1106053) (lf 1106053)) (node (lf 10994736881380117200906) (lf 15034171482) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14698586323) (lf 7231889365801174908940) (lf 14698586323) (lf 14698586323)) (lf 3277079)) (node (node (lf 81000834017453136398098442) (lf 1117010365801742364) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1387137825643986964) (lf 1130493676490096662) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232909938767) (lf 6272586621870053474326) (lf 52232909938767) (lf 52232909938767)) (lf 3244363)) (node (node (lf 117108525670533) (lf 8634103146174271488052) (lf 117108525670533) (lf 117108525670533)) (node (lf 15235326147) (lf 138002265882680) (lf 15235326147) (lf 15235326147)) (node (lf 7047274569) (lf 111061009776666) (lf 7047274569) (lf 7047274569)) (lf 16644136984)) (node (node (lf 15033958556) (lf 13423345736) (lf 15033958556) (lf 15033958556)) (node (lf 8634004080183119200394) (lf 7453223270889304653832) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2056403) (lf 13959299128) (lf 2056403) (lf 2056403)) (lf 918844280247222283))) (node (node (node (lf 872488965) (lf 125357211287576) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 128658296356966) (lf 97318390292621) (lf 97318390292621)) (node (lf 117112149942421) (lf 130851279847436) (lf 117112149942421) (lf 117112149942421)) (lf 3162407)) (node (node (lf 1695889) (lf 981890283426496556) (lf 1695889) (lf 1695889)) (node (lf 105015642841239) (lf 137999044509722) (lf 105015642841239) (lf 105015642841239)) (node (lf 1859683) (lf 91269531746326) (lf 1859683) (lf 1859683)) (lf 3359067)) (node (node (lf 117657878806662) (lf 7822320307239519846454) (lf 117657878806662) (lf 117657878806662)) (node (lf 125908377182403) (lf 1103496271471706186) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407546245347) (lf 114360215797796) (lf 131407546245347) (lf 131407546245347)) (lf 105564659351559)) (node (node (lf 1351717) (lf 1008918480139419720) (lf 1351717) (lf 1351717)) (node (lf 130306155323589) (lf 882780298319167496) (lf 130306155323589) (lf 130306155323589)) (node (lf 16712130743) (lf 7674755366246876266558) (lf 16712130743) (lf 16712130743)) (lf 13422878792))) (node (node (node (lf 11074183301) (lf 1053958868151468056) (lf 11074183301) (lf 11074183301)) (node (lf 12819243183) (lf 1130517864806744072) (lf 12819243183) (lf 12819243183)) (node (lf 16711950551) (lf 738671706507608084) (lf 16711950551) (lf 16711950551)) (lf 3211569)) (node (node (lf 11879456909) (lf 128654404042796) (lf 11879456909) (lf 11879456909)) (node (lf 34638576050203) (lf 1130534359360454692) (lf 34638576050203) (lf 34638576050203)) (node (lf 57731139018789) (lf 1071939182068695062) (lf 57731139018789) (lf 57731139018789)) (lf 3506539)) (node (node (lf 85232590831888008332066826) (lf 8486484158687564480566) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1646665) (lf 6493884492663606050824) (lf 1646665) (lf 1646665)) (node (lf 1067481769849749676) (lf 8191264187117543702566) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 900818890580885556)) (node (node (lf 125906229502117) (lf 16644636744) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449731147) (lf 114358336749576) (lf 7449731147) (lf 7449731147)) (lf 1126034063100707004) (lf 14228217940))) (node (node (node (lf 9740205143286557491204) (lf 6715425576528734748700) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 864788446912544912) (lf 1130534357749841932) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9224371956933029675162) (lf 909808493555810324) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3359035)) (node (node (lf 12013723795) (lf 1053947878001426484) (lf 12013723795) (lf 12013723795)) (node (lf 1432179320012849182) (lf 1130517867088445482) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 9003074085041038983332) (lf 738675005042491418) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 85771235328024)) (node (node (lf 14832345237) (lf 981896874993221690) (lf 14832345237) (lf 14832345237)) (node (lf 58829979623499) (lf 6493929528659879837704) (lf 58829979623499) (lf 58829979623499)) (node (lf 860209) (lf 1044931877552980016) (lf 860209) (lf 860209)) (lf 136351656763446)) (node (node (lf 15637815463) (lf 1026943874570682452) (lf 15637815463) (lf 15637815463)) (node (lf 123709085556937) (lf 6493929530858903093260) (lf 123709085556937) (lf 123709085556937)) (lf 3195149) (lf 15301959780)))) (node (node (node (node (lf 1597573) (lf 98959939239960) (lf 1597573) (lf 1597573)) (node (lf 1053936882281627786) (lf 16644784218) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14430134467) (lf 7453277316283856453644) (lf 14430134467) (lf 14430134467)) (lf 3195163)) (node (node (lf 112711552966797) (lf 128653330300956) (lf 112711552966797) (lf 112711552966797)) (node (lf 1098981675319574676) (lf 137998776074262) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 122610245099727) (lf 84672461881366) (lf 122610245099727) (lf 122610245099727)) (lf 3539277)) (node (node (lf 954848892909928580) (lf 16644472884) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55530236715075) (lf 16845881406) (lf 55530236715075) (lf 55530236715075)) (node (lf 16712016103) (lf 7010510435711887654948) (lf 16712016103) (lf 16712016103)) (lf 810733704162213916)) (node (node (lf 2885984291) (lf 14362869846) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 91268592222216) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 936859778536783928) (lf 1728691) (lf 1728691)) (lf 954873081494143048))) (node (node (node (lf 1409392645) (lf 918844280247222296) (lf 1409392645) (lf 1409392645)) (node (lf 103915728511117) (lf 1130484879457419272) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510330671253) (lf 675621311724306452) (lf 121510330671253) (lf 121510330671253)) (lf 3309863)) (node (node (lf 1695879) (lf 1008918478260371500) (lf 1695879) (lf 1695879)) (node (lf 135801968320663) (lf 1103492969715548186) (lf 135801968320663) (lf 135801968320663)) (node (lf 6913024067) (lf 6494019608349008805910) (lf 6913024067) (lf 6913024067)) (lf 3375461)) (node (node (lf 31337759301653) (lf 1117002670965063734) (lf 31337759301653) (lf 31337759301653)) (node (lf 117111478853765) (lf 1103512764146368586) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407411962027) (lf 7453250308979743342630) (lf 131407411962027) (lf 131407411962027)) (lf 954857684640038923)) (node (node (lf 10773348927598900822020) (lf 8634031099575349706824) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130305886822541) (lf 999873890375630856) (lf 130305886822541) (lf 130305886822541)) (node (lf 1117028512710705334) (lf 114362363281476) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 963882479772155980))) (node (node (node (lf 1105927) (lf 14630469656) (lf 1105927) (lf 1105927)) (node (lf 16040452267) (lf 1130488178260787212) (lf 16040452267) (lf 16040452267)) (node (lf 16711852233) (lf 747678905762365460) (lf 16711852233) (lf 16711852233)) (lf 3375413)) (node (node (lf 1450129) (lf 7822239241346715402292) (lf 1450129) (lf 1450129)) (node (lf 1414164371814563866) (lf 1130507971215212582) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1603338648727093284) (lf 8191210135125922136086) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3359091)) (node (node (lf 119857237680266) (lf 8486529194683838267446) (lf 119857237680266) (lf 119857237680266)) (node (lf 57729796874249) (lf 7453115184498247565320) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407344877774) (lf 909820588183715882) (lf 131407344877774) (lf 131407344877774)) (lf 136351522578484)) (node (node (lf 1324087979878400006) (lf 15034056780) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 16040730831) (lf 7674755336560062316552) (lf 16040730831) (lf 16040730831)) (lf 3219847) (lf 136354072715354))) (node (node (node (lf 221195) (lf 98966515908636) (lf 221195) (lf 221195)) (node (lf 3959873587) (lf 1130494775867523092) (lf 3959873587) (lf 3959873587)) (node (lf 15101305051) (lf 7453340371076686266388) (lf 15101305051) (lf 15101305051)) (lf 3211583)) (node (node (lf 1220629) (lf 7896125296833490157620) (lf 1220629) (lf 1220629)) (node (lf 105565935550638) (lf 138000520904752) (lf 105565935550638) (lf 105565935550638)) (node (lf 131407277777123) (lf 765696602806763546) (lf 131407277777123) (lf 131407277777123)) (lf 98965375057944)) (node (node (lf 8117414155484147122316) (lf 14227767354) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 99740291179273090748661770) (lf 7674521149379438624776) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811059) (lf 111062486171696) (lf 811059) (lf 811059)) (lf 109960491499578)) (node (node (lf 15637717129) (lf 126458065109076) (lf 15637717129) (lf 15637717129)) (node (lf 1008921229322191048) (lf 7674521151578461880332) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3211535) (lf 15435874315)))) (node (node (node (node (lf 1204363) (lf 100059450884120) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 15436873830) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 909804095509299212) (lf 1744981) (lf 1744981)) (lf 3375389)) (node (node (lf 7527046286980976582794) (lf 98967589650476) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 34638441930791) (lf 1130514567211335702) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610177982670) (lf 8781343815899115896854) (lf 122610177982670) (lf 122610177982670)) (lf 3375445)) (node (node (lf 954862087519248516) (lf 981884780365168694) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 55531042054213) (lf 1130525565012131902) (lf 55531042054213) (lf 55531042054213)) (node (lf 16712016073) (lf 855774093315080228) (lf 16712016073) (lf 16712016073)) (lf 900805696709787676)) (node (node (lf 12013838499) (lf 1835200) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 6494019600652427411464) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007253) (lf 1044949469739221048) (lf 2007253) (lf 2007253)) (lf 1026930672914726923))) (node (node (node (lf 4630814725) (lf 1026930672914726936) (lf 4630814725) (lf 4630814725)) (node (lf 6936768500368374268044) (lf 1130494775062216712) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1540295949585891350) (lf 7674521155976508391444) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3260715)) (node (node (lf 1140957193) (lf 116559775957036) (lf 1140957193) (lf 1140957193)) (node (lf 1107986125593821334) (lf 1130534358689366042) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15369789603) (lf 792716001547780118) (lf 15369789603) (lf 15369789603)) (lf 3506533)) (node (node (lf 1261038683667202056) (lf 8486421108292781178934) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 125907840311429) (lf 1130534362313244752) (lf 125907840311429) (lf 125907840311429)) (node (lf 9224435015574619766954) (lf 909818389160460326) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 981879286095626284)) (node (node (lf 125905692565667) (lf 15034024008) (lf 125905692565667) (lf 125905692565667)) (node (lf 8707854109071898132620) (lf 104462731952136) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056411) (lf 127557308317776) (lf 2056411) (lf 2056411)) (lf 1053954472319729740))) (node (node (node (lf 1122439) (lf 1053967664244621336) (lf 1122439) (lf 1122439)) (node (lf 1450033) (lf 1130500272888872972) (lf 1450033) (lf 1450033)) (node (lf 136353804878024) (lf 7231889370199221420052) (lf 136353804878024) (lf 136353804878024)) (lf 3506485)) (node (node (lf 1543675923) (lf 8633895980591412068404) (lf 1543675923) (lf 1543675923)) (node (lf 12953559197) (lf 1130525563401519142) (lf 12953559197) (lf 12953559197)) (node (lf 130307766132933) (lf 7674728322658879438870) (lf 130307766132933) (lf 130307766132933)) (lf 3539315)) (node (node (lf 15944730714125) (lf 126456051843126) (lf 15944730714125) (lf 15944730714125)) (node (lf 13490495625) (lf 6493920521460625080328) (lf 13490495625) (lf 13490495625)) (node (lf 131407076245678) (lf 7453340383171314171946) (lf 131407076245678) (lf 131407076245678)) (lf 900819990092513334)) (node (node (lf 12282355879) (lf 1117019165116121164) (lf 12282355879) (lf 12282355879)) (node (lf 1071978771065200842) (lf 6051198665889813790732) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 3514795) (lf 16644833291))) (node (node (node (lf 1269899) (lf 954848888547131420) (lf 1269899) (lf 1269899)) (node (lf 12148170899) (lf 1130507970007253012) (lf 12148170899) (lf 12148170899)) (node (lf 15101305045) (lf 8191237155624174780436) (lf 15101305045) (lf 15101305045)) (lf 3350935)) (node (node (lf 46732801187861) (lf 7896161325630509187124) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953575601) (lf 1130517867491098672) (lf 12953575601) (lf 12953575601)) (node (lf 9076870068535266394278) (lf 882790193923817498) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 109960491499544)) (node (node (lf 4228112407) (lf 14630469690) (lf 4228112407) (lf 4228112407)) (node (lf 120410282221763) (lf 7231817306008113594376) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056437) (lf 1044939574134423608) (lf 2056437) (lf 2056437)) (lf 119856096297018)) (node (node (lf 127554490237064) (lf 119861129461846) (lf 127554490237064) (lf 127554490237064)) (node (lf 1008921229187940496) (lf 7231817308207136849932) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3326223) (lf 15704342539))))))
set_option maxRecDepth 524288 in
private def p24236 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22a74cc0a71d2f227c70f4e958dc218ca749ca9314f22904748c13502493a3e06280c114693a36111821f15813a2e37085e69cf3017473c4e8980b6029c56181289d0f03240534b358aca2cd2742c28b034e0b52337c6eb0cdd2cae2798b2a875316fc2de8083072229941d48b269d0716f44d54e81833239fe10585d38c72174c326826294b3087452c4e7d808637b273dc5bd12c139e6018806a9cef16442c282bf05f139d637385ee9ce70a7470f4e2f8af638bc35b4e7180960262737c20b0c6239b6373863a913f227c3194e6b80ba2b32734c56b1575399e596856915f539962568de09cc717d437285ec9cc301f402080989cbb01040218176951f0f4c54745ff879e2c922eec0a70bba17fa72bc5f9014d38ae02e8ad89c3715ac5934b3d83b2064c10c4acd83320762547c07d0b7e16f47154a5582d6062a425c02504311d3606c860b895a06422ebc07f1c35029659685c30b8216fc2de82590c16391c7308a8f05ea0be415880a514be2bdc54a8e57030238f40b28b01030e29ec1ae849b026e2bfc1ec8afd077e14941cd884a814b029403c80630b7e295410f874d04c6193432785d30bae18e42f78acd06ba036472980bb1c7a05941e9815d0112000c01b820b0a4a2a12566c56b0aca2a8459e817903d62aec5668e3d02ba397252ac5bf14aa0604536835d0ad629aa547cb2d1cc2182c723825900c60bd417c82b115f629942df821f151e0f141e583d10e9a02ec06c818909362cea547c079043e03045474e618c16391c7168b2d15c6297473180c100ea096473082f915ca0a741588a93151e17641118a4103d22b02731c60b1c8e38b45718259165a16fc17c82b115260604578835d0ad62bba730c5bf07960f44577835d15e1176602d80c50272029c2fa85f90ba617642f1860d1cbf01ac00081249cbb030401c808904c617bc72dc6e70c9d396604183d30175394656180a68ca7194c0534deb8dc21832561c60d113f1b842fc46538bf637ac092460b84b20334305807d1ca2018c59682f901760ac4726889f04362b0a2edc5db0ca52b0e2df8ac31cae394c1ae8ab502f215ac5504e539ca62af40c08a8c9ca705e40be8aa295872bec53a83c5151e03140f48a48951f386402d8a9a94eb01dc03c8aaa913f066c025807d0b8a17042c8858f0b1a15fc04e8e15052e03d40ea8de903d60cb4273460b84b201f47288063165a17142e085910b1e15fc1208e5305f20a741588295019a02ec7268e1501ea29d4305889f15860a2454b8af7151e2aba561c5910b1e03d453d8a7114e62a3e0bc8077078a01f42c7858d00b6038c70c80c9018a2b0c71c8b11151e2912561c07d0b1e163451b8a87151f01041e9809d1bd20ec4189460b954e2a3c3054a7594ea2a3c561821d1caf2ab40bc8a9495872aac0bc8a92951f2a3c0bc8aa694eb17142e082411c2a16442bf8295158629d4553860b80ee182a561caad15862a5457b8a7b01c638e270ac07d02d6385271cc05b051204dc16381251caa199a53ac07d043a2aac5498ae500b6038c53a8099005a01240208a791c72290253ac16b14f20a2409b881c8c170f142e285c1048201f42c8858f15862a3c5538ac1158a016c0718e57013a02641cb816b01ea29d46f48137060a0de40928acb0c1614942eb868d06ed395e02d802d0092010453a8a3d1c7304dc71c4e558dca182270bc06b014e385c2f14e5384b2077417c4e518b7a068c10c4df39be6098a719c05d1c3118be719862e9c9f05e40924e4d82ce38f2725c031027601aa724c6e50c5d391e2e285c10b7a390e1228249010209547214e458492390e0ce82189c831b9c2fb4e3f849e0bfc17a4e3d8b7e055e03f81569c2716442c2806100c60afc7094e3b8c1e1b4c31a4e39818a38de092806b1c6b1824719c6e50bc5180e37386029c6301041b14e2f8dd61b5a716c5bd1c4702047114e2b87520e42714c6110332075c713c5db0c6d1b2637486c89c4b18dc05385db0bf9386e2df8e1a9c47095410a4e2180fe386a70fc19903ad3876251849a9c3703b40ad4e1984c6029c3268e178dca17d270ac0490131384e05a82f89c2302b417c4e098b7e199603f815a8bc3178433241a79c1219ba0d2c1a5034e1662707c14702c1196637486589c1b168413d82969c17067c0154e098dd6195a703c40508451b6636c857a8c431884351c6e30d451abe34f86eb0d5d381634f86ab8dd61aaa2efc65f0bbe1a9c2114e039c02166232dc6210dc6196a700c025004e132a6e6c58d0b0237326ffc2df0b9d0ffe12a82108427094c10943f787ee02bc1ff4dfd880610826fdc013004e0d126fcc081033a09541094df7890206326fac29301d204524efc5a105b60a524edc9db0a16277a6f9c62f0dca19326f8c2dd0b9d37be057818c9bdb017c06880729bd71b4c3074de9816602dc015419f833e06842cc436380be03641b180729bcf03440c54de587ba02ea6f1c481077d3786068818c9bbf034402f835f00e5377607281169bb712041e14dd987aa0ff26ebc5bd1311375618080d704dd374e128855e9ba312ac2e744a5949a119c528435d894a0f5424d40d580be03541ae80729b9f122417285ce9b9b0b7c6e5c4890b9d37260d182108d731ba435c4dc78902173a1fac36f08d10fb61f683f50175371620884130055370e0d1825303c9) (q (ReplayFast.packedGroup 6 0x16fc74c858d0a0e020c44f817d00ee2cb45758215043200a41c9808f1ddf051c4c3c9890aa2261a44ac02f0119023e1cb821b00b2029c2fa86e50bda16142c685070b7a023c5328097110f225c2a8889489fb07bc27e41d99d1618f20a5cb29110e097458b888704ae096c05c817d02962bac02c81d915b1297e06280bf14bd07660cc85bd0aae13c40ec86330dc219e41754887910e3a662338b2482972ca47778e9902960f5c7554ef5803a02ea0a5ceef02963a6612e8b168297052c443c3db1d55052e7778467110e052c03b8edf16362cc412e82f907920a7471f8afd0bb22c3a443cb291dde2c5c7598eef162e0974233814b00ee16f44438ef316620f2474c48879dde119c0a5888715d60f247768b309de70f6c2ae4e9980b22c6c598825d018e0be414e82b11d322b6a778c25d0ab9221e03085c30b7e17042de888701060f6c1c88eed072a2b9c185825d078638ce06680ba910f01dc2de8aed16362cc40408255110e085417a80c715b6086c719826b15f93bbe23382cf15d62c94776c0810b7a095c10c80290b7e0f6c1ca4eeb89e23892774c3d71dcf16f412b855c9dcb12b41fe4ee395e229745778467151e2bb2770c2cf0b7a002a76fcaa308ce2a7a76ec0a70bea1b942f1806c86e709e47588abe801714944c44009859e0024005815106e6083a2ffc5ff16593b6e2fa80a69c4b38940ec4ecd9d9a029a76cc199059e086c1044ed78b7e2662769c0591da53b5616782e89da700cc0354ed189e21582767cb1b05422c3a71bc0591cbe1acc31b81d7000e000c71b4e5f80b217ac3088e5e913f0f4459641db913e076a766c5fb1d971b4c33d4ec9849e0be2763c0e302f201e416782a7029a3a046f586188bfb17f410486b30c813aee0ce8eba9d8b0184221812e9d8305ec03b8ec0845f01f42de822f04293b0e128855c9d830ba40a6867d0d661872731ce63014d3afe2fb80a69d7b02044434ebb8b7a020411682169d4716342c285029d0704d453e4e8181c60492737c079041139a62e285c10b7a09241238dd784960862443c5bd110d2ace369863e9533190435985f294e701f406782331ce117762ee869c910f068c12982189013202407c80fd110d202642780ff101129c62fe80a694af2ac42eb8a9893572a347468a708dd32a5c2eb8aae8d431ba4350496184ea0a32477c27505a91ff60cc86919cde387a13cc7fd04f217141818e8284f31ff413c8691155a3a8c554805d1d4a391c03e8e671d6e16f470980cd05f202ec14e83db07ae2ae455d807b01923a041318aab0ca2086437081930c66075a348ceb70b8a16442c285c10b7a01fc2eb86911d1a382401282bf04323934751824510222a5453d813715ed1ff613c87fc900316f446747fd8b7a3a0c13588ce84f309e46eb46638dc218cc70f42a983ce0aea13cc5910b0a16f413c8eb7156a175c34882bf03c638fc15442d79c7e2ab2154c5591ccd0a9613a828a84f309e416b8ebb156109e616b82790ce21b8c331829d04ee1ff42eb8691153223bc58282a510020aa2477c29d0d22175c54c82a31609237e03f85bd11bd0aa614e86910afe16142de8ad7055223bc56381eb0b7626a2477ce090b2217142bf81af052a0a7434885bd01ce29fc14488ee90030a74348807f043617142de8b0505460c0c56b826903ce393410a8ac714c6088457347fd853a0b5c55886919d6e0be216bc21b0b7a258416b829d10021ff43488aab042e00940d18aa9054e04b454646918b7a200410d85d70d22237e10b80251c111a4654982a115c90b5e4b082e7043616f44008a730bae2aac3488193042d09e616b82e712c20b6413c827704ea1a442eb807f0b8a15fc2df85910b0a16f415e88df052e039c0ad4691843616fc2de8aab0102085c10a8015005206740d180ad0172092c12b8395154e2aa45568abf1572088c02e81d700f60f3c52b8637013a1acc1cb869106ee0c1c55983b11cd1258675e8ebf05ce16f44b089ab154e087455685c50afe16442c685850b8216f415d829503de245427481b1145526ae17385c50b2216142de82bb03ce0c0c4d54ebf9d7a16f44d58ebf05ce17141818aaf03ce0a7c5544ebf8afe16442c685c10b7a2a9c4ef8915036228ac274851b14653af617385910b7a3af44d58ebf13be24542de8e4d10ce0b14530822115893afe2de85c50afe161418181f50b7628ca75ec2e71d77175c539c5910b0a16f415e896085af17142bf85910b7a0b5416b8275122a0a5c14a8e8d15623adc75d8a7314753aee10d81f3155a087c75a8a569d73088410f8ac703e62be2539c2f505fe086c556821f14ae17142bf85910b7a2abc75a8a73052e04ec40c4eb784ba093c7334ea18bae16442c285bd04be399c12e82f91d420afa75ac0cd1c293ace2de825d07ae1572758caab0a4a2ae2252c4a514753abe1ee855c9d4b097c733825d05f238b4751825f1cce09742c88585053a0afc75280c91d563ab61eb8b269d5716f42ae4ea987ae02ea752c5d704c6194437086331c5629d42de8ea503b63a9e27885589d4b38ac2de8aa90aba0f141ee8e1902fa2b7a751c25f1cce09742de82f91d43078c2ac4e9f81963982746c0e71c113a1613a8e849c83029c720863a8c731b9431c4a599d1a296452e4e9d810209542de8215043638ca74dc5bf0b7a0e441d48397005e) (ReplayFast.packedGroup 6 0x38a474949878b7e01fc0ad80e701ba175c002827900b201ec1e7852515a229e45498135054e049430786d30bf6029c05f8e4d14b917562df85d4910f00141b944fd800a09e455d8abf110e3ac20c9c005032602e405982790b7e16f47568ab502b6009410c8aeb0a4a2c944438b26832702e405b80b30d3216fc2c68585032629ac2eb815b004a13f20c9c0050326023c7534193817202cc0028279130e0f6477481929d4f031c1e280b9016601642df85bd14d6175c0ad802501ba039c10c8aeb15b22a6c5408079054e04d43294ac3878a001413c8059158601e405385f90dc21834749852515b62a7c58e8a849d2701645528a8b163a2b82561c3c5017202cc02c806507522b44549807b054e029c5618e9294d7001455a44fd89fa29aa748c17f154a2a7c59ec52515252c761538e9094d716442c282bd03c91a6634c8b168bab01fc0ad80190ba91a662de8251109625f434c855c92fb001405f80c714d6393455d4699800a0f7404783c501661a6403c8059014e17d437285e3000a01642df8ab50bae056c54d80e715022256018813500d5212e1eb836c8d330db412880b3032700142df85bd156a064c57543a9800a16fc2de8ab915da064e425815a811f05fc0c18aa30bae2af2002c005017a0314063808f0326297c57f807d1cce09741eb8698832738fc047c08f03263af476c419387520014062819307ae0db457d4193800a031c05f80c5011e15fc2df858515fe2c740c982cf112a07bc2dd897c912b2c742df85910b0a2b7415d8b11053e247a002c0051cce2cf444a83c51d7512862df84a116813a5e1e28ee6912b001444a8e66967b00140478b0b8b8a16fc1818998913f0b3c153891e912b001403b8141112a097417c829d15f6227c54782b107ba2c2c72985d91535227e0028afb1d76097417c829d00ee01641ee8ad9165205f474e80a71d2e2baa44ac08f0b7e225475e8ed0912b3b8c44a80770b7a227c56b8ee7167a2b9a44fc07700b2029c2fb86e70c2e225404785bd0aae227c1678151000e2b2456c489f913e225603b80590b7a02e41ee81db014e17e437086331d4e2b6402c8acd11292cf60cc8b3c9ddb16fc7614ead9d5a2cb2775c3dd07ae2cea774c5251649001671f80049dc705ec58b4005800a3af40478ed98b7e3b4658b8ec315d5076e0bd817d163d001671f80048013076c0534005801200141d44ec3859e25fa002c0051d591a36373868c9647020c1c845ed87922ca2002c0050013023c1b680088bab035c05d4005962e023c02c80050753023c004c5bf0b1a16142de8b2d0a0e28542a88a12800b05ec1e280b9016601dc2de83db164a2b6405385f50bee1b9437385ed0c2e18ec34683a906ea00140048aeb02960854532821b01190ea605780b300ee0e5c1cc839b164629940a5804d15d63b6404e41458b7e1282047c5d5011e2a3c1d480a50289023e04785d51d86051473385bf093e16442c2824f05f2110c15f4ec38baa051475dc5bd1de105160a28b169d330ac417c4e898b7e16f4709c08307291a6670980ba8bab023c1ee8e6707533b8c0a2c08f0b7e051470e422f80c6093405d4145811e0f640a2419394d6052c5774145828a031c05f80c5011e0f542ea8b3115fe29ac0a58ee115dd051674481450b7e023c1ec822f06da2bec2b98192845f16fc59683cb032505162df808f1d120f6424d80830b7a0e541858391072e05140bd807700b2029c2fa86e50bda1a645918035045e2b6474c8afb1d760ea410f808c9d770d4c1f34e99810616fc2de8395061600741c885c1049a221c05d80cf1bb508be74485bf011e0f6424f843b045e110c54d4e89964a023c74483c70b7e064a744c1451d123b845924e89811e261c5968e89151f16f45474e89811e261c0a2807702f616f456c8199165a2cf62ab8ac980b23baa117c17b00ee08ba4c3c3dd165917561ea83dd167d051604781450b7e0f6404185bd072a00a45758eed0432092c2ea8b2c828b023c4c385ff167a05ec5758145011e175657d85bf0ad6064e1ae8b26828b020403b8059014e16f41258ebb0296085410c821b03262c942fb86e70baa17d437285ed00ee01645648a650066051259ec08f130e2cb2250c4a10935261e2de83dd130e2a3e12d855c930f261c5928aeb078e3ba4593498787ba05ec44fc07700b216f405385f90dc218cc575889504ae3b4244ac0590b7a2b64575808104ae2cf233dc3dd06db16f4761422f81c60a9c744408f811e2ca20a5c24b045d051644a808906da0514006408f811e052c74c89870cf6227c0528b16913f052c0478e99130e3b8c33dc17d00ee0b3c44f824d151e19ea44fc67b018e020c03180bd01760f4c593467b913e016405385fb0da619ec17549878296399c4c38ee2910f020c2df85bd110d3b8e71f8b16930f052c2c285bd0b1a141c04782cf130e2cb274dc30b019e0f0a443c3d301b63bd41ca408f9dee3a6404185bf0b7a023c05c839500522bac1258217110e2a3e06280c714be2a3c57f4887829616142de85bf1d3216342838083072a0c2c1c8889f02fa2cb444383e1130e01dc02c80a70bea1b942f68083028e3a6a443c5c30b8216f41e180971dde16f4443408f9d323b8c0478ef79d7a2baa771c0830b7a02f406280bf018e3b8c10c801b01760f4c57f822f14d5023e0a585850b7a))) (q (ReplayFast.packedGroup 6 0x17661e38e86893f010403e80d100be170c2c685850b8216f404e83b900e60d842818556841301740bd849f09420b3c0cc84fd16760f1c06880771602032405385f70dce185c31d82090436398475a815d151203840a644a189fa2bc224fc5c50b8616fc2e08245077e127c16785d509422bfc59d821f08ce22a22eaca6d09fb119c58544a18b7e0e6c453896f043e119c580449f8b7e29745788aef08ce0e6c4ea43d3889a01ca16bc17b00ee001451f8a4f1482290c02e80c9078e0b3c0cc80a70bee1b9c30b863b0412086c10f821d146a28f403e804b1d6a033451b809901c205740a6424d967e29bc5a1839b13b5076e02e8ec6829716fc2de8921123e0dbc48d400b956a002c58b4145849a154473d400b801616f4040824b0432006c2c8858503b60b0c0a28373164a17042e1814b077e0b5c1cac39515220a8456a42d782960b5a126c5bf0b7a09344a742d7964e29941cd8940849b25741b7893e828b2c9400585bd0102092c10a82d705ea16140fc81db0b220b0c1e9814504990f4e2c2858d0a0e2b642df83d3129e2cac59643d388ce2d04595895e86e7036c1ea80ba83b7002c2de80810496076c10c42d7956a002c592867b0b7a020412582151652119c126c26b1dad076e012801b0b221614126408f9cc60232005c00b011e3b8c1b9408f83b62ac433d808e83b719ec0ed414588ce3b7c1538ade80172c5c5928aeb028a0dcc2c8858500160b0c16782d7072a3b845704395854e2a6a16bc5bd124214945964145956a002c57585910b0a0b0c33d8145162e163c2c2867b088e212c167839505ae2c921cac5bf123e25e4414812315220a7c54b42d78b8617042de8edf08ce2b7c153892106de246c1df82d7077105162c88585058600142df8a3f1472291c252889e80172bac0a2800b06e50db613480ba80172c5c59282cf0b7a002c596424d857604b20a2c36d04a200142c685850b7a09340a28a3a849b0f7457580610b8a15fc2c88585072a093458f8adf059e0aec589812d053e0374072881f1d822a2414b80f911a50e567158b1b15b60e5405283a98cc619e21cac0a51da909361268aea85eb0014524424d849a2c5a16bc0411bbd0ac623380050b7e3b0c523424d88ce3bb20a2c1f9024f140c2ac40a595b60a7c5874005824e38fc0a2812705ae3a841268127072a029416b807f04b2018c71e82f505f2061405d83dd0562001454a818116010b5e093824d04b20be41588ebd000a394c0c98886849b29ac1ca8e67024e175c12e8e76800b00141ca8145849a399a002c127000a0b5c71f84fc800b049c1e9825905ea018c02c85bf028a01fc71e815b1d1a03740c280bb078a0014053807900f60ea2002c12704b20be414e80590bea17e437286e10bc61834002812502723a0a002c12704b20be4158800500b226ac72586e8828b049c1e9825905f20ac414e8ebd000a2ae453a8aaf151a0e5455681450bb10f4e09385910b0a0f4c16b85d709fa0afc76442d7818a049c00282d687a7049c1e98eb70bae39dc09343d3872a00145568ab915520f4c0a2c3c5079a0f1c55e814515750f4e0028ab900f6049c02c80a71d3a17e44438aab0dc209743198e7305f10e5671f8127824e2c5a0c9c3dd151d049e0c98127093e12842de85bf010600145968afb156a056c013839507a6386a250c3db151d127e0938005093e023c1ec85d4893f064c2df81270106001457d8ab515b203142eb815b01ce1a62126c00507b63a240138e091569049e0028279024e093475e88870bae3a445928127049a3af444385bf00fe056c073819309fa175c02c807b093e17fc053449f800a09e475e843b00b217d437285e3093e149444a8a78893f17d437285e300b22254545424d94d6175c126817f153509360c98a6b0b7e01fc0ad80e709fa175c52f8127032629ac03f85d709fa16fc0ad802501ba039c126849f0bf60f341e783c709422cfa2fdc8df00f616fc03f815b01ce037427e85d700b2029c2fc86e10c1a17ec03d8059043638622fdc059152a29ec58e8ad2893f16fc03f815b01ce03742eb8987157d10ee59e8aa487232bf45718525160509362de80b904322b0a093c391151e0e442ea8193072229ac03f85d709fa16fc0ad80e71d56095c06e805912fa127c21d8a8115a22a4453b8adb00f204d409386090c1e1b9436985e30bf609340534a81872216f42ab83910b7e25f424f843b032629ac03f85d709fa056c0738eab04ae037402c84f1150e2b3403c81990c6e2b2435985eb0c22093454f82a7025109362df83c706ba09324becad903260e44535807f0bae13f42df815b01ce3aac12b8a8715262a044be4a938b7a155a540c19900f201642788ac9159a0f3431b8aa315121acc15381351cbd1a6654d869915012a1e53c86991525297e56d897d953e2a1434cc2a7026a38da2eac0050b7e387404744fd9c9a297a1c8c00500b216fc05983c507ae0f744be808f14d6175c0ad80e7164a2a6c540807b006204d470b424d92fa2b745508a87026a39e20c9cb170d32170c2df85c10b7a064c57a8ebd049a175427e888707c2020c1c883951d3608ba57ac193000a16fc2de8af501060e5455a802702b52bd634c8193000a09e42df8a6b00fe175c0ad85d501ba039c1258abf1dd2175c5768a9302fe261a55fc059154a2bd4570817f054e) (q (ReplayFast.packedGroup 6 0x29e6d582ed014e34ec175cd3719e6302c03c82cf02f6087c106863b0dce19dc17540a7854e029c64c42ed85da36ac03b817b04b634ec69b8c0b059e087c106863b0dce19dc76a425b9aee017403b825b059e06641aec20f0cc618f212dc17b19762e9412d8d5685db33cc67e8c0319f2017403a821f0ff90b5e10782c39566186a053c17b00ee01741538cc116ea32ec5fa80c5059e0664017821f041e18f431d86410dc21b9c35985e70bee17cc03680a7011a0d3c1e283e3072e33a406c83f884f31acc33e425b818a04e471b424d80ba05ec1d48ed4845f1734181419382f20a8c71b415b829632c41508d3e82970a9c14f8cc8824f38fc04740a58dca1852047c0050b8a16442c285c1014a05042eb812706060af413c808f149a2a7c767891902963af457682070baa22820a5c5910b0a02942eb82bd024e1714181808f153e3b3c57e8b1b161e24640bf805b000a29340a0827900fe16fc56d8e4d1c7a056c534816501ba0304542814b1c722bb456582d703ee095c59a8b388297387c1038df2811f2c5c0528e3d02ca393403d81410b2216142eb82bd04f2049c2e283030b82052c76b837106de064c75e82451536016c0bf822f03d2296445082a1158a29f4530803d0182023a117c0a50bae049c2e283031c9a05042c88585057a09e40c98ebd1536052c06885bf00fe056c00c85c30b822bdc1c882a104b608bc05d83d7077d064e05281410b2216142eb82bd04f2049c2e28303029616fc03f815b002639342e185c1072a08bc1b183be829701ec71e816502ba39342eb80050b7e290c51c8e8f146a28dc02d817f006e052c04485ef0dce17dc2ec80a7149e0f341ae8a508297001410d821f11be2902093c0a50bae01fc00285bf024e079c0f68a471472291451e817f054238f40ad816501ba38e451b4145804e0d2a093c0a50bae050403f80050b8a15fc2df85910b0a0b0c7268e3d02b6059401284a5024e295c5238ad714c629fc57381f31d722c1414b8ac71cd20a8c176412780fe16fc0ad8025094a03740098e3d02ca39340a082790bae10ec1ca8127093e0d8c1ca85c30b820efc25083d3161e2a7c09b8a84824f15fc2eb814104f2393403f85bf02b6009425285851c7a059421d81f90b7616340f985c109d239a41ca85910b8a0a5c06e80130032035c13480bb024e3a8c0398193049a0fa4575814b028a081c5678a8b162a0bb6144889a849b170c2e083bf0499064e1ca8193161e2a7c542813705d909360a2824c894b16f46eb44a18326170c2e083bf07a62bb459c8a9f166229a403c817f024a0f2c0618e50893f050413c85c30b82212c1df8b25045f08bc76b443b800a170c2df85c1147e293451c8a37148229141538525026e294c411884b06de0efc41042ed82fe049430686e10cf20bb21e9ced708760dbc49482a715a21494570422f86de24a20c9c05b00ba2a42052c0050b8a17040528ebd032628ec555822f155a07a41818aa704820874458422f8326029400281ed1475064e0528ebd000a17142bf85bf0b0a17041178a4716362b9c1e98af903e207a42dd8ac7048208744628467163e064c2fa43d3800a13f2117c0a50b8a08bc1e982cf093e07c4181857f0b0a16ec4b3449f87a60b3c11780a51d7a17142df849f09420c0c4b244a1800a064c252449f800a290c2df8a5309420d7424f43d3814a3af4117817b14ea00142e2857f0b2216342e08a4115c62bb40f881e915e613a41818ae504822b0414a83d300823ad453c828911da133c6ef8ae887a716fc52e8a5901822004457872f06e23862117c0a5045e17e40f68005149a3b84529422f814a00141e980a50bf207b416780d7000a17f403e822f0bf616fc4b2422f8b2217142bf81e7052a00145228a3d00fa035c2df826b045e3ad41ee8a37094a0a2447145fd800a212c52780d70b8616fc2e08a35077e0e6c3bc896f0bf712941ee822e8bf3029475e800503da29022facb2d15f2001452381f10aca2c822eac1e9048113f60f68a4687a707b452642099c82083a052c0a51552002c55885910b0a0f4c15d85d5155d02960528b1681ab011c06a40a58412002c2df80a506ba16442c283d3165a13f415d856b15ba15ac2ea8b1089fb0f4c2c8858515a60aec2ea8af6893f00142b58a4e814b16442c2849f09fa0aec052892c89fb127c00585910b0a13f456f82bb1626175614f892c8943001452084a51dd9127e00583d38b8a0c0a16bc0810b8a17042de8e4504290826005817b00ee17142e085bd0412020412b82150432086c00d819d0492033474b80bb05ae0f5c57e8b311c560f4a16bc5c10b8a002c2de82090102095c10a8219033a0924066801b043605ec03b8e9701760f7471582d71616119c77583d381923862093c58d0b0a16f40934209801617142c8858504122bb416782bb0606029448c42b180be0f4a104c00b0b7e08241ae849f0942175471885bf06ba00141588a508bab0b3c005817b00ee17142df85c10b7a09142ea821f018222a439688ab08ce0dc456f80a7033217f2250c5bf06ba0b5a24fc5bf06ba128216bc4fd16010826005817b00ee171416b820915ba2b4456983c701920b3c2fa83dd0bf2127c10d83030eea38622fccad315a22b742e285c30b8209141df8a5b0736087c45345f589fa2b7a104c00b05ae16fc10483dd1c39) (ReplayFast.packedGroup 6 0x33402080731d3e05cc0b8809d00be01f42b8872d03221ad441983ef077214fc6748325066613243ba802a8e5b07dc066804100e63a7c0b98171013a017c03e872d0e5e1dd416b82f101760fa46dd4775804a03bc14b81d48e5f0ccc2a48dcd09cd1cb654f8a9d09fa33a2340c0410d0201ca375c0cd00be01f469081f70dbf1b7c6cd46e985461b9e3048e3b01c51b9612e80ba85e7097417946e39a921b860cc80791cfd1b7e2b885651b2e0d746ce46dd9caa038a36dc07904c639fc32880031d1601aa0ecc1970066082c0ec806a8db3151c12240898072065c0448a9904151b5e10d815d1d3d1b5603c821d032e39fa17bc29d05ed1b4e06c818c8d9b05c4363c1730b9d0c3e36185ce861b0c3c18685988d87012c11e83b701390f4e11e83d28d7b1ad42e746bb82fa0f2472b46b5809608f404e854510651ace0be866c8d4f01ac71a80e28d3b010416b802501de0a5c096823d0b9d04b6066812d01391a6610e803d0d2b065c144820b0366189e313863c8d23057c341468b8c7a1a2674a86088aff01242bf4685825e16d415d468381c209e2160c20f0c7a3a540eb42b98572162c16040a7814e358a340c36703f9029e6a4808f014e0a740cc86090c6239b41078dab059e343a33fc63f1d960ba233ec05d1c49002602e80088cf712246fb406d80b201b2035c05900d501be02c806e829b01dc0a641d780ba075a046c0750119082e03c820a829f01dc0a7408980ea02221bbc07b06ed049602d812486eb01ec1ba408b80ea022a107c079041d19e637186d88cef1b8c35d466b8dc219aa313c6e10c4d181637086048cdb1b9476d400d8dca0032330c6810cc1192e340864a8cc71ad435346478d6a1a52320c6b50d15188e35a862286131b54184463b8daa1b3231bc6d50d1118ce36a86bc8ba31bac2e8462b8dd61b1a312c6eb0d85187633f869c8c3719fc34246198d6618aa30bc6d30cd9185637386248af71b7c2bd46118dba15ea307c6db0af5174636b857a86131a0c184400d8ba20032306c2cf02f60ba2304c05d1c3d038e071805b1c9d084e040821287ff02041ff45ff809e37d21c6c0830719028603e80a0813b01f404e44e98b3a13a214cc5a105310e3e041838e8727020c1c9453b8b7a14ea0f2c06303c908660408218842302041084215810208522fec0811b91085e040821688df16fc237453f8b7a14fa238c5bf08e111ce2df847288db16fc236413380c204ca039c05f00e5026e03e809a813301f404c409f80fa027a098c061026104be030812e89cf167427344ef8b3a13ba275c59d09d513b62ce84ec8873167c21c453d8b7a14f22a0c5bd0a8114e62de8538852f168414b429b8b420a6a14ac5a1052916ee2cd85ba82ab01fc0aa415980fe056223ac5bf08e917ee0238dde8bf3018c6e145f7800a294a2fac00514a117ce0028a4e8bdf001452645e7800a29122ecc0051485175e0028a408bab001451f45d3800a28f22e2c005146d16360028a348b03001451d457f82d60ea227ec3b50b9d0f4e11d85ce86bb097475440a7814e36aa177c4a118ed083602080cb1cc20bbc0e18114825b0e440ea40a7814e0f4c0968cfd1a76354c60b807702f60b3c0cc820f0c821acc30e835c825b358c68784a100c205ec167820d025a066406e82791906057c61442c396c6057c5ab420d80f2302c62c821f01c2057c10682c302990f4e1e98d62894b131c01544a181ca0b5a24fc5450b9d123e32e843b8daa191a1e9c0a707a635221f1c0c51cf10f4e0cc8061025a004c06e80e5072a343a1d4c0cd00fa026c04c818b06e2153416e8240872b033403e82cf04f2057404d8099031a062c2a6848105ba173c2d0859f0b022a0c29f880911c90e462a485ce86e3033403e809b013206342a6823b1b8d0d7616b807701ba03940a6815f18cd0bbe02080cb00fa398404d811505d70b842a6824085af0184096427980f205ec16782d7029904a672d863a814f029c0948d451ae634246af8cd30332038c0bc807700ba09e4613821f041618f437086331afa0a8c70f42799afa066402e82a31c3e18d436986330c1e1b84092863d026e082c63b821b1d6904a60948cfd1a76354c1778cc0825304a41758d6300f206641ae827919310d76153819900f201741778c03043e1a42177c2a7033201e402e82cf06b904a609482ef19f232ec1b88041019601f46ab813718c205ac75a8ddf06c6026c6fb854d07710dc615381510c121b9433382cb1aad0bbe1778c9902fe0a9c1c8819900f201740658e1f0c661b8431e820b0436340c09b83708723066403c805d0196387c31b86330d661b84308863d024a082c06f821b06e3385462342ef833201e413cc2cf041e18f4370863304b701740ad8e1e82a305ec02e82a71d0104a60208cf3025203241b18d4c825332c40718d37059e04a40ae815b1d8104a60658e6102a2086c2e940a79b56029c12d8d3b1a6e2e646798cb102b604a20a8c07900fa083c1068197043639c468c412981c605ec0628059059e01e41b88151029a05740948d4f019a0bb2094c3910252184413c82ee8723123c76682ee86e3016403c86190c361b84369860d0c7e3a04106813504363ad462c425b814e056c02e825b170633f467c8c99018a01e40cc817f1c3e38dc31981350dc2311c31e8eb50436082a176c4a30319)))) (q (q (ReplayFast.packedGroup 6 0x33c430482890ff905460cc81db180607cc6788d03044205420edc1991d3e086c681815184160a7c34540dd9a92029c0a88199058603745e082cf0d22076c1078b6316ea18f435d84a081bb02244258199059e09e410780dd0c7a3a5412d86b505ad0b0e042819902ba057c0018bc10586099e167820f104218fa001c00318ee010c6be86e90c5e334a001c199059e05ec107863f1d96000c174829f18dd05460a88d490332099c5e082cf04f2083c070863f16c62086765800284cf05446a4819904ce309c167827903b6083c06e8bf50c7a0b5c35dce950d69099e02f81511a92066403c805d014e01f40208267104205ac0b888291afa31dc302863d0416086c04e80bb03e60f1414d8d271cae0a240be88191b6215141ee853c84cf029c0a88d4904a2099c0b588291afa36d463b80e103e607e46938db3020613cc35d86008c0b03846be86050206212e0f98d26905306641678279041e038431e8c6f1d2a0a7c304403f8332082c31e8e9503f2182414f8d211b36360c267803f036920061358e9e82a320040ae8d49033201e402e882117822d5c167817b00fa083c31e8e6d1bd63afc0a883c516ea208e03080ba904335240cc807900ba029c02f86db184e0b3c0bd820f1cda3afc1e286fb01751b6e36d8e9e81c7334c0718d7c902305ec0bc8cd2900305741338d488c1b37ac0a84267814e062c0cc82670c1a309c60f867f859e05ec14f867f041d183674f8bc11766053614f824c800f02fc017806a8007183414e84a102b5000600385e300d600040018278800f0b3c0528639029a001c107477985fe093c067823304dd0536167817b0299189e17f818a836b065c105862703691dd608b811f01d20a52397c55f0aba1cb6260853e8d3b00dc34e46e38d2a1b8610d826e8db709ac6f346d7832e038401e82790dae1a5235ec0e502611aee7248e6a8633101c184c31906111ad614e86088d3b088434a40a7814e35da081c03d0512040a34cc30d0691038e15180e28c1f0f741ae43098612183a340c25d1bc918d625d853e814f358c0538d0e8c5f039416b8115053a0a1c2b8c7fd0c1113f630b863481130884044444584ea0b4a1f1c3490a92378a1d4c029068d0dc62cd85ce86cb041c0dd802a86bb09742af42f38a7e12ec26481d4856b3a5435d42af80d600bc614424383323924096c2f703ad029e053812d1a92066461480c500f22002106c4850b9d029e09680c51a92066403c80a7041a1b8c062800500ca066412181350276332458686d51a42012c1b881730476033403c8e7f0b9e086c04e8549076a0bcc3ba82b5055e04bc14b8441061f067c0ea4243818a31bc36a813918aa30f40028a8300960dc40b9823b019a0314032819900f239fc2e7821b0d86027463d83b5006a32241798353053a01b43178608847b3a2c036420d819a0014121804b0476083411e821b1d6a02640b9835d1c4e17ac1f1836515060c3a1aec04b019a08f410d809902e6027475a86e9047600140cc81d7053a0d741da83a90b3a2a743ba82d6875308ec2e74365818a0f8c035803518f50d762b98dba85e70b5c3ba85490772138c100423d818a1b6a106c04b047a00140cc805d00f22c342bf837118de0574106424380ca07ea11ec0c5043a0762106c0e107c600c42f185e51c9218e4006860303ae39ac10784b7020604142d382d1054a101c2e88656825b3524096835d018230a2096c0cd025a032410685ef14962f5c2bf8b6317661a645c7804b04760ea40b988110b9d0836064804106c636ea096c0cd014e01f41068d49025a17bc525857f16c61b545c7804b04760ea40b986e1043602745d9813716ea13f40308a4b0bde017403c8bd7047a0a743048e27048615ac5ed424384ba02ec1e283dd14e205f45ec423d85ae04cc07880ef0eea11142a4859909ba0ee2096c0cd014e01f46a4805f008201cc11e823b03ee1b8410d8e9f013a05cc09683b507d202ec12e8eb70b9e2ccc2b28b36825b3ad412187790ae2048474f81731d6a08ec066804116622cbc34e872d055e064414b82b1025a009409742439b1a320c09b8ce0847b0334340420d8d7a030461486bd041a090c0648bd7017a08ec0258a4b0bde0ea417981730b9e08f439742f384761ad46e881908487292c2f782430afe2d8a121cb8f0d322eca106c0c9017a3524020824302d639f404d818d041a0fbc07282f2848709840538d4904860d92408c23d10130ed404e42f39b2e1ba4674424383ee0664105863d1d2a075c14e805f00fa032405e8243101205cc34e881110661ad4179481180fa061c40f80bb07f6097404b83b50a7a204240fc0b905f11a7611d869c90130104039823b0136063433d83ef0d3b2cc4597869c86cb010406480bd00e607f41b28c891a621a646cb46bd9a921af41ae4801843e39fa3fec6350c2e0b1a36fcc1f0dd22fd21aec19900f239fc10f8c2885e70bcc29e42438dbe1ba41ae8cea847f090c2e5823e8d7b352435e819900f21b8e75a821b1cfd1af66a486e316c62ecc34c8b8f00960334370821b013205cc11d86bd0e5f012c066809902e6027411d8a4b0bde061c2e7854510b108ee02580cd04761bae0b880988d7b292c2f780cd0d791b8e37586e286bb15c42b28ce906ba33b2375c0a71a92087406686eb0d021ba43bc821b0e5d1de60fb8dbc8e5f) (q (ReplayFast.packedGroup 6 0x334c07284a11d8a0a746d882b50c11040e18080d71d6a05ac02482390466026c3ba84850b3e08ea071c0d70c15028e71f80a2814b322409d8d968147028c052800501460664167820f0c7e3b2c0bd82e9053a0a7c0a58c6f05ae03840098394814735f409d8c768113066433f400b9a92066405380d70016038c06a85ef1706292c051818b032205740b5816d16ae37440448b8f046a052412140e381ae06640718b830206057403281928207035c313824281c707cc0718cf11cca05740448e311805038e0f980d70206003412782ff032212ac155805f00fa01041f68072801b38c4115400b814e035c6a48199001a002c2f78b831496028c0c5815d02d605bc0b68b5701122e3c121824f0d75028e17f82671781002e68780a7008607cc06b8d49001605740b5825b1b56093c17f81911852022469880a302a232aa051c179025a0f242518d328017035c00580a30c4e36aa051c6e902b60932005c04303e6035c160817500161dd42cf8002801b029c06b8d49033201740518209170600340ae8193049e0bfc0c884a317b205f4071400d81ae0bb40c58bd905fe05f41e4800d1781082605380d703e608246238d0319e20a2401e86950d3a17ec10d8c031a1a010474f817302e202740fc829b020b0ee40828d128413029c0f98d4901ae040c104822b049e0bfc1574209814e3524081815d03e605cc0b8829b1c7e076605381f9008207cc06b8d490332002c0ed80e104f2349c6be8db3007a0a240ec809d0bf60ee46d481058a8a1524267890e820707cc06b86db0c4e08aa071c3c90259028e06b8bd71a2232240f98d31007a365c34a869d043630c436b8daf049e0412032c2ff0c1500fe1718294801b01e416782088007034c021807303e605d475a816b047209ac3ba818f013637441988481077100066b18d0f0002000c05f8c29000202f4053800d058200346a481991d6a086c105863d1bd63a54304829d0942056c071400d814e38fc0008003018e028c05e8d49014e00fc0ed80e1058635f4018819900ba0194025804d1a4e36a4144869504360ac40ae800d02050ac658c8005013e0ecc1da818b04770c042e740659afa00c40cc805d00ca07d469382890d2a086c04c809d02ba0ec40818da9001b18043038603001a18642f281b7062e01ba032c2b11632001403281ff14e608ec36342c383320b3c107863d1d2a182414f8d8c83b7066463b867f18dd00fe0cc8daf059e083c31e8e950c120a7c6cb4003800235240538003170600fc60180c31a22340c1618c4701ab010c1b1403f807e342405e82c1007e342405e8c4703e633c401e824f05fe1b8c681403f83b6300c0618d1103e603546788221007d0b0e34e868a83b718bc0ed40038002352405381b500050546072815085830bfc52a4175846e05d474f42b184722022157c19109060aae0bb82e51ba906d605e82ff05ed053e35a86088007053c0538d490002000c12181f303f2096c6138d271b66030c01c8221036a36bc26780d51b51096e0cc82cf041e18f474a825b0c120a74250400381ee05ac0018242829f35240cc80a7000202f40a7819300160aac0f9822b814a31dc6138d7d0d3a349a052c199059e08ac05242ab833201044148b1918ee35f4302863d0416086c74f809d02e605c40f98d2705360a2424f881883272f043418b62829f090c0f9824302ba0b0c0a781931bce20043748c26848706645e0867f176508ae14f82c083b303840cc821b041618f474a860903b2349c34a8d7c83b3066414f8bb300820e520c9c1990562064c36f803d1d3e086c10586950c7a35f43068cc883272f045ba82a70dcd053e0018b628293093c137410585fe09ba06ec27b052900066b18d49014e0374000810502921de46964149849e3b4c2f18e490c120a7417c4143803e0b5a082c24f000a035c17f82430bc601ac082802f0062299c3708be6820b3b4c035802f180d000606e80011a9204146848c03005e01ac2f18e490c120a7c68141059a120664681829f0c1218c47138e6d0bd6082c035821b00623ad462340a58d22307a000c0dd1a92066403c805d014e064c090800102f60294613802f00d6178c2f28e490c7239d430186091cd6083c14e85a705a2050c0a484a10116003463b84b706320412052c17b033201e402e825f010a076475a8c7701c200c403585e30bca392431c800d0c061824735820f041612dc2d382d10286041420385d10af6190c2f082ab020608aa000c0a71a9203740c9819900f2017400082af041e0b3c1688c27005e01ac2f185e51c9239d430186091cd60a742d382ef014a053a157c63d1d160aba000c0a71a9203740008daa8613151429f400183320b3c000820f02ba18f45398e8b1da634b20a7c0e102be00340a7808b020a12dc20583088dd30664126829f053a307c25086918d2231ba0c9c1990326334c1678001041e057431e8e8b1da601ac655802f0dd1064e0c988111c6e0a9c6be46e994e62fd20ecc21b0466076469340dd814e38fc06e42f7849e066437482f70c111ba612786b58c6239b435a46e185fe093c0c8818b090605b435dc5cf046a09ba35ac6e104150ac665586e91a410546158812e825b066403c805d1cae3a5409640dd814e035c6a480a701ba34245c1815102ba18bc60180890d1707cc678462f82d6311c681829f03e6) (ReplayFast.packedGroup 6 0x3f4155469b8b26165c0d6423d87ce08f434d40418082032c03946d7815e0642363c2591d311aee02d818114e11ad620b83110b311ac6028843506951a7623d837b01491a561a0804f09d91a4631d86b08d1718ac32b468380c204bc00f80ba8c33021c30c440d881a16d42cc467f863e19ce25984d08c7f1054223463d8b7a2cb412e85588c73191c35f425b8966096c293463584fe042c14c463189661adc31585268c5f0b942a6809704890ce61948339005518660b18621084d051600981448c1b0134050460b8106020439644d58966134c11cc2390d8112362d585150b75073e03e80810a96073c123446580fa02041358209838608fa0a1c20902861e1221ecd5b1846087c6b741438412050c3c043958542345a0a1c75d0286020c00f801100fe061c227871b0efa11543bd81170df6100c07d8123087a30cc61e848d08ce12a4238877e8413050c10487e3030e201422783950e7a1c54041801f002201fc22a81170e721bcc20180fb024610f46198c3d091a119c25484710e7d0e56227818702860e5439184650e4e081c054801f0022020422a8459022e1bbc0398123186a32e409d8b6c88cb113c39180a90106008c00f80110102002c392845508b21c8408b86ef0e3e01cc1a48123063e30e45b8813b19890e561ca844f02861834232814700fe01f430580870102115422c84a9095a128c26a861907c61efc3db8703040e048c64743e3810601f4011801107c60eea30cc0a9002201cc0418023010201fc291800b0bd600041a487b70e06048c30c4627816602c404180810b0e16ac2f7460d88aa1f6423b844f010601fc23884730faa18343e7461f81f60aaa30cc07d00fe18443dc879108ce2dac64d8353192918463088bf707322fca308c39b073a337a1cac0b1004207941ca86078b5616ea26acd05193a0a8c67a43958162008428b81e485e7147c2dd42098ece1dc426a814305e611540c38719028e1cac041807d00460044040807f0ec608242408761010e2fec103876d00161da41a5860684131d8c0c38719028e166c39580a9003e004403f820908b21be408b807301f62d6c09c8c3285e702cc041807f0eca11dc01e839508e10826041807d0022020403f8cf717fa081c04382210eda1d84677854504120bca306c48d080210f438945eb81060204005807d004600442a285ea8c172ff45f482a317f1181e1908bfe8c0b198c21046038cc61842300c489077d17be2af85408bd70f041df83ef06911796319865c8bc3071c11f457b84e60a3227bc4b309a51356058808305f2023a252c08300fe11e425244cf899e135437b80ff0e09135607d80f90ea1133e377871701fa1c8221ec5a9024603ec21e8e05084512de14684ab8cc21aa2252c40f08e5125e27b859888d3081c16c85290c7619ca205c63309a1101e2d0820887f70ff41df43b3810601fc20a84728763013404e41a9835206ac2cc43958946127206dc0db07f508b6125822d06eb067410843639ad63b246bd4045808a01ca1a6c4b309a90d0e2a0854507190cc66728ce709e632ba18cc46706e90c5e292837685ef020412a80ba85df151429d42e9818a01aa168c05300550b0e26185b30b3104a613181291cdd0b0613d82e3052d0ad6067809c856305bc2e742af8962134a155c403084509e631286b684cf1054237411f81ce055208cc11f0026046212dc4d10cee1b2a127c343002e0d32121c58709d108e6330828a846f1a8435c84d10aea108211ac40f087108ae2da8446841f16d415e420b85b6072c14d420985b6173a0edc2db052d076619d84ec836b069c4b041938d4619c20c7c47b070611b20c5c10f087105fe25f84bd005505ee207846c82eb044414c41738cde187a0b8c4bb09d105b613a82d882a301ec03c815082b709ac1814151896614b20a7c40508d1052e03e8e32829311ec239412d809a026a082c12d02f20412096c12d19260604685412d82fe05ec0c18c9c820b05f40bd8cd68207031c05f80c51831035e2608538814f010404d40a5892e105423640a381da0552044c4c10ab901960798154807b105423b849108d90036073816502a9002e2a18634800300046b1400381ae0032000c001014e352400580bd0006031c05f8005007a01946018d03014a04ec6234065800a028c0528c1f0112019461340a582063ad40b58049047208dc119818f0eea167c6e8403d800a30c4052800d82d6040c0c540038016029c006803d15722adc5c1800301aa300c0618d10807b003400580bd1a92029c09682ff032212b400580bd014e3524006812d05fe06440c5816b02920394097844d1cfa2d5c0618bd6801b002c05e80a7001a2e0c6238d0303e633c401e82890bf61a5434e8d0d0436300c74f817302e2010414d81f906c6041404e400d801602f46a480a7029612b400682ff0321003612181f30019052e0058d49014e06d40538d49048607cc11580a71a92090c0f986db02ba05cc0b8829b03b105260a8800b017a35240cc80a7025a093c17f818b02d605240a582a3029d05466a48001014e38fc0a88cd3011233220a8c1db026e36320a5cce901862fd20a4cd970186307a096c25b1b55038e26484a48017343c05380011a92002c051814901c604b20a4c19905fe099c6d5412d814e00046a4800b014638fc0cc805d00f2099c6d78d7d0272))) (q (ReplayFast.packedGroup 6 0x12cc29447c5836213521f8c6590c250fa61f483f08f871afc320835a8f830c341a347bf9286213409189e68f7b0c8406f87bb8c86135a3dcc1cb09d51ede20b85988f6b16ec2d6845a8f67162c2dd44b781fa12da3d5c551143d1ea61ec838e8f4b0c6c6fe409d82ee033404e479f802a00a41a2479d839a13ba3cac9d7063626fa3c9c4bf037a13b23c7c51d09cd1e061ec849c87f701f404180a901660fea37ec01b0df91d3e00d874e8eff04bc15c477d896a1544294477b80fe01f40bb476f862600aa386c7a90ede1c34162801a89ff16cc0f184b90a2613fa3bcc5170c0d1dc674f836887270c2c1c9476d896a289a3b4c16908711d9e25f81bd09d11d9623c840f0ec7014c3b0c04f08711d762018605863e19fc30286be8eb7101420189fc8ea317341e1414f8642053a3a5c321063e26c23a3c0fd08451d0e02983488e83033404c473f81f6207239ec0ff0da20d3239dc0fd0d9f1b3c35f45d184e6169c2e8473980361e4a148c5e505211cde0ef82b88e0316cc15f46db8b661c02301c603051d12de25b86da8e6b012c0504731851a1b3c32f47218096026a384c5e5051d1b4635f86c10cc2198c368828e8e03078c28146f1838e0902368c579084d1b3e33184288d5f0c442654697864237f2324c2dd0c91062e242833d03151a4e16e83708cef1b2c33b86728cf3009c00b811a87e30fc405d464984d60922323c4170055069e0d384448c8b109c321c6630d7d180e2bc842281b303641fe45fd838e13ba2f5c26b038e09222bec0ff01fa2032210c4190b31053e202814f0d5e1082115c419025608aa2b4c57d0b9d155e2a889f68a5b12d42d282750c0514ae33c86cb0a59145618f8dfc83a30cfc0e884ec84a7144433f41a38346094c10c42398a1608e211ec0c704790d960e4836487ab0f5424e43e187c21cb2018c0310aad0f8e24083e2881b167c20643a389121c82157c4810bd502de28582ae816b01dc55a401d8b7a02d4030801d0b7e02dc70980631cee023a0e7c2e1039d0e8612985fc844f012c0ea41518eb6089c0a887fe844f150c2a3875b044e1a5c3258644844f1d6c28a854300ea01ec1d18151044e0e841f2852b0c8615a43e4452b82a214ac11346438642190a322c07500f21d2c3f68229836208a2321c07b00ea190c3cf83e506360e8434986a3085203f4384464388b21f9a295c1510a2a01ec03a845308aa1fe42a187e70a8e190c3d583e5063a0e8434986770a55190e28887aa8a57135c0d88746844f145403d807500f21f742a385430e821f6c0d882290c92191c1d1831d0c861f7a0a8c515044e14ac0a8874b0a961fb2295c51500f601d4367864707420f941d182270a5619143d587e70fbe0c8422987c88c8b01ec03a86cf0c8e0e841f283a30c8715a43ed879d0642115c3e2456988b211543cf83210f2914ae2a587310e8211643a3422780f601d403c85690a561b44367864b0c8e1ce4113456980ea01e43218569044d190e03d80750c92191c2b383a08a2b14542a487c28a2b1fb439e85150de2151c2a687bd0f1e054436586a30f8211443da84570f661b6c38045158e7a01d403c81b10452190c31581510c8a12c43fb87350b5616ec28a878f0a8a1e92322c07900ea06c411486430c560544322867709a6142428587f70c0e1cd63fc85450f811bc639e87310e6a15143a181510d961a8c3a384570e6e114439d86db0de11cf639e873f0a8e151439a473f8e7a144439f854d0f7a1eec3e081510d9619dc33f84550f651cfe3a187470e82054436586770cfe115439b473d8a2201d403c81b10452191432186770c56135c0a8831f0e7a15143fc87c708aa1f7239ec7b30f7611543e047398ae60e82375c0cd0dd51c962ca85028e0f12ec2a184e886870d0c29d457f8b2e0afa001c0030afd1bb6288850f144d19f64e58551139919b64e5831d13c1032e28585111391029e06580a68ca7103c2374559898a00aa109c1a30425155e09d806a88d70f6423545058a8a131c1c0853885d300c417444a7833607921b1c557017215621b0c04d013108c6023836100e50496242843881bf101421040ab894e0ff202bcda51b3214946ac401b8a0a01846638725026a00c41a780ab1b1e031c33e87250a0a0184663813501be0d3c0558d8f018e1c1c2518d9103020f2432982e71caa049414e836300c6017c02b801b04be19b403c80751aaa30740fd823107fd194e0308cc700c634f402b82b91af60a9c37686528e0f1c942828061198e04d4383472d8e5a0d4c1aa8dbe8e5b36dc1ab8db88e07164c21c45058e4a14141a9834f0156363a33ec5e300d514162828d8083af06540eb40ab816e02ac77245058e06017c2f3834f0a0a31b20ccc1990cf91cae2f284d68c2b1854327472797ae0e745ac472580be2ec2374c01d001e0d242a483448a0b00740078349068a152400c800f0236045c2d086e888d711ac24d45018a0a161c28047238a9a37c2390c54d012e0f0a38dc1b109ad1c5e38b8bb08e3312c4268471786a6360238ac13716e51c16382871386a631e2382c05f16c11c0e21a8c6c8df70a8c5b946f98a96173a37bc5ad0b751bce07e84288dc316bc370423984720aba044c50301121412377c5af0b751ba61718dca8dcf11f42e746e381fa1b6c25589608dc3018c030827b057d1b7e25c85028db7) (q (ReplayFast.packedGroup 6 0x1192277c40501f6108a247c207010601f4040807f010e30445fd836f028e1e0a232c48506762592210c54b0bd504a66388c4f18c631740648128839f02c40e743e380fa020436c43458442087c62643358a8e182a123c54d1b9d06462328142811302244028509048e0642188c4090ba1064601180110152064422a874d08b20f8c1a2878704df1424396424781621bbc0e7c2f90f910476247822481131c2c28486ef011204742f08749151a1fec3c282070db61fcc0448a8d0ff602cc05880810ab6073a08ec6db0e16022454680b301620204284811d0dde09ac3fd87f30f0a156c3a48207039f15446b3411d8db61c2c04485090dde1fcc54687fb016602c4054807d003e0044040807f0ab609bc0e7854b0842071c28785510eae1e1412384ef0f5a17341728333066a0c44394811d0f961f5c07f814718911b6e38580890a1212e436d470b81121c2c03e8509123e152c2f584210b0e1fa248fc0b10152050c13747e98b761e223b5c76b0f1b1e345a4821d169d1e3610f822117111c2e044878d00fa02040a1854b05ba09122f0c07d01021782044c70b01121fa448f87c90f11247e05882f88e4b162c39247e981620be405480110f92247c22c807281132a3c28487e90a161fcc2d981e301112a3e28486ee8bdf02cc0588083010217ba3f2cb930a4a2e72044c0b3016202223e8c43506911f260ad81428ed72d345c38223173d1c2e38587c910091c2e385876b0a161fa23b5c5090b7602cc05880210c4e16bc2b081e517aa13cc5cb470b8fe61f94284870b0a221e8a385c01f08a21c2c09787d116e6048c377876a89cf15242734703890a0cec38181d88927009c20d815502910dee1bd849308d92a36040808300152a2e06880449513078c2904a878b36167c22f4639830e11721d2c3a50c72135a542ce2f09a12a0e0af808a9113222407e887485b309d410382d8900312144d5461581d200aa274c59f057e234c206812e85a70b9c16943a9802a0ea2210c1c70a9613a2131c421005506ce2878800832f016402d8b72806703140cb8033043a098c30a81b2950317242e6824491cb2394185808e94ff0f747784a7b844603046f94a798a9213ba53bc0e701d611ba53ac48708711e3e2a1878e912b162444a406d817e01b2538c1e303f929be18e84d094db1fa43a481b10ead29ae012811494d3008c1a34a6783520842532c21f04c5298e27187b294c306a41ff45819c7a160252fc15514ab004c52a4a5d804e004c2a28543068d0b5613b82d494b701e403b8bfa94b313743d94129832e08740944a5797c62f7c36a8be094ab009c1a342858052009c142830c94a701e410e8e1894a3329c14f8ca0949f293c69e82a71af5293e15182a11a85293628f804081db03b40974a4b8086046a524c0d10321291e18587a893cf150c4f3415b85ba056a522c04103f51ece02981d48487072c3d982950b96090a521c0fb08510b0608882c08623164c237847306221ea24d5c5bd0a8a0dc227ec29f135613f41644a418aea10fa121c2430b7528fe16d80dc947b0b6c0e580dc94770e2c23645f98ef2146c37785f903f928e606483c91c3128de0298918946b016476e41ab842a08440d58538944f0bf42e741718a8614740b849fd8a8e147425d81c709d1279e25d853a8ca711e432949db8a3e1bba4eac4871bfd27262ca8587057d26c604d8248935f1c0c27645eb85ba17aa0e8c54d03a107662a481d88baf11dc2eb41bf8a9606fa1dec0e5025d0ac616f82b087770ef42e483ba93570a7c0eb498780a237ec08b497d808601ca4bcc2e103860a524b7c4e70ece0ce232dce0f0cb62582310c40501f6108c3108e0e92cf14ec1d0850692cb01f404183c08843229c210494388fa250a4a7c5950b0e0af21d9c47d0765250e05280ba8c6b0d0431a4941881e104c33241bf897e06fc274493f8b220aea46fc05102350ece1d988df00551ede20b83128d1716d43db4225840e08922ebc49104cd14a634585288b1b17642eb858c92530cbc20884389243354468d82231819247e05481909233020c48c424b8496085248dc24b0421175e7168ea5043e175a0cec19d042d2466185802a921f095410c48e59d12023a0cdc439089216242cb84131b8a066c471c12f057d1e063c0847281c30b3c07048c5918a2342342c6850571237e23e841d02a6237c3d4847291bf11f4414846f071e054c6f448d3857e03c60788598918b28cc103898a915f0d5c5d844218b6a1082455c107005522a613e827f005518d6171832f0c69229e1408283005518d60888635053209f401548a193ae0dbc507489f82220a6a44dc5b508320a0c2cc48958b2e0aea443c3e506b121662d7884a81d303a40758598909b151c2de85ce90970a0c15d482988fa11b2395c54705ca16f424185ce85171cac145482188aa245a40cc4b30a4d2046100804503f920263f382949003154427a47ff8a9e101a321c64301bd1ff60c389ac8ff307ac15f46918fb623ca1f9c3f307d602ea1fac69107e91f663ec828a81c3038476045598b62166426185588fef06bc4ef47ed865610e23f3c1bb039200aa3efc5190a050b0e20b82c28f8f072414c46778cee1f1a3eec9ed10ae1f6e13982c5096d1f662f2834c8fab0c8418f89ae8c87190c1a646058a2218123e7c6410d7d1f2628486068f8f) (ReplayFast.packedGroup 6 0x12244d54193828e13bc0c982d4843b087427b469584d6070c34a404d809a1baa10ec21d0d811a561708e7d040518361a086950871012e050860d00961f5a307c5450706247c29e84c10c1d08e60d882388cef003c20d8a3b00550e562cc80e3801e038a0d9c00f101105d6007810d115503be077812e82372ad45a94063896a06ca030cab7072a2944654405f85fe0ae200ec5450902101a00dc11102ea165c53a400f801e2a64401400f801e1f8200cc2070ced003e3d7878b003a018c030805f0032003c00d88030e221dcc37082b908aa046c3ac87cd01fa12b425482fd151e0dc437487048037006c40187af089e1f4c3bc82430fea1fac287849108aa1f3231fc4030c09124618f84b11595006e14e801b092218fc16287108c7f006c227806100be006400786f50ea6048c5b984550276046c61d44918e1a1d5200dc8030036124422887ae89232a6437e84910e72006c3cc878b0032003c31f86e10ebe048c22d871d030e045a38ec01b0f16018461b818701f61c7231fc7390032003c08d874f01fa31b2248c45700361eba11ac47904690b96248863e812f0b9404b854d0491102e28584b108152b6608882e314ea2b5e2cb829695ab1b3c26b4ab389620ee214fca4f19a20a7c6574aa38ad62de254cc4590fc1192e258850b09a1057e35b86c10cde192c330815e87c30f846df45398a7214fc12b8a6687c30f845e9481b8b0e13aa3e5c23f10361f2c0d1496b8a2225aa548ca911842032460a4a918182030c6b6421d8c96089203dc21d180901d603c807500f63042537cdc50871098e3458262883b32dc66185251981106e20e841b005518463088ab317ea0e7c6744a398a9a2a42276c4bb09d91ace0c08a3880ef01dc359420d8b3e08321cac2a30729185602f80430c290d161a28be48d0328c42858a2c88e302cc1c4847108e61a042c985408e830a5c13f82d6877f012c3a042e98bd20ba2170c2e103860a6a1dcc3210d9e2a8a1b0c3bf06c20ee21b7c409028e0dba276c1c709d929a628684b114dd240e26481ac91c317342e58a989117004453446db80fa08fa2bec57d0db6222c07c89049113007c08a48518bb61aea40bc1b9038a00aa403c851100e205a428c0f901f6238240dc2dd15aa26b2405c80b111203ec07c89029017214440580ff10352b5622782dd133d21fe227899e904f01947018154900f209c43f80fd100d209e07f80f9104d2b4e0f781a3047d2b4652a8158895710a42558abc955305542eb42678886028c13347ad8b16160c2c885970f5905660aa847281e703cc0ac4a658b52258a249c37f092529660608a6481e30e6407845fd8a9a17f23f6c5bd15510bde02f82f684a3020c128478f890a1fb22c6ce470b190dee23b837a834312ec3c7406d83422962017c02f00d905ee23c817a954b05ac5524acf82ca2a9a52dc07514b5090e28d8242833711fc0cd48d38506234a566c04f1c1515fe2c4857e8e2f1c5c6c747c394de0c743e14acb958a14523b3c51d0ecd17f6199851d0bf90f3e28e83ce8f4b078c15c46378f4a0c6c352863706b12b26702843e958f0c8434b8ac588161a9227ac4b10a1a13d230cc321080603ec30c46f18a960b7413586f08bcb134c2f28abc843f3574612821f1ae12b0e518855114652b064a1838901751f4629f853904ae157a33cc4350cf11c2e02887d08447088c3858bec957f014421a8dfb02352af613a828e85230a4405b4abb8a361bba55cc1fb07eb09640f2436f86de0fd429347d78a861f5a55bcd151a3e0a9c6534a7988a2288a3b7c10f086a1dba145c27505150f3e1998a78862f0f3c18b4ab597920e6c5e34ab38c22337233cc0510cf20d22111c0850e16328c1118cb68077021410f8920807300bc01c803b17152ac600a8025022d2abe0288698955b145c3774aab819a027a17bc0d105ed0f361e683188efb081c3be464781d6191a554c5470d252a9e0738158954b0334024809a87e303e4162813d07e215ea376c9bf07ca275a065c6ed019525be28c82028f3b00a4108821704ae14123b3c96f0ece05fc19c879c95470c842684aa1867a049254fc2db147e013c7064a9d9afe356c1678d0695370b840e180dc85530b6c13d8a3f05520c0a54cc3c3077e0c2c7094a95804e005c08a4a938b960c0a548c3ef1bb52a3e5478c3f199604ec5bb4a8f951e2d9409c8c70951f04dc09a8bb494af37bc24e49c38b12165c15e46f98b3a1be24b2c0ed08c216bc15e42d9898212ec290422983de0c0a0afc27503620b64103822902be0a3a276c54b09d905d61718174923f0e0c18447f38b2a161c15d47e985b6383218bc307062d032e06589c28e470d8c2af83db0a7d0c361be854501ad02ae1fc80ab0e4509461ed825106191f5e25d84ec8f97151c12447c99c260e3c23d846e8d4f04e435341ed83f207b428047ad835208623c6c47f08711e1e0638a3481e30f1c183837681df03bc078430d80be034c05d42d1861a0b420ccc079033106d60da88ee89f3128c223449789f2125a3a6c2951c1a013c08b473f98a6317c10e8c64894f129c101472d817e2fda385c70b044208745f7470b97d6087c65246db8afa214a305c60b18b62f841118c4a8c170d143c68be3018a295a2bec57d0e7e21da2f0c1110bc1177e2ef828e8bd7078c10045e185c6121c3bd44658a92))))) (q (q (q (ReplayFast.packedGroup 6 0x154450446058f5a02b43bc8604898b165418944c38b2a130c26287598fea0a5a129c45f0ef2094c3ac80ad06c619f466788451272048c4dd46c9907224bc09189b48c0b3654663855114122194091895e8b5312a420344e790aa100c302886084a71d64056877904860d8c2d486950f7e139c66386c904a614442878a0284a7369c129855114051b2620181230d911efe1b187c70f7e14442ab8da68b531de41b182430eb202b416d8509019a203c27385a904a6281a2d4c243080616a4364c60512b516a620185090486048c2d48a97199e16e42a886c91451139e2738854901f03343bc8759015a214c3e389eb0246218a3e3c3630aae333a3e1c3e50f85094e12986b70c561f1c446886b0efa22023e3c0fb0d9d1b26259831f198a2a1413887c689cf100c30284e7101e2174364882a90c7251448e88a300c61b26364877c8d9f0c7c367867e893b207c24e4019917627bc00c89748f77245419cc7bb0671217e14a8297009e37723ddca3308b2288228ac81f07f9103618f87bb0a290ce6206833914651c2e028870b004e045a419cdef01b11fde0918cce8f5b1bbc2d7827b147e0b6c0f5880286730ce4510413182620a6a3a5c6cf0c95033616d826b05c2070c06687748673113c22a8759015a090c3d6824f0e96251c4db833913e6274418e8cc48e971eb41218455049e113c3bc87f70e962c1c1b18d8b095212b42038d850a9e15ac1358d688f5b113c22a8759015a1eb44a38339198d1eb61218779089e0b6c3d685bb0b16277c14b81af01ee20cc2018a0a9067108c3528633145602dc51747ad8ef20d8c2408243089e11543ac80ad095a128c50585090f5a20cc44181231082217c2488862910724d44ac849112b920ce6678ccb0ad632fa3d6c1f513be165c3d647f7944a276450289c10a1e18de1f286368f5b0194237878f90ce225c4c4862114291d6616d8a3f0fd209ec2d7838f0dde03943fc440d9352267422c840c8e9b03ec285c50b15651036441899d048620cc4c689a10a2211544c9831f01f610a435286330e321de44d2417f82fe1c3420644e780c621720a9c153005512e625c851309cd1b9e2df86e6865b17342e589ae864f0c9c14b401b8396006a0ecc1d908ca0cb438143278b2e1fda15ac51d05690bae2f0832680370bac2f0801a803b16f400e46bd88221e3a31ac42d0eb10e3e13d874c8077097c01d42099c5a2982031c5a500c5076e2898ab6826301443ba40ad8d7a04c413f81da81370b84089826b041202b404d81a312750bae2f08634819b01240218ad303f5026e13582e103860b8c08980ad15a6033404d420983860bac0d180ad92f2070c0fd804100e6082405687ac84cb22ac1c7811f123d07f613281fc908f0c7c18e88469277070c54c8208913f0c7c49d47c78b422abc3e3869885c70b8c44f42c384f616cc0f182bf0b4204ac1618704909f0ff41dd47f784fa1fd455087108f7312bc2ca87f709a50ce64f48123109d06ce16d8597082610440d941d3838e070613582028037044400d8a7503a6070215ac59504fa09fc19c87b8846708cc15a49b1802a06e44d84469896a11a219bc065023e0a5a193c11105c62b6414b8337064e1c42565cacd039206ec5654acd85c600fc14d810d0e212b2e17181750e220a5a295c0ad03190a6613e829884ef09dc2954245848a0902560c0ff0e6107060e086fc841b15341064ab7897228ea55ac32f04fa1fd2137c26f178a0d445e748af915e363a54cc04104052a2608c8be48fcf09d43f3415988ee0562537c0ad03c22042390c31b13b913762ce84dd0e41297e3f980ee94a30c4c3864a4581d2045a51dc33b09cd28de2298a2293ab120c6ff4967840e051c67d46df83c61b7a25fc1cd037a00aa25ec2f105710cb625e84bf0fe9098e1968262913716742de84bb11351c862158598848b1c84122469b8d36003a4a1ce011135247e32983d9115506ae0d5853c923308d452f86529157103c23c88a982b2039c239480390060afa453c6fd0b31205e2cf85bf081e1662404c0430871200e13d812f01ca0a5a3fac1130fe91d9620787648feb042c01547658b3e16fc3b2830e8fd7234c47147e7880603fc2ef42638e1a098a2acc4170ab11f86708818c8fa709ac52286488f9b154c2aa80ba8a57081c29547278b3e2752308cccf0ace332a07ac0f5154200aa1cecbf1194e088465c439b81c6150208dc611023604e41ccc39d0e4e0e6c1cc8c1a8e4f360c1cf8c1e8237046c3938399073e2d5a1cecc211b2e0e746c247c18cca05da142c285068d034e0ff80d303f91ebe0ff81fd008e034e06980728f332a24101478b8f82003a14ccab105311dce136836c819f033c04f400f801e29ba20dc00f0835098e00782628edf003c5664767801e205a238c00f08e11d7e0078ac08eb3003c3b74647801e191a2acc00f0ab11d560078e5885a3003c1684753801e28da372c00f0dc905fe007817e86db003c1b6474f801e1d9a1d9c00f07651ce600789428e3b003c48c419b801e066a388c00f115118d6007863487e7003c1f9470d801e229a1f4c00f07d11c1600787e68673003c19c414b801e052a1b2c00f06c90dce00783728177003c05d43ed801e0fb2015c00f00551bf60078dc48d931b2436246f5864220da375c1b10bc91ba62a686928dc313044b342d585be) (q (ReplayFast.packedGroup 6 0x2f5201ac2cd0c2e17a411e806b000e00d2082c5470c9100de318803105b60a1c136826b04d2078451f82990262277c14d81910fae09fc48d8775005a012419881e508b6007425682f905da055408280bb078a0f9c45a89b3108a05341ce86c9006e35ec153893112661d3443c414d94b6053409c87870e5a28d21f3c0c70e2e0f9c45d8b8d029a228c27e86d317790f9e063806b1146193a198c77908bd078622f81e1032207d40f38a73037607240e5826904d609b431880310b7a0b6c2d087790b761ed42c5801d052e093c08b80e705fe12a425685cf017609bc48d88451366046c298833109e6053648e83e7073e2dfc5d18b95029a2ef2198c26f066213ce4e589b30f1e34f42798d948f1f367c6c4839f18450cc6137813906620f6c3bbc11b13650cc619889ca83c307d4377845e81af078406b80bb103e2a4a3aac779112d1c76127871d0611035e3e681e101ae1cce1c380ba8e3f1bbc3bc83ca87370fe41eb875501660e6a36ec7230a751b4e44f893c806b00d41518bf284af095c108453d8a7614f404180e28d2b39f414d45718b76162c4ef405180a22912247cdd10da5107641f8839106e1ef441d435393be09f444b42c78f4e1e443bb87330e3e123c3cd423d8ae20b1c30b85e9000e303c1a98c12806f345460482211a6900c6018803708be0b6c2dd87b50b1606240228294806f00c416d823c8063117c018845b006e0b6c2dd85890b160a5414b81c9022e039c20e40c7818e2e5a018c2db0062116c4ef80370536165c006841d8952128c237878f13f100c616d81f50396070c22d83030392062404c83370376085c01b8631050e168422f84ad04a61de42dc854f111a0e5c3dd8867151e00c420e465587862c8a327c2c70ae2199c5b686dd16f500de01b845e8c630b6c056827b10bd187613789ce8bbb0b6c13d85b310050f8631884f684a7116c0c484a90132163451340c79a960d4c6a3403785b600dc2dd858b052e39f43bc80c7048619f416d8253006e1a542dd858b052a072414b8eb503761bbc0c883630f6a211405681170312067407383cb04d2079c1f08139193e32f465a82ff029a33621f0c4ad07c114963f28b9887c30b6c2dd858b052a06742c2819714b6168417f84a90946041411d80bb0a9e0f141cb83e707c224721f3cb4b16a22d1c0a68b4c879708041fa8302806f0b6c01b823d83ee0a6c0218774806f00dc066c4ad08b500de3bc8243018e094c16d8037019a21143d6813b0272064405683cb05360a6422d8775112e0624016826903de00142d0828705fe12a411d80bb0a9e0f141cb823d196632b427e8cd487971eb405682430ef20b6c0fa81c906061f840c48c3b0b72223201bc7790486031c1b1825305b616e422d80cd0312211401b80dd05360a640568191116a223444b8217009209a40f7819713be164416d829b0b420a1c25484a305fe003405d823b020a247c52d83c50a9e0e5c1e583e1818617741f343cb972208845d34037819a0b6c0c485b904861de42d081f5039206741818e670132223425483370f5a04cc5138a8f11060f1c2a780c30c9e19541cb8e750c3a00dc1f383cb16d1031e12182db08b6062406385bb0b160a5414b81c9008a045c0138349063312b4137c26f07c10c1e5e68bd117020c1c1e640c788b612b4063410397462f2c2928bc6818f116c0c4810312fa116c129810315620c642dc82db0312090c3bc8287111a2a7c02780ad112e07bc063866b059a0b2445788a3117704e44558cda9147293c5b940c785b6094c3bc845b02062ac412181890b72223454f804f112e07bc13480ad032e0044024802d019a085c14388bb0946003405d810514b60f14451806b00d2395a035c2cd0c2e17a40358007018e30aa451ca5b123a228c48fcb49169613f45a8491d9aca2e145cd814d178522ee16d877908b6040c5588243031216e44468a9f009e225c457c26905f122ae1a98ce29147030c72b489795720c0a446c0cd05b6168404c81170eea09fc0758e0103ea1664273c58d0605040e22d8253019a0b6c0c482430b420a1c14b8e0d0536164413f80ad03ea07240fb819d060602642548155144e153c1cb8031020619ac1668a8f083b220c1e380c30c9e39d401b8b60806300c42f4861710c60b32081c65105b6033414d81f5033a07dc70680ad078e040a18cc45b095a116c16d825310ba090c1a48027022e0a6c0fa84a3071e02b412780cd061605543ce8305031202641cb8231050e0c6420e43c789ce220a18cce8b0cd600c41668883151e030c273864f0d1a39d401b8b63078e0c6201bc137006e2a0c5b5431996c62d9c18c8b5a89cf223409b8b6d14b22dba20ec45b04a60334121824f05b6062442e83490616009c08b829b03ea0c0c1c780ad0f3a02641188779050e194427385e90c2e0b34547886311060d8c20e48638276225a42ec05100a60a6a273c0cd05b6388c121818904621de41a4802706160e3c08b80ad053607d4018836310c6040c441841d911a04dc551841c8207090c27388528063040c42e8031112f04e461d488d96ba29645af4883968a04dc5f248819aca35e452c8b5890d71f84181486397ba2f5c2928ba690bb040c003803117c92156022807302260a6a415c8af1b25203e23f807d03663ad421c47c7886a0c9e19583268c0b1de41b186048f7f) (ReplayFast.packedGroup 6 0x16f404788e50ca906de3bc8a22836701f404180a90166213a0cac2db06a504c601882db026228fc13d85b51446112c377885f0ff104c60988a23006216b42dd82db03ea21aa098ca230062112c16d829b0eea004414c8755022709a41368def0175042e33e8da681af14841e540cd89421d02061c435130d026e3898c8480d7009c1a44031806201ac16d809b030e116a04dc5e10f8e2b62035c031030e00c403582db08b60b04243811115b2026c171801b052e29541d48591019a101c0c286c30f8205ec0fa849d060501ae018818708c1014e2f08111064d00d62438489049d00c601882db006a034442a403580620b6c08580c3021600d401881cb0376014c0c8888b0fd200742a281e080a7014c16d8031021606ec066806b0402217406b803504a6131c08983cb14de0dd429f82f91525044e01385bd05b6168413d81d905a1033642e80830616094a035c1cb019a00c401a80530216079c134826d022602b40c882db03762174129832b00d6032c01389cf045a0e6c21a882b17a6218c434406b85b61c940354113821600c421a87e88217014c066803500620b6c0858a3f13be0a6c10181ff0322165c13e89cf022609a4136825303ca06dc1c3838107f209ba085c053006a16f401882db0b4207240dd8195040207041e587e904f604c4085808301c606cc2cc81d985660c0a098c1d900fa02a4059813107f209bc3d841d98fd2042c16d81b304a6038c18941c180a606540dd81c9006a033401882db0bd606440d98253036e0e1c1c082570c3906de2608312832b00d40ca82db006206ec0e4808304a60e1c029838104da0fe413780cd139d06560f381bb039200d401882db032a06440d98253098e0c4a0cac2db0fd21774085812f04f60afc2bf85870bde0c4c12941318a8a04c206bc1c303810336029803500620b6c2b885bb013607240dd85890b0e189c38f81b704a5014e01a803100a6035c066414d89f607ea066c2d90b7a0b6c230843508620074203818905361fa4170820b111629740dd81f50ea60c0c40f80cc81af014c01882db032a030e21a829a81830f944244053806a00c40ec82d900a61f5c29082db13be09f414d8113147e0644129858b0b2e16f42308433080e030418985310a0d03060c481ef01ad014e01a81d905b2072c12a852105b600c40dd81c90322094c01381b309e202b40fa81eb038600d42de828708c212b423f84070312203c0a682ed0cee1f3455383130a6a296c4e78717047a031c151805316aa2f4406081810792030c00441d9806a00c416d8195147e277c14d81910b2e165413e811304a61d540dbc26904da1ccc189419580620b6c0fa87ad060611543f0409b85b616ec2c5806b886a0a5a01ac03105b6026c0db847f006a28fc4ef829b0286164413e8113080e094c035832b156a153a035c03504ba07ec13483231de606dc04d8035147e050c16d80310536044c4ef827d04a6097403581ff1d6a115418282170b2a162c056841f050e141c29084cd03b2065438b867d1366362c612839f1b410cde1c280ba832b06544e74323806a00c44ef82db01360a6c0898597147e050c13e84c504a5097601881b7006a115416d8a3f00d60974181825905f109760f7861c847b336c4558b7280a722ec11e4035806200d404d81b700a60972166c1e30bb9097623f82db086a1fa414b81430b221c443e38407065e153a01ac1b70062115401a861d00d712b40db4035806206dc16d809b08fe053475a81cb08fe115416d84ad04ba02b40a6842d0526044c2d082870a4206ec0c881eb03ea094c2618303094637e42c68a270626125c2a7837f159e296c4e78717006a2f44060806b175503065aa8bdd175a22045bb83d10182214212ec1cb04ab14840f585dc836f0b6c018825d13be09f414d8113013628fc0a182530b2206dc55a843706561ffa0dbc2db006209744ef827d0536044c04d8a3f0286094c10b85950b22165c05685a1050e1184219857104aa173c1668eb50eaa07bc4df80c7006a2e3427e82ff177d06560638035171a2d540ca8039036e18a431686170c360b241518cdb16ee0e7c19142cd859a0fda01ac0c7117600d212ec09b00620b6c2d08461039607240dd825d03ea16ec37785890b0a162c2c38191052e094c21985cf0a9e26fc21a826f059b0e9c189425d88c20b6c18187ad0fc1026e04d803084ab181419c42538e221d620f0c43706560fec3fa414d95ae10e2098c485078100de23f8df080630b6c2d080310b7a00dc09889df0536162c2ca8043148904c65458036819b0ffc3728540806f00dc01882db0662033451f82990262080c3aa87d70a41033606681cb006207240dd81c303c2053401b83310c6216f416d85a1050e117c22d87ad0e3e007418183f50b72028412982f904aa097442287770a66291454782a7172e2eac5d883c70ca219ac16482a315450a9e431813598da04d4663425787ee06241fc41e1849e0d2418585450a0a131c12b853e829b0cc406685a1006e117c0e181c905b60c0c129803108b6007405081bb0e3e16e425185bd0f5a0fd40e58631032e1c5c06382f904aa053419b88bb14b62d545e88bab018207842998a45078e2a3c32685db079201dc35d8c9683c31c5c45d80c702362f1437d86d2829b1c5c14382cd0cd6194412a825d006a2eac440806b8ad6))) (q (ReplayFast.packedGroup 6 0x1c0c480170526217c03482f1017603ac052837b00020fb44ed81cb0116070c75a81af089a0b3406383bb062a01c2063c36b15861a0451983e1145902960038017004e022c0e581c30a9e000422682cd06c6029473385a8814b005c0e580ad05b6001c013829310be01a4000838f028a007c17883ed014902b60288006814b07d40f9836880d30c0c0f382b8804f001c0c382db000e005c01381f306060be475b80510396000422c81c9022e1684052808b1c0201a2045c007002e070c02881cb0002116400ec01d11a221a4226808a814b0b6c0038017004e07cc18181890322207c37281f703d21402045ca0d13ca28b44fd8619113101a622685b701d1009e003801700a2072c000802705b60c0c0e4811701ce0be412c82010a3e146428480eb035e062422684a3095216dc237888d003a01a2013c01703ea072400380510396022c000844d08b216dc08b80270b4212b41b4834b003a38041b18ac30bee03a2045c0170392001c02881170002064402881cb03ea11640f38269035e062425184ad095202ec53b83690a020c542a98071946627ec50b8643145901462298000802f001c00085a113be16442c5859508a6061c5228071002e0b6c06e800112de0652024c9fb142e258c44c81931315005e16d80dd000e073c00085a113be16542cb84530b1616440c38a4500e2005c0248051056a0bcc07b800d094612b4254846f0476073c003818904d202ec00083690a32022c1b183df06d62b0c51980a50d961a8c4fd875b0845029640c876d0a4d022e056801d01160f7c1b58a1713ca28b44fd88991316051c0a7408b8a62279408d8868802f1134000400780020b6c00b8007052d01a650b89e5145a1ef44fd4067898e14f46f4855e802f000400b805d93b6288a01ac381061100c60068074802f00d40348111002e070c0a181bb02ea019c01880f703960b6c000845d0a3e0bcc1e583030b12161c2d1835f103e0c4c1ae836b00ba141450e8a01130628844f889551196100c259827680ef154451440758f0211ba034c03105b621aa033c001091a288a029c389014900c600b81f5000200c4175803508ba16ec2c2848d03220d9413481f301ee072c0e185a10562000403380530a9d019e16a805d93e2287450f850b13ad015e19b873880a70c941f48368806300d452b801703ea0b6c0dd81c9032200c4129803508ba16ec2c38001091a1c1407380eb039607cc1168def1ba6015c1b480530d61015e6e9822d01b6014e17787c908ea216c4f88a0f112218844c1403594f20002018c0170392009c08b8001005f115c511401793be0004003c58b05e6288a000c0011516000416d86948003035c0c3801701ae0b043f48a3f0002118c37781f505b605ac2734001802e2a6c00b8a3d002e1fa407b80310b6a035c160827b153e28fc14e85a1050e1a64003807f010201f404180a901660ff41dd84630dde1de415481eb02de289c2a78523000200bc3c887a30f42142c3cb402f8e2e031c16486690cce1a3472486091aca03c46b0401b8a8a1b72003c017153e09ec01885b501ae0b042d086990fd203dc51f829d02ba0a1c56582c3060a1a2c35a84c7033a0d8c23186ef055214240fa81eb05e20afc001818502de059451381211046110c39c854f078a0e5c003867d139a365416486670c2e39242f48035005e30ba003c363050e014c1648d6b1a7a006c034813d00ce36540038baf17420c5c5d9400780ae017400380c50bc601dc68040698c261ae435087b91422381c4f8401b8036019e34786891aa9014e334866b0c2e1a3473a85e90036014c0338007800e30b461483cd1801014e0298067860e040a029c07500b2019c034808b185a30040be8e56806b14943048ba880370ddc000401781ae061c01880d7002e164416d82970222118c37b829502d607d42734019810601f437f811b0f21005e0c8801701ae0b6c56581c304d600a417181c0802f005c12180d7002e006c231401781ae0b6c00b8297022200c402980d705b6005c14b810d0222041c14a8019028600c42d080350b5a0c0c34c818502de05ac28a837106ca105c35a85990776131c2a740358b4214842ac8aca802f00c409880530a1204c413e827f0b2a162c13885970032050c06b803105b616845658017038206bc14984630ef20c0c066820903b20c5401a824f0e3a0dc41db81770282078450c88c7143626042a8846883c3135c35b862b119628844c1877d143d0766181881f002e16542c585970f6e111c235849b08fa0dfc04e41c18eaa118a098c031007f112c51140198286006401f803103ea014e37b8462807f035c01882db090e044456c829710ba014c1a3830b04d209b413f82330e721f0200cc0d7007e162c16d803102860b8c566829b08c616ec13682690ef2142413e891b0b2a165c07b84a10176111c1ec83dd0a820c4c18a89bf143a28843d586cf0031035e06b80310b6a04c40e082db08920e3c20c84f883830b6c018827b0892217a06bc1c1038604c401882db019a035c14b85970b1613e206bc13103b2050c0e0804f05b60334018844f039606ec32380d70b6213e20ecc1d9006204c416d82970b16165c16d80cd09f107660e081f50262072c0278031089e112408b802706920c644e741c185b60a6c4ef81310b16165c01884a109f1023e2e185bf0b82) (q (ReplayFast.packedGroup 6 0x2aac4ed83f7011e1de437784cd01da1dcc0f581f101de0554061811a81df04bc70080ee81c7112c11485af050e1de400382eb0996019411489db0a5637bc06c877302962384181409d813a16f451185af0506112c37789db0ef2043c24289ab0a8a1ba407182fd0a8a0a1c284852b002e253c1de812502870c544df8a1f05522802087c09d144616bc141844b050e1bbc4ed8779000e133408782e705e20bfc0a182fd1bde06340a580d102ee1b640828205035e287c48680b70d6e19bc222898282ef0bc42af83f7000e0ffc01485c902ee0ef454a80c3071a0d0c4e481eb023726fc42d88bb02361dac45c4177830205dc21c41818b2610441a14177899a099452a812f02ab0fdc4df82d110b5050e23c806504aa047c0aa801301cd01d623c807500c9043e22586ef0ef2056c08781df03de2a4c6f782e30051043e22580ec813b288c2d7828308961bbc28489db000e133416f848705aa06143f6822905e202ec0c081cb013a25042168177010a24344eb88cb0dda26fc18e81b1074901a64df885b047a22ec034409d889608a424385af0b3e29d40878109013a0ab40a141cb94aa0ec455f87c083030a1c1ff82e70b7a167c00384cd081e00c43b2818103960c542fd805f02820ab42cc84af05df1344176c6b70cde2434477898284530b7c377822901d90bae54a86bc8053157c0d5838d0052131c00b4113822608ba172c11315250b8e0c082b9129e03aa170c26d05831f34283405380a61dcc16040ed90b21dfa03ac593139203b403a42db8d7a2a846f4415f91a228cc44c891702be262a111c413085610b416d41538ed604e41114107881e062c08380750656054a16dc00f012a1f02168ca8f10c60f943b588b6833b01cc0ce42cd8a8a02bc1be83eb06c106a60978189035202ea0f2c26905f607bc3f9801683530bc439b40e38b7a164c07582b4813b06144ed8073089616bc14386fd000e1fb40ea82d503f602743b98a750212038c015838703c9027633c8a550139017e02f81fa833f16f414081dd033e06a448142c389621baa160c2df030a0c0c178875e853720d44c789a7132a076414d890884f319fc13c8062856b16bc2cd82b18b26165c3f5418181da0952083c235081e11e40c5810900560dfc083817b08e606041ea83ba85531c6435f86410d6e18942d283590ace13d204cc235021e04240718098850726b443f89ad000e0a0c4cf8459155a20d44d3829b11e60764484429b81fa263c4cb831f08060a66322864a850726b44cf8455132906ee14180e50375057e0d8815e852f12c42f24295916a06c4479425588f207f620780748377078c380419d83be07ea069c40d12da1f9c44240438f5e07fc06980430f19015e3af8057076505f60ef81fc8193024c0c840b5835e06e40e281bb09ad00de4878036812f07e40fb8096806f078c2d98254801315340f187d303ee13c4135829d0b3e11840ce803702b638f47338eb3016a16042f985d90baa29fc06485ed001205f42fa4131866a1f34098416b82d6073a149c0810db50a1e012828103ba238a13fc4b30bc909f634e8772818f1514063427b98c631c42b58c74830312241db876882f305e464881811a0905e60bc817d199909de2c2856882bf057c27b426587521eca12ec321084d095e13587cb03f5011e423804684ab1e94425812e84a7114c05342438a3229c2053c26b02b60624053879903f5029e13580a700e6041411f8015121d05fe2de817e80af008c02b42339c7a209a07ac6bd01e9082e2de853880b7016c35941e5821218d20f0c007061d07662888490839f07ac56941cb815e11c20aec15d100d07263398719145d070e21c80550d3507060c482ec83770c5400740d7881e114c0a480d702dd06762cf85bd0a8e00da0cac321063a26e20bfca8d0fae226c0bf4031881e00c411a417f86820cbc0bf419387260f7a032c40f08f2019440b4191890e004c08787c082eb16cc28986de82df052411a41698b6a2aa409582e482b3068c48782ba813b0b7c04e414f85be1b9a0a6c26b1ccd052654a826480cb019403a414587ae0d820a1c5bd07290286050801302a904c62608506824311fc49441179182021c4e941118aca0892086c9db08b5041e20d837f029220a40b483d50c01040e054807281e322a43d4811f08dd035e06b8a5502b103ae0ee81df002d026604c802a81cf164c263834708710306060883c8133106c04c40dd8e422712063c69d07061f42038ca0d10d2048c4b1404981ae2b42023c8390dea20fa013c4350e1500760238072800f01c4003898f003a012412180c7000e115422789a3134e009c4ca8491132d036e4d1831f1329019e0718067010214f206bc393148e246204ec6650139031e00380c6819b113c4d64035898e1e7401a406786c6038c29b852f0162019a063c779135902b63df8a0a814b155c4fc409987160c4a045c14d040501c600e8459009101a609b8b6080a316f424f4049800e26b2013c9a70a1a268a00ec007133d005e10886dc800f0b6c00381890002168400b820b05c21fa414d8297032207242c8858b00a21c440c382f301320074034832509260fbc1dd8379004e0b9c024886880d3153c25485ce803b005c17082db000e0a5c0c380010b160bcc10580510039009e0c4836d0605005e003818705b6009c056838f003e) (ReplayFast.packedGroup 6 0x19d4351862302c60aac447405b8092001c02d891700ce245c46881b11466057c4c58abd0cba10ec2b7822480b70124003891700b6019e43480f91131016e00382830006012448b88d100ce27ec02d85b303c613043ef81b1139e0c7c368871b095625aa02dc007099a1a0402d4067800e245c46881b10b7a019c2d981e3098213a4138828f0cba18cc03485090a0501a62de85b303c6130427485970b3e234c2248287000e135c18a878d152a1dbc30a82e103f5019e2298007099a032c02dc91711a206c44c58297146101260018283030e16bc001844f050e0a0c22a89db0ef2166c00384cd0092086c16e826b02b6062425484a3095a21341b1890f00a6053412280ef02a204642be84cd049e0d8c02b80a50cfa0c7c6328c7f18fa016c61c405798d215cc645404980060a0c22a80070afa11543778509089e276c3bc800700ae012403389150d9e23ca033c04900ce01a406989bb0d9e282a034c1b1122a1b3c14a4067916a233c3ae88c2803716bc22782870dde1de42cd806f0035015e22a8007023216bc22782870dde14244ed87790b361334024805703ea246c037824f00ce033c5f2809100d2314c19088fc812306c411088fd0642317a037c4810a8a07940284057800e1de44ed844f0dde142422a80490232133400d824f00ae01a447e832115a901a603485750aee177a034c5e5077225ca02bc7790dde142403385af050e001c0d781b111fa0c841dc873f095e0ffc549805680cf22e41dc84b11199015e2d782870ef203ac00b82f101d9006e2cd848100360142024c8bf120a06c44bb85e5096227da00dc44f0b9a16bc14389db000e0b340d48189002602ec0ea819c8007288c024828300d2006c001829d0ef2276c377810d02b60d8c0c2850905e2014c0338007013602740dc81c500ad019e4f887d508521a94319867314410126511806900360a0c00184cd0b361de44ed86ef0092153c0a780668093000c00d828300d20b7c3bc89db0dde122402480f7021a16bc2cd8007099a0a7448689f1051203f408082cb0c2e17a4037827d03de07d40fc85d30b9e250c3e08095075a0edc17f87f305762254528406f800e243424486ef0a1206143bc836313b6166c26682df06060bc47118e67102a02ec4a1869d0f822934048831f0cfa25a4420806f040e2ea2048c71b0d7e198c06f885680931424003804880d30a0c001801b012201a4511800713b61bbc086815b0a120bc46f780bb0296034412b81af0afa02ba034c1b71446001c4ed86ef0a1201a2048c01b00060a0c51180070ef2276c377850906c6014c034c57d009327c402484290d4a18cc0e4405385ba09ac0ad814d0a9a1a4c72180910cf50126034831f096612c44e3401b80920a0c00d80b508fa014a05ac2830036000c51185bd053a166c3bc89db0dde0b5428480670a8e1b3408281af013a02be4f887d515a9019e2848007053a019c04ec50907ee13341278007121a27c404d82890faa03f411b81f50596030420e86870c2e0d6c1748d7481370fdc266824f121a27c414487d501fa03046954067921a27c43ea84290d4a18cc38d87191191006e51184cd0506012400d8779082a16d42cd819f0136000c4ed824f000e0464033857d18f1026e20a847b031e031c3f68267129e0ffc307408d81362d8200dc01b144501a648689f1063e25a414a85e4805302bc1be81450355006e14189db0ef2000c0038119099a14ac6f7855f01b2006c245824f0fda00a417282ff00ce15f401640678faa27c2016cc7d18ca15ac640401b85061de42958def0abe1bbc284859b009216f400185450a0a00b417f8a27093606340a5822b01a2006c3b38104803715142958def0abe001c08c81ab0756006c25784c900ce01540d784d3121a27c435f86c10cc619842be86028037151400d80eb06ea07ea016c28313b61de46f786ef0a12000c003829d02b6044c3b9852b1bde157c2828545072e036408c8523099a06340a580bd01a20f0c18a83490e8600540168211002e12bc2be8be50c1602342f8866b05960b24268873b13e10126001810d08b9000e1418007099a167c51187790dde16bc2258509050e027402482e7121e000c0348479081e09540a08233029e153c135800d02ce08fc17680b480d30a0c511877913b6000c1fb80490896126404e836305e201a40c280bb0326121c16f85af050e243c3778007099a0bfc73387270a9e032400780f702122a940b588e3047e09c40d78a1f121a1c2405b406985060124511844b013a1334001877906c616bc143890f05e21bbc28489db0b3e0bfc6f7818d0296399c06880ef00d22a0411f81cf056a0afc2ff8143087101a61b182ff1cce0fdc2cf854f144e10c421980688007288c225809d0b5e0a1c3bc859f099a1214001840f020e030e1198254800712141418a230b5e112c143809d00920bc44ed877901860b7c0c28223017606140c5807306c60a1c487859f099a0bfc733862f01de078402f82ad0b32380416d800310b6054c46540c3813a0a0c51187790092112c2d7828713b613340ab808f800e0bac1b182f10b3e0bfc6f780d90296399c70983bb01de0cf421586790e1a03d2024c2831446112c114809d13b6001c26680e3011e11e42078149009205ba047ca230506133404e80e30896167c2d7828702b6085c1148def1646)))) (q (q (ReplayFast.packedGroup 6 0x19f44dd89bd136625b4442836f1399006e114845b0dde14243bc80030036038c6f78a5701b205ec4df8717062a01fe50e8a2111421eac12d406581da08a422d85af050e1de46f7801b0d5e038c0328b228037077c3bc82290dde07bc6f7855f01b22a4c0f5815b0742000c29d8595129e25941de801b10b601a648680f91121006e6358c5d188a0b3c0944003803602c400180830b7a02cc03f8561024e399a001c0690036000c55d878880d301a403fc01b000613fc54680b301621572034c007003601fc00180810de22aec034808d0bae061c546808100fe012a044cabb144501a600d80031576007c00880c70036000c04086f1157602bc0018abb08be006c05980a70b2e000c55d8461002202a403980b10d06167423f878d00d20ab405f40698006006c0598a8d0162158405486831576022403482b8814f006c0018abb003e004405380c7822a061c51140a780062aec00d80810de2029c057c0b71445029e0018abb08be006c05980a70b12000c55d8461002202a403980b10d06167423f878d015e0acc05fca2709ca017a057c003003602cc54680b10ac202a43418abb0112007c342806980d22b0c6e0406981021bc427181ef00d1029e001801b01662a34058856115760224053851d1446114c0c384cf15863232053c01b016202a40598683057a007c47180031576118422f8187002202a403980b101661a0c04086f1151a119425282c705fe01a40f584dd063101a603e80810e1e054c3a440038036000c3f7401b800e006a025cac306c6234444c898b1466259c50b40398b3a01a200dc04b0072113c3fe801b0096033401c401b809600e400d80a700b7016c06840a7809602bc01c405b838e0f3c2a587d30de207740ef82190b3a16f425d84ed03a2098a01cc01b009600e4053805b1359029e05381c7013614740df817d0191029e2a581c70fa6077c0ee826b0de217e423181c702fe0322025c01b018e012c22c80a7038e27f428e81bf02fa03244d640a7818e012c22c80a68097031c00d804b157602fc24180a5135902fe00d804b017e031c55d89ad01a3152c16e826b0de210840ad8189136204b4276890e817f031c025801b090202fc052c54b038e167437887d31d7a37c2025c04b018e006c0018a2d0006115437787790a1212a43f6836300a60292064c2190de1031e06480c7017d033e24c81928193031c001899a818f017400d826b0072071c37885f908c102f62aa86e080cf12ec03387d68037006c05e80bf957626b205ec01b0097000c4d1401b811a006c05e8035830e113c0ba84491016046405f889902d203045f2804b01422b0c1b18a17006a3122060c8d1010e279205fc18702ea112408c844f101605a40158ac306c6055c6248a17113200d60a3898a805712042a481870976226c16680eb006a00ac25f8281035a1dcc0fd82f70d0902f6046801b015f113c0534025822a0ef401280948037023400d80af016f114c0c380b593b6202c08c851d016a234444c89e5010e2f9474f80cf0e6a080a05ac3ef0a920ccc3b88dda815f006c4ed80a6815716f42a189d4814f000c516401b80362aec22f808d030e023400d809d15562aec4e788d1113227941f28087095a30aa04ecabb02ea152419d8793013a2b0c1b18217118a359a04ec54906761e4c25d87d7012a07341de819a8037000c488809d0006006c51680030dde1424052c9c5140e27d431b89dc803702340c38003013a023451680030ef2006c50389f5112626144308a291456100c296861e813b023400184551459026e0d0817111360ca425f409581d612f400b409189761b72046c05b144500ae01a802b097e0cfc3eb40858b5e112c14382b503aa1ecc3b0406f8b5e112c3b2828703aa089c0c8406989120e42033c79f002d016e0018abb143900e60018a1c80471b4426b4019890e053c083854e8007133400380030022007c04480190e1e1d5c3c4878500b6061c394811501f2008c16e826b05260f8c0d7827f0ff5008e03e80110102008403f8a6d0e9207546258c43068a0b3c17f8c508033008c22c8019000e2ab422a844f0535008e4cf80198b36000c05980b10152008c00f8011000e133414e877913b601cc02d8187089e115408a86830692133c2e280670ab600e402980ab003100e605880b30ab6133403e8be50022008c1a48089004201fc0ea803900d201bc33e86cf014901be5b480bf189231043538b6880d302243f887450f060b0c48a40678152004403980b1003e0204157839b0033023400c405b8fc6000a024c4a90fd9002643680f91025000e1418003030e012414180030012016a02bc14711dd002600389171132002407c8868801322640ad898b000e245c173826b05ba01a4519800913f6015c55e873d0cbe0c54190831f0c46273c0b180851472279202bc2dd04d6056c1738007122e262c44c8069001227ec08c82f1099a06bc02b854d0482019c0d1844d0fa5015e13580a707da090c561836300ad002651984b31316001c48b84cd08fe00240d781b9038a2af42f286fd0cba18cc1a683150872114c08a81bb01950026224815b04d601bc53882430012029a037c2dd158618f4106825280d3151c0348abd035e09241208085040a058c0b9844480d3195c32f866f0c4611140b18205010a1b62033c2490482021410284450ce2) (q (ReplayFast.packedGroup 6 0x4ac0ad80290016001c0c38449023216d42278003002e0c0c134877307b61b8401e880b006a313c3a7891711a201160d88a2c807b079c11687f30db900d6003818708920464227815b000600d440580318a4200c200bc1870312056c22480290016171c180801703be16d42268811017a001c0ad8029089e00d42904017800e04642da844f0b7a000c411844d07b61b84220819f14ce005c4f3857d05b200c60658c728053001c010815b151a00440ea801f089e061c0018449099e04545368c4e801700f42da844f02b606240c3800700060a7422481190016165c2c18595050203cc10585431526246c2a0844d0f9a009c29080cb1a82017c6bf400b800e061c224811902b600f42da844f0312148c001820f057638840f181df074202ec0058495004e2a4c11781ab005211340078aab006214840658a91008a014a013c1e3089e001c00181ef089a032c6398a9d02ba009a035c003126e0b14421405d80ba211400182c51271017602e800111e5017600388e70006249c162882c80ab069c4b0404d8cb21a84026404f8a3616ea026c28d0af21d1a025c2070a522582021c011020500ce5d98bb708ce2df200cc59d0031004e009806a804b1b5c06c40198a92371a007c3d70abd002600c8009011202dc0c385fd01a1002600c859d0012013c02e8abb08be003c0128a8b0085009600c859d0012013c02e800f08fe0624046400f80321674004804f1576000c02e847f014a003c10081ff04d205d40c3802500aa00ca012c47f0b3a013c3c684e50475003e00c800900ba2aec23f80a50b3a013c2898187013a012c0de81cd09b61384271800f023e009454a821700e9012e2898187157611fc2ce804f03f609a402680550496012a02ac4bb0a86005c3068a6a809b11fc2ce804f0f1a137c11d4009803200240f48055079e0134036818701a202d202ac1f103d21c1c0f180410842084c38384211576000c1b18ac3118a3572004c0191576002402a804d0c72046202ac0191576117c00c805d030e006402e847f014a0e8455d800903c6015403c81e70e0e0274025c149154e012a03cc019001201540ee8203039a1bf402e847f014a047c54a83a11576078c0ef809d00ea150c0484055952a017423f80a507422aec0f181eb013a047c02a8341085e137c26c802500eb03c402540558fae05bc02540098032002428e81d300aa02dc036cabb08b9015600c8009009b2aec51b400980322aec22f801900ba061c00c805d08fe02940f181dd1576000c0268009055a0acc02a8203039a1374007405588fe16740f587031556015426c8341114d015602a800e809b07bc0f3870700670d8c5618d948013006402e847f014a0e840f1812103be077455d800315260c0c0378009040607341df800f0e1a137403684ad056e20ac04a8723116619f410f400983d602441968363158601345dd8d711a4a087c6ae8009006501be0018c6c80bb2aec2304059989e29ec0eb403780060a7462b8c6b188a093462e401980b200dc00c805d00cb061c08c405d93b6000c0c3880b18d9016601b84530031014e6b78d230daa356a027c589056100de02e8018804f000c14e8d7f1ab631cc0708d068033014c0f18059004e00640c482ff102200dc73e8073046201ba01bc05905fe014c2d9828703c6009c0c4801909e207ec0278131006e071410d82f101760f1417e81870006117c25484a3095a2a1c10683d31522035c0ab8a5b00ca05e40cb8d550332386469c4065877a04bc52a819a809f0bfc0c4881103aa298c009804f00c901be0098065825e15fc3c6845e80bf341c1268d5a80b3006422f859f00a616cc0f18a5f0f49014e00c80030a42032c6c940318a42032c6bf8d6f1022080c6d18d9f177203141d083bf03060f2402c8d5b087a01e470c402788c2006600c818708aa006e08c80030afa31b200cc5af0ef21bbc2cd800308b6006c17382f100320ad40138727090e061405d808d00ea0d8c07782bf04e2017c135805303f606bc03281fd0062050418a806f035e287400187d9121901be48a8e85131101961fb8363019e019202fc6ef08b6121c0c2808d05be01bc02f407585be116c2a3806f05fe07ea013c0190036116c37785090b5e1de40018075004e0d8c042805307ee378403f408580360bfc00d8019004e3784042408d80e608c440440858b5e166c3bc845b00ea1bbc284800303f602142e485cd090a123c03f402788b6000c01387ed1bde03646f0843100c9009e22d85af05e20a1c3bc83ff004e0bfc6f081fa804f16bc143808503aa172400986dd0b2a238a00cc01b05e2116c37785af050e1de42cd82ad0d8e07c40f581ef004e1c9c2438185017602341b181590032014c11f816b01261e2a00cc159078a1c9c16f8487032e000c00c854f0932088c2cc84cb1c021af43328eb502f235ac4658261007624845298c04811b0b7c0c2845b0b5e0a1c00182d50a8e0fdc0468817013212bc18a8a1d08b6121c0fe814105ce1bbc28482ee811b116c24381cb00cb1c5c4df40279bde16bc2cd877900361bbc0f886c708b6009c032840f0185019606c801b0d8e1bbc0f885af0ef2009c143845b0a12000c0ab808f00fd009e001845b05fa0364400885b137e1c5c01386ed151d006e377801b03e203b200dc065003603b203fca1d00fe0c5433687170962) (ReplayFast.packedGroup 6 0x9cc491404f8fb6258a018c04f006102c62078062815f08d403140ab85be122402840a988da018a053c65300c5029618d80088127153424080928147361c6c1846719fd017602e872a813b0174142405180ba014204dc05d0411026602e8246812b0174074409380ba37c2045c05d0349021602e823a80d7262c48b8a2d11a201ac519408383620a42035c4b312c2197421d8275036201ac3e2407f80ba1d8c0f0407b87ca002203bc31f0011017658485a10052166c434404f8aa228aa018c077144900264e78779139626fc4e780091576273c22789bb108a1154003807a8013001c4c78031139e002404284a9137d00c64e289cf00ba26fc479829508aa0a4442280fd137100264c780090062151c4e64009800223cc4e787791396002449c804f138a017413982391169013e004805d139e1de40188543009e24d42d683630cfa01fa018c009139e1de429180310a1219f402e83630b7616b449c807f9376002442281330fed01ee4dc8691127100c602e85230012273c0008031138a23cc49c84b304e61f1445a854d136626fc227845513762b1c4dc4031939e1de402e851b010500264b6800111e601ec01889cf0b82152c377826b138a1424001800104ea13540d78293137e113c004407b80f62732018c9cf0b5e00c402789c48063273c000807b0dde14242e588f3139a25b401888b480f7273c3778509000600042e585c91356151c2a189c511e625b44d982950516065422a89be80f31aac091843e8077248401d807b1829018e003890b00f2254450b8063137a114422b87dd13fd01e6003890b142e018c4de800308ae11444bf89ed13fe1b8c42b4063942e001c42b802912160d3c03c89ff00fe27b420180fd13321de422d8a1300c619644b0897e80c7169435686c5087e018c0918a150016254203fc455141d01e642b844b00f22844003890b13da0c7c37987790d4a102c50940798b5a013a026c0fd009900ee490803b04423472035c1110095010e47d8875010e2272008c011111100a602d8029058a017c486844f0a3e146c02e804300d623b4475845503b223a2035c06b00520b1402f805b0a36244402184b100b600a4162805f0a3e2434227807905aa115402e850900fe0764482407f91fe022c439407980520b1402f890d08aa016c28f805d0a3614242278079120e240431b88f880f300a4162805f121a1154021805b0a3e017422784b100fe23fc47b80790a1501fe0ec807f11e901ae01482c500be243422a805b0086147c02e851b0a12113c48a8911121209e4482404380b600a4162805f0a2e244a014c0530086145c014800312a600a40218093013201ac02985090006113c22a80950a36145c4a589570c7e10344ae81b10092229204cc0530006145c49540958a2e2512035c0290126014c04a8a310a3201aa04ac0530a3e0172045c31f158a290a03fc31d14d21f3c03f4029808600a402980030a36256c029851f00ba113c001845501162532049c0530006025446e809311aa147c02f40958ef2017a049c00300a6243402f851b089e236c22a88d903b2235a041c363021500fe224803e80fb020c03e83990e2e1e42048ca651419023e1d783f6811707644a44089800e002203cc13b00f10216349802b8b7a00aa040c553061901fe287888680f314443e140758b5a0bca036c4ad0049019e08b888e805f114c017405f800e245a02dc05300b60b1400b885a80b7005c003890c80a7005c014c00312a9005e0148017101a014c0038029002e016c22a81190b7616ac22c886510a6017428780ff190d016e014881c80a721a4014c0070052014c227891680a700a422782c5008500f64058a888053001c014803d058a245a021c00312c500f60018963005300a400b800308b211543038001023200f4021887910fa21ec43780fd00a5010e0018607007a257c00184590052000400b8455023200f402e804300a7143c643404381f603e446b403d858a00a422c800112121154014845900020b1448284030246005c0148459000216ec2d182c5087e1ab4350861f10ed00a600b89ad08aa16ec2d180070052000c4964029858a21c447488eb0806187c0918ac8802f061c4d684ad030e113c0018133106a005c01488630e2a2d82014c44f08b211542dd8029002e061c2d180f700ba269c1378315132e265420184250d3e1aac21f81390a1e2f4a00bc4591cfa17ec22c8187089e000c09985bb08aa161c54584eb00ba005c41a80db026e31e201bc613027d00d608e82a4806309d40d884f7040e087435b825f0cde0b4c181402b8ef20d8c0a640298b5616c422f40278b3a02aa010c5a712c5007e21a88de802f3394671835119b5002e00385bd002e002400582f1030e112400f84bb0a86026c0ba805b0dba00ac1ba8066803f001c2de8017001216d40c4801f0982078c160401f802e001c2de8009030e11242278119000615f42268030802f002c71f801705ba0f8a00bc00b030e2a3400880071c7e0084178800303aa005c2e48545004e007c22c8804803f020c04085410022007c08a8a8d016602a41fc80e7099e09ea013c0b30abe090c021808a802f02cc04180810e5e06aa005c00b000e16f4004801f025e253c3d285ee801716d400589c309f1002e014800b000e061c22481190146005c2a185351526009c2be8036802f))) (q (ReplayFast.packedGroup 6 0x162421c80d505be09dc22b845507ee0e9c1ea802302ca016c0518033018e364a006c011090e0b7c22b8185001a023403989411cb900360088185003a1c9c004848705be115c22a8027005e003401b803500860fdc1fe83b5015602641d380b9103e085418181ef03ea070c0b280208087004422b8009004e02da01ec01108ae02da01ac0110012115c22a8034806f0044013801d0012115c22a803f011200d605981b301b201f2017cdd9016d003600480af001a029a013c01108aa115c0008018803b0044004848708ae000422a858f087206144be80268013004424382df08ae000422a800906e2061400e80278bce0066014885a8013004401f82df00321bbc099843508ae11543038185003a023c01380350606079c004802d805a2ec2004c01108ae00040148053103a00bc01b8009190a0a24697403799ca0a846d6403584b23b24253402f80a62dcc1508bbe804f004422a845700321bbc0c2801d011e00fc09988111d92009c14f8052804f009c016cd930012363a00cc01109be145c01f85b90b82121c16f84350ef610ac22b8001030a022400e8133005a2074017801904d607bc17f80d700c22092017c011007e170424382df086a1dec04484df0b7210ac22b800100fe0714106809c805b004401f82df0b82121c21a877b011204cc22b8185003a0004014802d1761006600c8896805b10d4153402b81fa013401b402797622e5c5b982a300a5008e05880c28043364468084671b19006604581fa8023288c4d6800b804621a400c80430096061c027800b002200b401382e7005628cc0038029031208bc04f802115860d8c0608c24805700b40118011030e013c003804b10d200a401a8962804f00b40118187009e001c4348029005600b4008800b030e013c003804b0046010c06680bf005e009c01e80a1023e2f9201ec0a7155600f2017ca33000e21a40148275036a01540a08207014e018c45e80bd096e2832015c0470cae19bc02b898a8023008c003891700861204011800b030e013c003804b10d200a4066801112c609cc015806b03b612e44fd8315158100ae066857b0cae28cc51884b50ba2100432e863b1586149c1b580a9062210140248a0c80231204011800b1466061c02780070096010c4348029019a0084561836318ea2c54008811908920222010c1e3019a2344023898b0cae081c337805502da0b9c0a08147112a018a005c0070046245c032800b0902061c02780070096008c02188690052033402280b50cba195c31986ab12c600ac04880211462130450684b7024627ec0ed8a2d019600bc52084d280430084506402b819a1204224805f018a033a010c021016a12dc4fd802b018a032201ac0cd006a15ea032c023000e245c032800b0892008c0c3804f12c621a403883f080cb012c0c38023009e2aac00380c10079017e014804513f6197c33184ee809f008c44c404b8096008c0c388988097001c01188690052013c011804b008603344c5865f0c46383c053814102c1012e0038023122e061c4348029019a0464025805f12c203344b88a7d0125017e32f8623019a2794049805f0175012e01188690086061c003811905ba00a40668a7d009e197c0328623017e058437c8141145a018c200804a809f001c02740658cbe188c02fce0f1315012e32f866304ba27ea024c44913f5011605a828c8087061c0e040358cbe188c0608162804f01244564019800e008c48b8023003209ac013826904be001c4348029006a0a7400c8269000e008c4348029100a0dcc3b9849507ba04cc0388610806b23444b1800b131628cc757803509fe011200cc0430892008c4fd801900462794066802310d2010c003844d00961aa43308029009f011c48b404b814a10a2021c019004e09b413580070046061c17f8805009e012c22980428097008c17f8027100a012c027c1e30b6624fc044404b8096001c01188690052061c0668133009e003405389171132196c4c5404f90d200a40388c368097008c22f4043813e21a401e89fb0086013c033401984d2008c40283f3030e009c13580191d3e17ec0f6825107750066003802310d200a4402830104d6009c3b98081019a179c00c806a8093021c4b8402b881201e2013c02b0046009c23f804b00be0124561405f804621a400380291b29012e1b180498b7a150c04240278056008c003886900520334024802701a501260118ac3146628c425a802d04d6001c011886900520334468804b1315011e0668961131500b6011805e8057008c5188007145a245c1358007004621a401480cd01062342011c007019a115422c80d1002e00a4284851b103a00ac13580d7004500ae00380d10052207422a80170a36142422c80cd0056008e430885300ee008a015c065000e0344014881d08aa005c28d84590ef2033406b80490056024c1b184ad049e2184023802c81af21840d8881480cb001c22a806481a3061c06840d3823231b2068c455000e046463680cd819a001c0c3857c819f02f405440cd88aa061c43480cd01f2115444c40cd800e2082065c1b111a1030e06180a8819302c4054400986ae0022063c3550011018e2378062818b0e0c03140c388f2018a05fc47700c502f620a8062817716fc03140b78e2e0022046c3670119011e2668046805f00bc00485090a2228ec51640b584ea) (q (ReplayFast.packedGroup 5 0x15400885090012002c00d80150062072435f8663003e1a5c056401f93c215444f1401b80ee0372007c001003a003c003801a802f179c04c40158002003c0058003162a362c04c824e800b007400780048027000400185e700160044003801f00ae02da006c001000e00440058003008207e40fb81f1007634f400680330002000c14e8c6300b22f92006c001008e15fc04d82b88003008400080150092002401f801705ae004c01280070019008600a8045005e00e200bc0010266002401340158266000600e8015000e003c000857d023231b402d802f00450006003800b002e000401082f5003e017c02581351761005e0008017095a00b2011c00f0012002c00380290086001401a840300ee0a6401e4021895a002c000800700be02da000c5fb0016001c000802900b600bc40e8035001e001403b81f71cfa0082000c5fb00010056007800900160cc2000c00b001e00040f981f90046013c6c04001895a002c020848300020e8c01b8ded1516014400a821700760132000c02b001601ec000402d801600b202fc0290095013e0028077009d0006000899080af0004036402580020092008c6ef0021015655d801080a72ab4008404f8002268a026c0011161012e00088348093114400840478b5e0042022c5ad0021010e0008996807b000441840398b76004201bc5cb0ea100ae000802b106900d6000882e803f007c33c80110b72136404a403381ca292c01f83bc8057001c0148d8e804f0004524401d8002267a00cc00111e1003e22a8010801711640084009889e0042002c9950003004400e8027001603f400c851f000a001c0008119005231cc004856f0ac615b46318c7518e209a4007400b8016216a00cc011004e002c00087b50a360014003857d0056006450e402b8016002450f40278002002c4f8401980ee1d2a002c0110032000c000818705be00744f8898304ea216c07e802b096e1cc40028a0100ea1e5403b8039143900660c3885b003200040c3802713e2007401a80fd009a1cc43098077006604f201ac27504e62492019c011003a01d401986e3140100ce492812312f5009e0088027030e146c50e402f8a360042013c05b002216ec2d68187140200040c389f1030e007401386e310b5009e0c389828033001c0c380188047004440d85ba804331e41448d28803b001c005890c80131de400840018022008422b80010052007421a800908aa01a463640218022115442d401d8022007400484551bc1007600884570002002422a8833001b006405b4009802200742438009001a16ec2c4843908ae000422a8e7d003200f200ec011001a00fc24380090b76) (ReplayFast.packedGroup 1 0x740018005000201340068012800b0014003804b01fa0062000c06f0001000e00080110006003c0048097002d002600e800100a6003c02e8363000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24236 : (runProg 6 (evenMask 217) (s24236,get4 s24236 0) p24236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h23 h35 h56 h64 h76 h79 h80 h84 h92 h93 h99 h108 h120 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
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
  have u63 := (R u64 (R u62 (R u56 Z3266 56) 62) 64)
  have u60 := (R u64 (R u62 (R u56 Z3275 56) 62) 64)
  have u48 := (R u64 (R u62 (R u56 Z3278 56) 62) 64)
  have u32 := (R u64 (R u62 (R u56 Z3279 56) 62) 64)
  have good : Claims4 f s24236 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4720 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R (R Z5801 u48 48) u63 63) u127 127),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z2083,(R (R Z6925 u35 35) u99 99),Z2083,Z2083⟩,Z3412⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4970 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z6144 u35 35) u99 99),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2388 126),Z7151,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3620⟩,⟨⟨Z460,Z5376,Z460,Z460⟩,⟨(R u80 Z1646 80),Z6524,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2662 u99 99),(R (R (R Z7355 u35 35) u92 92) u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,(R Z4007 u76 76)⟩,⟨⟨(R u7 Z723 7),(R (R Z5566 u48 48) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1903,(R (R Z6772 u35 35) u99 99),Z1903,Z1903⟩,⟨(R u121 Z2951 121),(R (R (R Z7741 u35 35) u92 92) u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4396 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4802 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,(R (R (R Z5849 u48 48) u63 63) u127 127),Z1082,Z1082⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6996 u92 92),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3454⟩,⟨⟨Z298,(R Z5209 u32 32),Z298,Z298⟩,⟨Z1347,Z6216,Z1347,Z1347⟩,⟨(R u108 Z2485 108),Z7202,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3708⟩,⟨⟨Z493,(R Z5427 u93 93),Z493,Z493⟩,⟨Z1729,Z6596,Z1729,Z1729⟩,⟨(R Z2713 u120 120),(R Z7525 u92 92),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z4084⟩,⟨⟨(R u65 Z847 65),(R Z5639 u32 32),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6819 u92 92),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7762 u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4492⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4845 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1124,Z5984,Z1124,Z1124⟩,⟨(R u108 Z2219 108),Z7052,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3524⟩,⟨⟨(R u7 Z337 7),(R Z5283 u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1392 u92 92),Z6356,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u121 Z2544 121),Z7242,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3783⟩,⟨⟨Z599,(R (R Z5463 u63 63) u127 127),Z599,Z599⟩,⟨Z1758,Z6708,Z1758,Z1758⟩,⟨Z2771,(R Z7595 u92 92),Z2771,Z2771⟩,(R Z4227 u48 48)⟩,⟨⟨Z899,Z5694,Z899,Z899⟩,⟨Z1975,Z6850,Z1975,Z1975⟩,⟨(R u126 Z3197 126),(R (R Z7832 u35 35) u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4547 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u56 Z1198 56),(R Z6064 u92 92),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u108 (R Z2293 u76 76) 108),Z7112,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,Z3570⟩,⟨⟨(R u1 Z392 1),(R Z5330 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1544 126),Z6448,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2599,(R (R Z7272 u35 35) u99 99),Z2599,Z2599⟩,Z3854⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z5505 u63 63) u127 127),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1860,(R (R Z6741 u35 35) u99 99),Z1860,Z1860⟩,⟨(R Z2877 u127 127),(R (R Z7660 u35 35) u99 99),(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4328⟩,⟨⟨(R u84 Z950 84),(R (R Z5746 u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2030,Z6889,Z2030,Z2030⟩,Z3339,(R (R (R Z4670 u48 48) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4747 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1044 u23 23),(R (R Z5810 u63 63) u127 127),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u57 Z2095 57),(R Z6961 u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3422⟩,⟨⟨Z268,(R Z5019 u60 60),Z268,Z268⟩,⟨Z1302,Z6160,Z1302,Z1302⟩,⟨(R u126 Z2394 126),Z7158,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3656⟩,⟨⟨Z473,(R (R Z5389 u63 63) u127 127),Z473,Z473⟩,⟨(R Z1680 u35 35),(R (R (R Z6542 u35 35) u92 92) u99 99),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨Z2666,Z7364,Z2666,Z2666⟩,(R Z4027 u76 76)⟩,⟨⟨(R u80 Z804 80),(R (R (R Z5583 u63 63) u93 93) u127 127),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1911,Z6795,Z1911,Z1911⟩,⟨(R u121 Z2956 121),(R Z7746 u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4464 u32 32) u60 60)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4818 u76 76) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5856 u63 63) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z7016 u35 35) u99 99),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3493⟩,⟨⟨(R u71 Z318 71),(R Z5227 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1363,Z6244,Z1363,Z1363⟩,⟨(R u108 (R u80 Z2493 80) 108),Z7206,(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,Z3715⟩,⟨⟨Z519,(R Z5432 u32 32),Z519,Z519⟩,⟨Z1741,(R (R Z6644 u35 35) u99 99),Z1741,Z1741⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7539 u35 35) u99 99),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4116 u60 60)⟩,⟨⟨(R u65 Z854 65),(R (R Z5648 u32 32) u60 60),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1954,Z6828,Z1954,Z1954⟩,⟨(R u57 Z3034 57),Z7770,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4506 u60 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4852 u48 48) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,(R (R Z6004 u35 35) u99 99),Z1128,Z1128⟩,⟨(R u108 Z2269 108),Z7067,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3533⟩,⟨⟨(R u7 Z344 7),(R Z5293 u48 48),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1416 u20 20) u32 32) u60 60),(R (R Z6376 u35 35) u99 99),(R (R (R Z1416 u20 20) u32 32) u60 60),(R (R (R Z1416 u20 20) u32 32) u60 60)⟩,⟨(R u121 Z2551 121),(R Z7251 u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3803⟩,⟨⟨Z611,(R (R Z5472 u63 63) u127 127),Z611,Z611⟩,⟨Z1762,Z6717,Z1762,Z1762⟩,⟨(R u126 Z2815 126),(R (R Z7612 u35 35) u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4248 u60 60)⟩,⟨⟨(R u84 Z904 84),(R Z5700 u60 60),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1986 7),Z6858,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3207 126),(R Z4583 u60 60)⟩⟩,⟨⟨⟨Z159,(R (R (R (R Z4903 u60 60) u63 63) u76 76) u127 127),Z159,Z159⟩,⟨(R u84 Z1213 84),Z6080,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7127,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3582⟩,⟨⟨(R u65 Z421 65),(R Z5342 u32 32),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1574 u23 23) u32 32),Z6464,(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨Z2608,Z7278,Z2608,Z2608⟩,Z3875⟩,⟨⟨Z683,(R (R Z5525 u48 48) u93 93),Z683,Z683⟩,⟨(R Z1867 u99 99),Z6747,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u64 (R u56 Z2887 56) 64),(R Z7689 u92 92),(R u64 (R u56 Z2887 56) 64),(R u64 (R u56 Z2887 56) 64)⟩,Z4348⟩,⟨⟨(R u84 Z999 84),Z5757,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2057,Z6901,Z2057,Z2057⟩,Z3355,(R Z4688 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4780 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1070 u93 93),(R (R Z5827 u63 63) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2117 121),Z6976,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3428⟩,⟨⟨Z289,(R (R (R Z5041 u48 48) u63 63) u127 127),Z289,Z289⟩,⟨(R (R Z1314 u30 30) u58 58),Z6184,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2428,(R Z7178 u92 92),Z2428,Z2428⟩,Z3668⟩,⟨⟨Z485,(R (R Z5407 u63 63) u127 127),Z485,Z485⟩,⟨(R u65 Z1704 65),(R Z6552 u92 92),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2678 56),Z7383,(R u56 Z2678 56),(R u56 Z2678 56)⟩,(R (R (R Z4046 u63 63) u76 76) u127 127)⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),(R (R (R Z5607 u32 32) u63 63) u127 127),(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨Z1921,Z6801,Z1921,Z1921⟩,⟨(R u121 Z2960 121),(R (R (R Z7751 u35 35) u92 92) u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4472⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4833 u32 32) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1108,(R (R (R Z5868 u60 60) u63 63) u127 127),Z1108,Z1108⟩,⟨(R u108 Z2173 108),Z7022,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3500⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5246 u32 32) u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1384,Z6260,Z1384,Z1384⟩,⟨(R u57 Z2509 57),Z7221,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3738⟩,⟨⟨(R Z543 u76 76),Z5448,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1749,Z6656,Z1749,Z1749⟩,⟨Z2748,Z7552,Z2748,Z2748⟩,Z4207⟩,⟨⟨Z882,Z5659,Z882,Z882⟩,⟨Z1963,(R (R (R Z6841 u35 35) u92 92) u99 99),Z1963,Z1963⟩,⟨(R u121 Z3058 121),Z7784,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4512 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4866 u60 60) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1165 71),Z6020,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2276 108),Z7086,(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3547⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R (R Z5312 u60 60) u63 63) u127 127),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1464,Z6404,Z1464,Z1464⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z7258 u35 35) u99 99),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3809⟩,⟨⟨Z625,(R (R Z5487 u63 63) u127 127),Z625,Z625⟩,⟨Z1830,Z6722,Z1830,Z1830⟩,⟨(R u56 Z2826 56),(R Z7633 u92 92),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z4276⟩,⟨⟨Z909,Z5713,Z909,Z909⟩,⟨(R u7 Z1997 7),(R (R Z6866 u35 35) u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3317,Z4604⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4939 u32 32),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1235,Z6104,Z1235,Z1235⟩,⟨Z2345,(R Z7132 u92 92),Z2345,Z2345⟩,Z3593⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5351 u32 32) u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1584,Z6484,Z1584,Z1584⟩,⟨Z2613,Z7314,Z2613,Z2613⟩,(R Z3983 u76 76)⟩,⟨⟨(R u80 Z692 80),(R (R Z5540 u60 60) u93 93),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1885,Z6756,Z1885,Z1885⟩,⟨(R u56 Z2897 56),(R Z7696 u92 92),(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R Z4364 u60 60)⟩,⟨⟨(R u84 Z1006 84),(R (R (R Z5773 u48 48) u63 63) u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2069,(R Z6907 u92 92),Z2069,Z2069⟩,Z3375,Z4696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4795 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1075 u93 93),(R Z5838 u48 48),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u121 Z2125 121),Z6987,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3445⟩,⟨⟨Z294,(R (R (R Z5056 u60 60) u63 63) u127 127),Z294,Z294⟩,⟨Z1339,Z6200,Z1339,Z1339⟩,⟨(R (R Z2450 u79 79) u127 127),Z7182,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3689⟩,⟨⟨(R Z489 u76 76),(R (R Z5418 u32 32) u93 93),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1717,Z6578,Z1717,Z1717⟩,⟨(R u84 Z2702 84),Z7495,(R u84 Z2702 84),(R u84 Z2702 84)⟩,Z4064⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5631 u32 32) u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,Z6812,Z1925,Z1925⟩,⟨(R u121 Z2964 121),(R Z7756 u92 92),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4478⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4839 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1118,Z5964,Z1118,Z1118⟩,⟨Z2187,Z7045,Z2187,Z2187⟩,Z3517⟩,⟨⟨(R u71 Z332 71),(R (R Z5267 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1388 u92 92),Z6272,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u121 Z2535 121),(R Z7228 u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3776⟩,⟨⟨Z554,(R (R Z5453 u63 63) u127 127),Z554,Z554⟩,⟨Z1754,Z6672,Z1754,Z1754⟩,⟨Z2766,(R Z7578 u92 92),Z2766,Z2766⟩,Z4216⟩,⟨⟨(R u84 Z891 84),(R (R Z5671 u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1971,(R Z6846 u92 92),Z1971,Z1971⟩,⟨(R u108 Z3105 108),(R (R Z7801 u35 35) u99 99),(R u108 Z3105 108),(R u108 Z3105 108)⟩,Z4524⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4885 u48 48) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1172 71),Z6048,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2285 108),Z7101,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3564⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z5318,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z6424 u35 35) u99 99),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2589,Z7264,Z2589,Z2589⟩,Z3837⟩,⟨⟨(R Z650 u93 93),Z5495,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1839 u35 35) u44 44),Z6726,(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7649 u92 92),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,(R (R Z4310 u63 63) u127 127)⟩,⟨⟨(R (R Z940 u20 20) u23 23),Z5739,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u71 Z2018 71),Z6871,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3322,(R (R Z4648 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4954,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1253 57),Z6124,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u126 Z2380 126),(R (R Z7145 u35 35) u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3609⟩,⟨⟨Z452,Z5367,Z452,Z452⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z6500,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2644,Z7337,Z2644,Z2644⟩,(R Z3992 u76 76)⟩,⟨⟨(R u7 Z716 7),(R Z5551 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1898,Z6763,Z1898,Z1898⟩,⟨(R u57 Z2947 57),(R (R Z7713 u35 35) u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4380 u93 93)⟩,⟨⟨(R u84 Z1015 84),(R (R Z5785 u63 63) u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z2079 u120 120),Z6919,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3385,(R Z4715 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4730 u60 60) u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5802,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u57 Z2086 57),Z6926,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3413⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4987 u32 32),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1277 121),Z6146,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2390 126),(R (R Z7152 u35 35) u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3627⟩,⟨⟨Z461,(R Z5380 u60 60),Z461,Z461⟩,⟨(R (R Z1654 u92 92) u128 128),Z6532,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R Z2663 u99 99),(R Z7356 u92 92),(R Z2663 u99 99),(R Z2663 u99 99)⟩,(R Z4008 u76 76)⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5571 u48 48) u63 63) u93 93) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1905,Z6773,Z1905,Z1905⟩,⟨(R u121 Z2953 121),(R Z7742 u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4408 u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4805 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,(R (R (R (R Z5852 u48 48) u60 60) u63 63) u127 127),Z1088,Z1088⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6999 u92 92),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3456⟩,⟨⟨(R u7 Z302 7),Z5212,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1349,Z6224,Z1349,Z1349⟩,⟨(R u108 (R u80 Z2487 80) 108),Z7203,(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,Z3710⟩,⟨⟨Z503,(R (R Z5429 u60 60) u93 93),Z503,Z503⟩,⟨Z1737,(R (R Z6604 u35 35) u99 99),Z1737,Z1737⟩,⟨Z2719,(R Z7529 u92 92),Z2719,Z2719⟩,Z4088⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5642 u32 32) u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6821,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3018,(R Z7766 u92 92),Z3018,Z3018⟩,Z4496⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4847 u60 60) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1125,Z5988,Z1125,Z1125⟩,⟨(R u108 Z2222 108),Z7054,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3527⟩,⟨⟨(R u7 Z338 7),(R (R Z5284 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1393,Z6360,Z1393,Z1393⟩,⟨(R u121 Z2547 121),Z7247,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3784⟩,⟨⟨Z602,Z5467,Z602,Z602⟩,⟨Z1759,Z6712,Z1759,Z1759⟩,⟨(R u126 Z2803 126),(R (R Z7598 u35 35) u99 99),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4239⟩,⟨⟨(R u84 Z901 84),(R Z5696 u60 60),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1976,Z6851,Z1976,Z1976⟩,(R u126 Z3198 126),(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4894 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1203 u20 20) u23 23) u32 32),Z6068,(R (R (R Z1203 u20 20) u23 23) u32 32),(R (R (R Z1203 u20 20) u23 23) u32 32)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z7118 u92 92),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z3575⟩,⟨⟨(R u1 Z398 1),(R Z5332 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1545 126),Z6452,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2602,(R (R Z7273 u35 35) u99 99),Z2602,Z2602⟩,Z3861⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z5508 u60 60) u63 63) u127 127),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u108 Z1862 108),Z6742,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u64 (R u56 Z2883 56) 64),(R (R Z7667 u35 35) u99 99),(R u64 (R u56 Z2883 56) 64),(R u64 (R u56 Z2883 56) 64)⟩,Z4332⟩,⟨⟨(R u84 Z952 84),(R (R Z5749 u63 63) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u56 Z2036 56),Z6890,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3351,(R (R (R Z4672 u48 48) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4749 u60 60) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1046 u23 23),(R (R Z5813 u63 63) u127 127),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u57 Z2100 57),Z6965,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3424⟩,⟨⟨Z269,(R (R Z5020 u63 63) u127 127),Z269,Z269⟩,⟨(R (R Z1310 u30 30) u58 58),Z6168,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2396,Z7166,Z2396,Z2396⟩,Z3658⟩,⟨⟨Z476,(R (R Z5396 u63 63) u127 127),Z476,Z476⟩,⟨(R u65 Z1692 65),(R (R (R Z6544 u35 35) u92 92) u99 99),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2667 56),Z7367,(R u56 Z2667 56),(R u56 Z2667 56)⟩,(R Z4032 u76 76)⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),(R (R (R (R Z5586 u60 60) u63 63) u93 93) u127 127),(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨Z1914,Z6798,Z1914,Z1914⟩,⟨(R u121 Z2957 121),(R Z7747 u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4466 u32 32) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4820 u76 76) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5859 u63 63) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u108 Z2164 108),(R (R Z7017 u35 35) u99 99),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3495⟩,⟨⟨(R u71 Z319 71),(R Z5231 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1364,Z6248,Z1364,Z1364⟩,⟨(R u80 Z2495 80),Z7209,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3716⟩,⟨⟨Z535,(R Z5438 u32 32),Z535,Z535⟩,⟨Z1743,(R (R Z6648 u35 35) u99 99),Z1743,Z1743⟩,⟨(R (R Z2743 u54 54) u61 61),Z7541,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4196⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5649 u32 32) u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1955,(R (R Z6832 u35 35) u99 99),Z1955,Z1955⟩,⟨(R u121 Z3046 121),(R (R Z7776 u35 35) u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4507 u60 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4855 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1158 71),Z6006,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2271 108),Z7083,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3534⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5297 u48 48) u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1419 u20 20) u32 32) u60 60),Z6380,(R (R (R Z1419 u20 20) u32 32) u60 60),(R (R (R Z1419 u20 20) u32 32) u60 60)⟩,⟨Z2556,(R Z7252 u92 92),Z2556,Z2556⟩,Z3805⟩,⟨⟨Z615,Z5476,Z615,Z615⟩,⟨Z1763,Z6718,Z1763,Z1763⟩,⟨(R u126 Z2816 126),(R (R Z7613 u35 35) u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R u84 Z905 84),(R (R Z5701 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1987 7),Z6862,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3208 126),(R Z4584 u60 60)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4928,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1219 84),Z6084,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2336,(R Z7128 u92 92),Z2336,Z2336⟩,Z3583⟩,⟨⟨(R u65 Z422 65),(R Z5343 u32 32),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1577 u23 23) u32 32) u63 63),(R (R Z6468 u35 35) u99 99),(R (R (R Z1577 u23 23) u32 32) u63 63),(R (R (R Z1577 u23 23) u32 32) u63 63)⟩,⟨Z2610,Z7281,Z2610,Z2610⟩,Z3881⟩,⟨⟨(R u80 Z689 80),(R (R Z5530 u60 60) u93 93),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1871,Z6748,Z1871,Z1871⟩,⟨(R u56 Z2888 56),(R (R (R Z7690 u35 35) u92 92) u99 99),(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z4352⟩,⟨⟨(R u84 Z1000 84),(R (R Z5760 u63 63) u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2058,Z6903,Z2058,Z2058⟩,Z3357,(R (R Z4690 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4782 u60 60) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1072,(R (R Z5831 u63 63) u127 127),Z1072,Z1072⟩,⟨(R u121 Z2119 121),Z6977,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3433⟩,⟨⟨Z290,(R (R Z5046 u63 63) u127 127),Z290,Z290⟩,⟨Z1322,Z6188,Z1322,Z1322⟩,⟨Z2429,Z7179,Z2429,Z2429⟩,Z3674⟩,⟨⟨Z486,(R (R Z5411 u63 63) u127 127),Z486,Z486⟩,⟨(R Z1706 u99 99),(R Z6560 u92 92),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u84 Z2696 84),Z7386,(R u84 Z2696 84),(R u84 Z2696 84)⟩,(R (R (R Z4048 u63 63) u76 76) u127 127)⟩,⟨⟨Z811,(R Z5613 u32 32),Z811,Z811⟩,⟨Z1922,Z6806,Z1922,Z1922⟩,⟨(R u121 Z2961 121),(R (R (R Z7752 u35 35) u92 92) u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4474⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4834 u32 32) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,(R (R (R Z5871 u60 60) u63 63) u127 127),Z1114,Z1114⟩,⟨(R u108 Z2175 108),Z7037,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3501⟩,⟨⟨(R u71 Z326 71),(R Z5256 u60 60),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1385,Z6264,Z1385,Z1385⟩,⟨(R u57 Z2512 57),Z7222,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3756⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z5449,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1750,Z6666,Z1750,Z1750⟩,⟨Z2751,Z7554,Z2751,Z2751⟩,Z4208⟩,⟨⟨(R Z885 u20 20),(R (R Z5662 u63 63) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1965,(R Z6842 u92 92),Z1965,Z1965⟩,⟨(R u121 Z3059 121),Z7785,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4515⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1167 71),Z6028,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2279 108),Z7087,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3550⟩,⟨⟨(R u71 Z366 71),(R Z5313 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6408,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7259,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3823⟩,⟨⟨Z632,(R Z5489 u48 48),Z632,Z632⟩,⟨Z1831,Z6723,Z1831,Z1831⟩,⟨Z2863,Z7637,Z2863,Z2863⟩,Z4278⟩,⟨⟨Z910,(R Z5723 u60 60),Z910,Z910⟩,⟨(R u71 Z2007 71),(R (R Z6867 u35 35) u99 99),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3318,(R (R Z4618 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4943,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u57 Z1239 57),Z6108,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2346,(R Z7135 u92 92),Z2346,Z2346⟩,Z3594⟩,⟨⟨(R u65 Z430 65),(R (R Z5362 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1600 u79 79) u93 93),Z6488,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2620,Z7326,Z2620,Z2620⟩,(R Z3984 u76 76)⟩,⟨⟨(R u80 Z693 80),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1888,(R (R Z6757 u35 35) u99 99),Z1888,Z1888⟩,⟨(R u64 (R u56 Z2898 56) 64),Z7699,(R u64 (R u56 Z2898 56) 64),(R u64 (R u56 Z2898 56) 64)⟩,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R u84 Z1008 84),Z5775,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2071,Z6909,Z2071,Z2071⟩,Z3378,(R Z4704 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4797 u60 60) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,(R Z5839 u48 48),Z1076,Z1076⟩,⟨(R u121 Z2126 121),(R Z6993 u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3446⟩,⟨⟨Z295,Z5193,Z295,Z295⟩,⟨(R Z1340 u92 92),(R (R Z6208 u35 35) u99 99),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R (R Z2451 u79 79) u127 127),Z7183,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3691⟩,⟨⟨(R Z490 u76 76),(R Z5420 u93 93),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1723,Z6580,Z1723,Z1723⟩,⟨(R u84 Z2707 84),(R Z7502 u92 92),(R u84 Z2707 84),(R u84 Z2707 84)⟩,(R Z4068 u93 93)⟩,⟨⟨(R u65 Z840 65),(R (R Z5632 u32 32) u48 48),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,Z6813,Z1928,Z1928⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7757 u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4484⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4841 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1119,Z5968,Z1119,Z1119⟩,⟨Z2189,(R (R Z7046 u35 35) u99 99),Z2189,Z2189⟩,Z3519⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5270 u48 48),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1389 u92 92),Z6276,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u121 Z2538 121),Z7232,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3778⟩,⟨⟨Z560,Z5454,Z560,Z560⟩,⟨Z1755,Z6680,Z1755,Z1755⟩,⟨Z2767,Z7582,Z2767,Z2767⟩,Z4219⟩,⟨⟨(R u84 Z892 84),(R (R Z5679 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1972,(R Z6847 u92 92),Z1972,Z1972⟩,⟨(R (R Z3119 u92 92) u128 128),(R (R Z7818 u35 35) u99 99),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩,(R Z4527 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z4888 u48 48) u63 63) u76 76) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1174 71),Z6052,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z7107,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,Z3566⟩,⟨⟨(R u71 Z370 71),Z5321,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1539 126),Z6428,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2590,(R (R Z7265 u35 35) u99 99),Z2590,Z2590⟩,Z3839⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z5498 u63 63) u127 127),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R Z1844 u44 44),Z6732,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2874 u120 120),(R Z7650 u92 92),(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R (R Z4311 u63 63) u127 127)⟩,⟨⟨(R (R Z942 u20 20) u23 23),(R Z5741 u60 60),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R u71 Z2019 71),Z6873,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3326,(R Z4651 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4956,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1265 121),Z6128,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2382 126),Z7146,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3610⟩,⟨⟨Z453,(R Z5371 u60 60),Z453,Z453⟩,⟨Z1634,(R (R Z6508 u35 35) u99 99),Z1634,Z1634⟩,⟨Z2646,Z7342,Z2646,Z2646⟩,(R (R Z3996 u76 76) u93 93)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1899,Z6767,Z1899,Z1899⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z7734 u35 35) u92 92) u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4384 u93 93)⟩,⟨⟨(R (R u84 Z1017 84) u92 92),(R (R (R Z5788 u60 60) u63 63) u127 127),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z2080 u120 120),Z6920,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3386,(R Z4716 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4732 u60 60) u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,Z5803,Z1023,Z1023⟩,⟨(R u57 Z2089 57),(R Z6949 u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3415⟩,⟨⟨Z247,(R (R Z5001 u63 63) u127 127),Z247,Z247⟩,⟨(R Z1282 u93 93),Z6148,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u126 Z2391 126),(R (R Z7153 u35 35) u99 99),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3641⟩,⟨⟨Z462,(R (R Z5381 u63 63) u127 127),Z462,Z462⟩,⟨Z1659,(R Z6536 u92 92),Z1659,Z1659⟩,⟨(R Z2664 u99 99),(R Z7359 u92 92),(R Z2664 u99 99),(R Z2664 u99 99)⟩,(R Z4012 u76 76)⟩,⟨⟨(R u80 Z798 80),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1908,Z6774,Z1908,Z1908⟩,⟨(R u121 Z2954 121),(R Z7743 u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4416 u60 60) u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5853,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z7000 u92 92),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3489⟩,⟨⟨(R u7 Z304 7),Z5217,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1351,Z6232,Z1351,Z1351⟩,⟨(R u80 Z2489 80),Z7204,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3712⟩,⟨⟨Z514,(R (R (R Z5430 u63 63) u93 93) u127 127),Z514,Z514⟩,⟨Z1739,(R (R Z6632 u35 35) u99 99),Z1739,Z1739⟩,⟨Z2735,(R Z7530 u92 92),Z2735,Z2735⟩,Z4100⟩,⟨⟨(R u65 Z851 65),(R Z5643 u32 32),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6823,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3032 57),(R Z7767 u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4499⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1126,(R Z5992 u92 92),Z1126,Z1126⟩,⟨(R u108 Z2225 108),(R Z7058 u92 92),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3530⟩,⟨⟨(R u7 Z340 7),(R Z5290 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1397,(R Z6364 u92 92),Z1397,Z1397⟩,⟨(R u121 Z2548 121),(R Z7249 u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3786⟩,⟨⟨Z606,Z5468,Z606,Z606⟩,⟨Z1760,Z6714,Z1760,Z1760⟩,⟨(R u126 Z2806 126),Z7599,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4240⟩,⟨⟨(R u84 Z902 84),(R (R Z5697 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1977,(R (R Z6856 u35 35) u99 99),Z1977,Z1977⟩,(R u126 Z3199 126),(R Z4563 u48 48)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4897 u63 63) u76 76) u127 127),Z141,Z141⟩,⟨(R u84 Z1209 84),(R (R Z6076 u35 35) u99 99),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2295,Z7120,Z2295,Z2295⟩,Z3579⟩,⟨⟨(R u65 Z415 65),(R Z5336 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1546 126),(R Z6456 u92 92),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2605,(R (R Z7276 u35 35) u99 99),Z2605,Z2605⟩,Z3866⟩,⟨⟨(R u80 Z679 80),(R (R Z5513 u32 32) u93 93),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1863,Z6743,Z1863,Z1863⟩,⟨(R u56 Z2885 56),(R (R Z7668 u35 35) u99 99),(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z4340⟩,⟨⟨Z969,(R (R (R Z5752 u60 60) u63 63) u127 127),Z969,Z969⟩,⟨(R u56 Z2042 56),(R (R Z6894 u35 35) u99 99),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3352,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1047 u23 23),(R (R (R Z5816 u60 60) u63 63) u127 127),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u121 Z2112 121),(R Z6972 u92 92),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3425⟩,⟨⟨Z270,Z5024,Z270,Z270⟩,⟨(R (R Z1311 u30 30) u58 58),Z6172,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2401,Z7172,Z2401,Z2401⟩,Z3663⟩,⟨⟨Z483,(R (R (R Z5402 u48 48) u63 63) u127 127),Z483,Z483⟩,⟨(R u65 Z1694 65),(R Z6546 u92 92),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2669,Z7371,Z2669,Z2669⟩,(R (R Z4042 u60 60) u76 76)⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),(R Z5594 u32 32),(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨Z1919,(R (R Z6799 u35 35) u99 99),Z1919,Z1919⟩,⟨(R u121 Z2958 121),(R (R (R Z7748 u35 35) u92 92) u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R (R Z4468 u32 32) u63 63) u127 127)⟩⟩,⟨⟨⟨Z35,(R (R Z4826 u32 32) u76 76),Z35,Z35⟩,⟨Z1103,(R (R (R Z5862 u60 60) u63 63) u127 127),Z1103,Z1103⟩,⟨(R u108 Z2166 108),(R (R Z7019 u35 35) u99 99),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3496⟩,⟨⟨(R u71 Z321 71),(R (R Z5233 u60 60) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1378,Z6252,Z1378,Z1378⟩,⟨(R u108 (R u80 Z2498 80) 108),Z7210,(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,Z3718⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R (R Z5442 u32 32) u63 63) u127 127),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1744,(R (R Z6652 u35 35) u99 99),Z1744,Z1744⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7546 u35 35) u99 99),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4197 u93 93)⟩,⟨⟨Z859,(R (R (R (R Z5652 u32 32) u60 60) u63 63) u127 127),Z859,Z859⟩,⟨Z1960,Z6834,Z1960,Z1960⟩,⟨(R u121 Z3047 121),(R (R Z7780 u35 35) u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4508 u60 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4862 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1161 71),Z6008,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2273 108),Z7084,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3545⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5306 u63 63) u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R Z1420 u20 20) u32 32) u60 60),Z6384,(R (R (R Z1420 u20 20) u32 32) u60 60),(R (R (R Z1420 u20 20) u32 32) u60 60)⟩,⟨Z2560,(R Z7254 u92 92),Z2560,Z2560⟩,Z3806⟩,⟨⟨Z620,(R (R Z5480 u63 63) u127 127),Z620,Z620⟩,⟨Z1764,Z6719,Z1764,Z1764⟩,⟨(R u126 Z2818 126),Z7618,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R u84 Z906 84),(R (R Z5704 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1992 7),(R (R Z6863 u35 35) u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3209 126),(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4935 u60 60),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1225 84),Z6092,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2342,(R (R (R Z7130 u35 35) u92 92) u99 99),Z2342,Z2342⟩,Z3585⟩,⟨⟨(R u65 Z424 65),(R Z5346 u32 32),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1578 u23 23) u32 32) u63 63),Z6472,(R (R (R Z1578 u23 23) u32 32) u63 63),(R (R (R Z1578 u23 23) u32 32) u63 63)⟩,⟨Z2611,Z7282,Z2611,Z2611⟩,Z3915⟩,⟨⟨(R u80 Z690 80),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1876,Z6752,Z1876,Z1876⟩,⟨(R u64 (R u56 Z2895 56) 64),(R Z7692 u92 92),(R u64 (R u56 Z2895 56) 64),(R u64 (R u56 Z2895 56) 64)⟩,Z4356⟩,⟨⟨(R u84 Z1002 84),(R (R Z5767 u63 63) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2061,Z6905,Z2061,Z2061⟩,Z3372,(R (R Z4691 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1073 u93 93),(R (R Z5834 u63 63) u127 127),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u121 Z2121 121),(R Z6982 u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3441⟩,⟨⟨Z291,(R (R Z5050 u63 63) u127 127),Z291,Z291⟩,⟨(R Z1336 u92 92),Z6192,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2432,Z7180,Z2432,Z2432⟩,Z3677⟩,⟨⟨(R Z487 u76 76),(R (R Z5414 u63 63) u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1712,(R Z6568 u92 92),Z1712,Z1712⟩,⟨Z2700,(R Z7491 u92 92),Z2700,Z2700⟩,Z4056⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5616 u32 32) u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1923,Z6810,Z1923,Z1923⟩,⟨(R u121 Z2962 121),(R (R (R Z7753 u35 35) u92 92) u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4475⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z4837 u32 32) u63 63) u76 76) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1115,Z5956,Z1115,Z1115⟩,⟨(R u108 Z2177 108),Z7041,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3503⟩,⟨⟨(R u71 Z328 71),(R (R Z5257 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1386,(R (R Z6268 u35 35) u99 99),Z1386,Z1386⟩,⟨(R u57 Z2518 57),Z7226,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3763⟩,⟨⟨Z548,Z5450,Z548,Z548⟩,⟨Z1752,Z6668,Z1752,Z1752⟩,⟨Z2755,(R Z7568 u92 92),Z2755,Z2755⟩,Z4211⟩,⟨⟨(R Z887 u20 20),Z5663,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1966,(R Z6843 u92 92),Z1966,Z1966⟩,⟨(R u121 Z3060 121),Z7786,(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4519⟩⟩,⟨⟨⟨Z87,(R (R (R Z4875 u63 63) u76 76) u127 127),Z87,Z87⟩,⟨(R u71 Z1169 71),Z6036,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2280 108),Z7089,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3551⟩,⟨⟨(R u71 Z367 71),Z5315,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6412 u92 92),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7260,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3830⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R (R Z5493 u48 48) u63 63) u127 127),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1834,(R (R Z6724 u35 35) u99 99),Z1834,Z1834⟩,⟨Z2864,(R (R (R Z7645 u35 35) u92 92) u99 99),Z2864,Z2864⟩,(R Z4306 u60 60)⟩,⟨⟨Z915,(R (R Z5731 u63 63) u127 127),Z915,Z915⟩,⟨(R u71 Z2012 71),(R (R Z6868 u35 35) u99 99),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3319,(R (R Z4620 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4950 u60 60),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1242 57),Z6116,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2347,(R Z7136 u92 92),Z2347,Z2347⟩,Z3595⟩,⟨⟨Z436,Z5363,Z436,Z436⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z6492,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R Z2634 u35 35),Z7329,(R Z2634 u35 35),(R Z2634 u35 35)⟩,(R Z3986 u76 76)⟩,⟨⟨Z695,(R (R Z5544 u48 48) u93 93),Z695,Z695⟩,⟨Z1893,Z6758,Z1893,Z1893⟩,⟨(R u57 Z2945 57),Z7707,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4369 u32 32) u93 93)⟩,⟨⟨(R u84 Z1009 84),(R (R Z5778 u63 63) u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z2074,Z6911,Z2074,Z2074⟩,Z3382,(R (R Z4706 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4798 u63 63) u76 76) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1077,(R (R (R Z5842 u48 48) u63 63) u127 127),Z1077,Z1077⟩,⟨(R u121 Z2128 121),(R (R (R Z6994 u35 35) u92 92) u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3447⟩,⟨⟨Z296,(R Z5206 u60 60),Z296,Z296⟩,⟨Z1341,Z6210,Z1341,Z1341⟩,⟨(R (R Z2452 u79 79) u127 127),Z7185,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3696⟩,⟨⟨Z491,(R Z5421 u93 93),Z491,Z491⟩,⟨Z1724,Z6584,Z1724,Z1724⟩,⟨(R u84 Z2708 84),(R Z7512 u92 92),(R u84 Z2708 84),(R u84 Z2708 84)⟩,Z4074⟩,⟨⟨(R u65 Z843 65),(R (R Z5634 u32 32) u48 48),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1931,Z6817,Z1931,Z1931⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7758 u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4487 u48 48)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4842 u48 48) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1121,Z5976,Z1121,Z1121⟩,⟨(R Z2212 u44 44),Z7047,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3521⟩,⟨⟨Z334,(R Z5275 u60 60),Z334,Z334⟩,⟨(R Z1390 u92 92),Z6284,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u121 Z2541 121),Z7237,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3780⟩,⟨⟨(R (R Z569 u16 16) u44 44),Z5458,(R (R Z569 u16 16) u44 44),(R (R Z569 u16 16) u44 44)⟩,⟨Z1756,Z6684,Z1756,Z1756⟩,⟨Z2769,(R (R (R Z7590 u35 35) u92 92) u99 99),Z2769,Z2769⟩,Z4220⟩,⟨⟨(R u84 Z894 84),(R (R Z5686 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1973,Z6848,Z1973,Z1973⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7821 u35 35) u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4539⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4889 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1175 71),Z6056,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z7108 u92 92),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z3568⟩,⟨⟨Z387,Z5322,Z387,Z387⟩,⟨(R u126 Z1541 126),Z6432,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2596,Z7266,Z2596,Z2596⟩,Z3840⟩,⟨⟨Z652,Z5499,Z652,Z652⟩,⟨Z1857,Z6736,Z1857,Z1857⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7651 u92 92),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,(R Z4316 u93 93)⟩,⟨⟨(R u84 Z945 84),(R (R Z5742 u63 63) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2023 71),Z6877,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3328,(R Z4659 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4961,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1270 121),(R Z6132 u92 92),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2384 126),Z7147,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3611⟩,⟨⟨Z456,(R (R Z5372 u63 63) u127 127),Z456,Z456⟩,⟨(R u80 Z1635 80),Z6512,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2660 u99 99),Z7347,(R Z2660 u99 99),(R Z2660 u99 99)⟩,(R Z4002 u76 76)⟩,⟨⟨(R u7 Z720 7),(R (R Z5564 u60 60) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1900,(R Z6769 u92 92),Z1900,Z1900⟩,⟨(R u121 Z2949 121),(R Z7735 u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4388 u93 93)⟩,⟨⟨(R (R u84 Z1018 84) u92 92),(R Z5794 u60 60),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R Z2081 u120 120),(R Z6922 u92 92),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3388,(R (R Z4718 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4737 u76 76) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1032,(R (R Z5806 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u57 Z2091 57),Z6953,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3418⟩,⟨⟨Z267,Z5017,Z267,Z267⟩,⟨Z1288,Z6152,Z1288,Z1288⟩,⟨(R u126 Z2393 126),(R (R Z7156 u35 35) u99 99),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3653⟩,⟨⟨Z472,Z5384,Z472,Z472⟩,⟨(R u1 Z1666 1),(R Z6540 u92 92),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2665 u99 99),(R Z7360 u92 92),(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R (R Z4022 u48 48) u76 76)⟩,⟨⟨(R u80 Z800 80),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1909,Z6794,Z1909,Z1909⟩,⟨(R u121 Z2955 121),(R Z7745 u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4424 u32 32)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4816 u76 76) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5855 u60 60),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7003,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3491⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z5224 u93 93),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1358,Z6240,Z1358,Z1358⟩,⟨(R u108 Z2491 108),(R Z7205 u92 92),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3713⟩,⟨⟨Z515,(R Z5431 u32 32),Z515,Z515⟩,⟨Z1740,(R (R Z6636 u35 35) u99 99),Z1740,Z1740⟩,⟨(R (R Z2740 u54 54) u61 61),Z7533,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4108⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5646 u32 32) u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1953,Z6824,Z1953,Z1953⟩,⟨(R u57 Z3033 57),(R Z7768 u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4500⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4849 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1127,Z5996,Z1127,Z1127⟩,⟨(R Z2241 u99 99),Z7062,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3531⟩,⟨⟨(R u7 Z341 7),(R Z5292 u48 48),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1415 u20 20) u32 32),Z6368,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u121 Z2550 121),(R (R (R Z7250 u35 35) u92 92) u99 99),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3801⟩,⟨⟨Z609,Z5469,Z609,Z609⟩,⟨Z1761,Z6715,Z1761,Z1761⟩,⟨(R u126 Z2807 126),(R (R Z7605 u35 35) u99 99),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4247 u60 60)⟩,⟨⟨(R u84 Z903 84),Z5698,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1981 7),Z6857,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3206 126),Z4575⟩⟩,⟨⟨⟨Z156,(R (R (R Z4900 u63 63) u76 76) u127 127),Z156,Z156⟩,⟨Z1210,Z6078,Z1210,Z1210⟩,⟨Z2310,Z7122,Z2310,Z2310⟩,Z3581⟩,⟨⟨(R u65 Z418 65),(R Z5340 u32 32),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1553,Z6460,Z1553,Z1553⟩,⟨Z2607,(R (R Z7277 u35 35) u99 99),Z2607,Z2607⟩,Z3868⟩,⟨⟨(R u80 Z680 80),(R (R (R Z5519 u32 32) u60 60) u93 93),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u108 Z1864 108),Z6745,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u64 (R u56 Z2886 56) 64),(R (R Z7672 u35 35) u99 99),(R u64 (R u56 Z2886 56) 64),(R u64 (R u56 Z2886 56) 64)⟩,(R Z4344 u48 48)⟩,⟨⟨(R u84 Z997 84),Z5755,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z2052 u48 48),Z6895,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3353,(R Z4687 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4778 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1049 u23 23),(R (R (R Z5822 u48 48) u63 63) u127 127),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u121 Z2115 121),Z6974,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3427⟩,⟨⟨Z271,(R Z5027 u60 60),Z271,Z271⟩,⟨(R (R Z1313 u30 30) u58 58),Z6180,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2412,Z7176,Z2412,Z2412⟩,Z3665⟩,⟨⟨Z484,Z5404,Z484,Z484⟩,⟨(R u65 Z1695 65),(R Z6548 u92 92),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2672 56),(R (R Z7377 u35 35) u99 99),(R u56 Z2672 56),(R u56 Z2672 56)⟩,(R (R Z4044 u60 60) u76 76)⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),(R (R (R Z5597 u32 32) u63 63) u127 127),(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨Z1920,Z6800,Z1920,Z1920⟩,⟨(R u121 Z2959 121),(R (R (R Z7749 u35 35) u92 92) u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4471⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4832 u32 32) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,(R (R Z5865 u63 63) u127 127),Z1105,Z1105⟩,⟨Z2171,(R (R Z7021 u35 35) u99 99),Z2171,Z2171⟩,Z3498⟩,⟨⟨(R u71 Z322 71),(R Z5239 u32 32),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1379,(R Z6256 u92 92),Z1379,Z1379⟩,⟨Z2507,(R (R Z7220 u35 35) u99 99),Z2507,Z2507⟩,Z3733⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z5444,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1746,Z6654,Z1746,Z1746⟩,⟨Z2746,(R (R Z7547 u35 35) u99 99),Z2746,Z2746⟩,(R Z4201 u32 32)⟩,⟨⟨Z864,(R Z5656 u48 48),Z864,Z864⟩,⟨Z1962,(R Z6840 u92 92),Z1962,Z1962⟩,⟨(R u121 Z3048 121),Z7782,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4864 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1163 71),Z6012,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2274 108),(R Z7085 u92 92),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3546⟩,⟨⟨(R u71 Z363 71),(R (R Z5309 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1461,Z6400,Z1461,Z1461⟩,⟨Z2576,(R Z7256 u92 92),Z2576,Z2576⟩,Z3808⟩,⟨⟨Z621,Z5483,Z621,Z621⟩,⟨Z1818,Z6720,Z1818,Z1818⟩,⟨(R Z2821 u120 120),Z7620,(R Z2821 u120 120),(R Z2821 u120 120)⟩,Z4266⟩,⟨⟨Z908,(R (R (R Z5707 u60 60) u63 63) u127 127),Z908,Z908⟩,⟨(R u7 Z1993 7),(R (R Z6864 u35 35) u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u126 Z3210 126) u128 128),(R (R Z4588 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4937,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1232 u120 120),Z6100,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2344,(R Z7131 u92 92),Z2344,Z2344⟩,Z3589⟩,⟨⟨(R u65 Z427 65),(R Z5348 u32 32),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1579 u23 23) u63 63),Z6476,(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨Z2612,(R Z7310 u92 92),Z2612,Z2612⟩,(R Z3976 u76 76)⟩,⟨⟨(R u80 Z691 80),(R Z5534 u93 93),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1879,Z6753,Z1879,Z1879⟩,⟨(R u64 (R u56 Z2896 56) 64),(R Z7695 u92 92),(R u64 (R u56 Z2896 56) 64),(R u64 (R u56 Z2896 56) 64)⟩,(R Z4362 u60 60)⟩,⟨⟨(R u84 Z1003 84),(R Z5768 u48 48),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z2067,Z6906,Z2067,Z2067⟩,Z3373,(R (R Z4692 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4785 u76 76) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1074 u93 93),(R (R (R Z5837 u60 60) u63 63) u127 127),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u121 Z2123 121),Z6986,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3443⟩,⟨⟨Z293,(R (R Z5053 u63 63) u127 127),Z293,Z293⟩,⟨(R Z1337 u92 92),(R Z6196 u92 92),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2438,(R (R Z7181 u35 35) u99 99),Z2438,Z2438⟩,Z3679⟩,⟨⟨(R Z488 u76 76),(R (R (R Z5417 u60 60) u63 63) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1715,(R (R Z6576 u35 35) u99 99),Z1715,Z1715⟩,⟨(R u84 Z2701 84),Z7492,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z4060⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5624 u32 32) u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,(R (R Z6811 u35 35) u99 99),Z1924,Z1924⟩,⟨(R u121 Z2963 121),(R Z7754 u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4476⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4838 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1116,Z5960,Z1116,Z1116⟩,⟨Z2180,(R Z7043 u92 92),Z2180,Z2180⟩,Z3505⟩,⟨⟨(R u71 Z329 71),(R Z5261 u48 48),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1387,Z6270,Z1387,Z1387⟩,⟨(R u57 Z2521 57),Z7227,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3775⟩,⟨⟨Z549,(R Z5452 u60 60),Z549,Z549⟩,⟨Z1753,Z6670,Z1753,Z1753⟩,⟨Z2758,Z7572,Z2758,Z2758⟩,Z4215⟩,⟨⟨(R Z888 u20 20),Z5668,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1969,(R Z6845 u92 92),Z1969,Z1969⟩,⟨(R Z3069 u127 127),(R (R Z7798 u35 35) u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩,Z4520⟩⟩,⟨⟨⟨Z88,(R (R (R Z4882 u63 63) u76 76) u127 127),Z88,Z88⟩,⟨(R u71 Z1171 71),Z6040,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2282 108),(R Z7097 u92 92),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3563⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z5317,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6416,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7262,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3833⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z5494,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1837,Z6725,Z1837,Z1837⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7646 u92 92),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,(R Z4308 u60 60)⟩,⟨⟨(R (R Z938 u20 20) u23 23),(R (R (R Z5737 u48 48) u63 63) u127 127),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R u71 Z2013 71),Z6869,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3320,(R Z4644 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4951 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1248 57),Z6120,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2377 126),Z7139,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3608⟩,⟨⟨Z440,Z5364,Z440,Z440⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z6496 u92 92),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2640,(R Z7333 u92 92),Z2640,Z2640⟩,(R Z3988 u76 76)⟩,⟨⟨Z703,(R (R (R Z5550 u63 63) u93 93) u127 127),Z703,Z703⟩,⟨Z1894,Z6759,Z1894,Z1894⟩,⟨(R u57 Z2946 57),(R (R Z7712 u35 35) u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4376 u93 93)⟩,⟨⟨(R u84 Z1012 84),(R (R Z5782 u63 63) u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z2077 u120 120),Z6912,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3384,(R (R Z4707 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4799 u76 76) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,(R (R (R Z5846 u48 48) u63 63) u127 127),Z1079,Z1079⟩,⟨Z2136,(R Z6995 u92 92),Z2136,Z2136⟩,Z3451⟩,⟨⟨Z297,(R (R Z5207 u63 63) u127 127),Z297,Z297⟩,⟨Z1346,Z6212,Z1346,Z1346⟩,⟨(R (R Z2453 u79 79) u127 127),Z7187,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3707⟩,⟨⟨(R Z492 u76 76),(R Z5423 u93 93),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1726,Z6592,Z1726,Z1726⟩,⟨(R u84 Z2712 84),(R Z7522 u92 92),(R u84 Z2712 84),(R u84 Z2712 84)⟩,Z4076⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z5637 u32 32) u48 48) u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,Z6818,Z1937,Z1937⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7761 u92 92),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4491⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4843 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1123,Z5980,Z1123,Z1123⟩,⟨(R (R Z2213 u35 35) u44 44),Z7048,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,Z3522⟩,⟨⟨(R u7 Z335 7),(R (R Z5276 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1391 u92 92),Z6292,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u121 Z2542 121),(R Z7238 u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3782⟩,⟨⟨(R (R Z572 u16 16) u44 44),Z5459,(R (R Z572 u16 16) u44 44),(R (R Z572 u16 16) u44 44)⟩,⟨Z1757,Z6688,Z1757,Z1757⟩,⟨Z2770,(R Z7591 u92 92),Z2770,Z2770⟩,Z4224⟩,⟨⟨Z897,(R (R (R Z5692 u48 48) u63 63) u127 127),Z897,Z897⟩,⟨Z1974,(R (R Z6849 u35 35) u99 99),Z1974,Z1974⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7825 u35 35) u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4540⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4890 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1182,Z6060,Z1182,Z1182⟩,⟨(R u108 (R Z2292 u76 76) 108),Z7110,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,Z3569⟩,⟨⟨(R u1 Z389 1),Z5323,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1542 126),Z6440,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2598,Z7267,Z2598,Z2598⟩,Z3841⟩,⟨⟨Z657,(R (R Z5502 u63 63) u127 127),Z657,Z657⟩,⟨(R u108 Z1859 108),Z6737,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7654,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4322⟩,⟨⟨(R u84 Z948 84),(R Z5745 u60 60),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2024 u99 99),Z6887,(R Z2024 u99 99),(R Z2024 u99 99)⟩,Z3337,(R (R Z4667 u48 48) u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4969 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1271 121),Z6136,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2386 126),Z7149,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3613⟩,⟨⟨Z459,Z5373,Z459,Z459⟩,⟨(R u80 Z1640 80),Z6516,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2661,(R Z7354 u92 92),Z2661,Z2661⟩,(R Z4004 u76 76)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5565 u63 63) u93 93) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1902,Z6771,Z1902,Z1902⟩,⟨(R u121 Z2950 121),(R Z7739 u92 92),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4392 u93 93)⟩,⟨⟨(R (R u84 Z1020 84) u92 92),(R (R Z5795 u63 63) u127 127),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R Z2082 u120 120),Z6924,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3390,(R (R Z4719 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24236 ok24236)
