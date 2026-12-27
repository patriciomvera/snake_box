import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s37936 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539285) (lf 882806692101259286) (lf 57349)) (node (lf 123708011454609) (lf 14362001448) (lf 123708011454609) (lf 123708011454609)) (node (lf 12175256455500754599946) (lf 9371900858127027437632) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1859779) (lf 6051207670890045292552) (lf 1859779) (lf 1859779))) (node (node (lf 352267) (lf 1105931) (lf 936849888300892192) (lf 352267)) (node (lf 10994520702000933650442) (lf 11543167020) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16174948559) (lf 9150666042126304673878) (lf 16174948559) (lf 16174948559)) (node (lf 17114734799) (lf 8191246156226359771144) (lf 17114734799) (lf 17114734799))) (node (node (lf 1204243) (lf 16107044875) (lf 8560262118987189125158) (lf 1204243)) (node (lf 1573049) (lf 117660227125306) (lf 1573049) (lf 1573049)) (node (lf 135804653068487) (lf 1103472078725873686) (lf 135804653068487) (lf 135804653068487)) (node (lf 1121531563521933496) (lf 1044912086343614476) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 120409073901723) (lf 139646433263627) (lf 120409073901723) (lf 120409073901723)) (node (lf 13624713411) (lf 963872580610506806) (lf 13624713411) (lf 13624713411)) (node (lf 69825498701915) (lf 134704133701680) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211553) (lf 1044916484390125588) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1138823) (lf 3375457) (lf 7969903249436533407766) (lf 1138823)) (node (lf 12013854883) (lf 136347495350312) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082885) (lf 9372062987713613070400) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257863) (lf 7969687068957837836296) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552868493) (lf 9328574504) (lf 828753601907441700) (lf 112711552868493)) (node (lf 26941055082509) (lf 94564711317548) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 1117019159478976612) (lf 6107619411) (lf 6107619411)) (node (lf 16175177937) (lf 7231790286609372577804) (lf 16175177937) (lf 16175177937))) (node (node (lf 5704491029) (lf 126453166161974) (lf 114361557975088) (lf 5704491029)) (node (lf 102816283967642) (lf 136352327729216) (lf 102816283967642) (lf 102816283967642)) (node (lf 8120901719) (lf 1103472079396962336) (lf 8120901719) (lf 8120901719)) (node (lf 140204243140798) (lf 7674521155976508391444) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 88521223397525) (lf 10469425180) (lf 88521223397525) (lf 88521223397525)) (node (lf 13758931139) (lf 112156897542198) (lf 13758931139) (lf 13758931139)) (node (lf 140202833862871) (lf 1103503967247908926) (lf 140202833862871) (lf 140202833862871)) (node (lf 3391789) (lf 7674755343157132083220) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409392645) (lf 3228009) (lf 738675004505620506) (lf 1409392645)) (node (lf 11544076420) (lf 1035933474257109032) (lf 11544076420) (lf 11544076420)) (node (lf 8707854107422429315212) (lf 9150548947436481200212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66528037642341) (lf 7010501413119470108680) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1187975) (lf 11543863340) (lf 936849888569327652) (lf 1187975)) (node (lf 3154468903) (lf 9371864818334892130348) (lf 3154468903) (lf 3154468903)) (node (lf 1531270608053633044) (lf 134699301601288) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1859795) (lf 8191029985643268849676) (lf 1859795) (lf 1859795))) (node (node (lf 47832446984211) (lf 981890277923356683) (lf 1044939579503476798) (lf 47832446984211)) (node (lf 96111964126363120197550110) (lf 131955623329876) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1794139) (lf 1103489671851704356) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 828750302298767380) (lf 3260681) (lf 3260681))) (node (node (lf 2214846487) (lf 8486340029205837201436) (lf 2214846487) (lf 2214846487)) (node (lf 14430101703) (lf 1144046255204073526) (lf 14430101703) (lf 14430101703)) (node (lf 1843297) (lf 1103503968455868496) (lf 1843297) (lf 1843297)) (node (lf 3309887) (lf 8191075027137100775446) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1105927) (lf 3408249) (lf 8560027928508030550048) (lf 1105927)) (node (lf 1035923583015338118) (lf 1035945568885194792) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972615) (lf 8265123247394833252438) (lf 14966972615) (lf 14966972615)) (node (lf 1859787) (lf 972852292208689160) (lf 1859787) (lf 1859787))) (node (node (lf 2214731789) (lf 14227767307) (lf 1044926379994775590) (lf 2214731789)) (node (lf 62126769446953) (lf 9372026947921477763116) (lf 62126769446953) (lf 62126769446953)) (node (lf 48934106488855) (lf 1103490769752735756) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 7453205258689818394636) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972959241) (lf 1144030862645379156) (lf 7969903275824812474438) (lf 5972959241)) (node (lf 1144019321196232862) (lf 15033204832) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 990912328639266970) (lf 1103503965637296166) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162391) (lf 7969732111551181389844) (lf 3162391) (lf 3162391))) (node (node (lf 12819095703) (lf 11543085096) (lf 12819095703) (lf 12819095703)) (node (lf 15638143173) (lf 1008908577824047162) (lf 15638143173) (lf 15638143173)) (node (lf 123709890896033) (lf 8559919828922833928200) (lf 123709890896033) (lf 123709890896033)) (node (lf 3342667) (lf 7674593214670058078230) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 155659) (lf 3490135) (lf 999900282413105174) (lf 155659)) (node (lf 8265006124671624773776) (lf 15435874344) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14698520779) (lf 981890278594658368) (lf 14698520779) (lf 14698520779)) (node (lf 1603338648727339076) (lf 828744803935240200) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1400971) (lf 10469212171) (lf 8560145022098342395936) (lf 1400971)) (node (lf 11611234467) (lf 116559775957036) (lf 11611234467) (lf 11611234467)) (node (lf 132506252353741) (lf 8855446081551400173658) (lf 132506252353741) (lf 132506252353741)) (node (lf 1892527) (lf 8191327221019652587528) (lf 1892527) (lf 1892527))) (node (node (lf 10134659219) (lf 16643981323) (lf 1044928579018031146) (lf 10134659219)) (node (lf 16644571321) (lf 126456320278586) (lf 16644571321) (lf 16644571321)) (node (lf 9076798002144061571270) (lf 1103486372377247766) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007277) (lf 7969876222341210996748) (lf 2007277) (lf 2007277))) (node (node (lf 8043618172539944263818) (lf 1117024658312331376) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14161600707) (lf 1035930175722176566) (lf 14161600707) (lf 14161600707)) (node (lf 69825498701903) (lf 134702926594110) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309861) (lf 972878684514615316) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204363) (lf 3490145) (lf 8191327228716233981974) (lf 1204363)) (node (lf 8338730055520019054755) (lf 954865381221548072) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713566560397) (lf 8486457149184428113996) (lf 112713566560397) (lf 112713566560397)) (node (lf 15504007335) (lf 828750301493461000) (lf 15504007335) (lf 15504007335))) (node (node (lf 112711552966797) (lf 117653515862027) (lf 8560036937906308562980) (lf 112711552966797)) (node (lf 130303739125925) (lf 7527109346167288709164) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916691) (lf 1144050653250650212) (lf 14295916691) (lf 14295916691)) (node (lf 974931) (lf 7969660049559096819724) (lf 974931) (lf 974931))) (node (node (lf 85771907383428) (lf 139647037456438) (lf 909835981346619440) (lf 85771907383428)) (node (lf 483357) (lf 119860458373196) (lf 483357) (lf 483357)) (node (lf 8120967257) (lf 1103486373048336416) (lf 8120967257) (lf 8120967257)) (node (lf 3227907) (lf 6051225691885624573972) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230805) (lf 116558702215196) (lf 121506572230805) (lf 121506572230805)) (node (lf 14295801989) (lf 1008923970718318646) (lf 14295801989) (lf 14295801989)) (node (lf 122610245099727) (lf 1103500669115629636) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244337) (lf 8191327227616722354196) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630683653) (lf 3375473) (lf 7674611231267590848538) (lf 4630683653)) (node (lf 56628540153895) (lf 112156897542184) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465223) (lf 8486511196778003169364) (lf 5436465223) (lf 5436465223)) (node (lf 13282160193960349040680) (lf 7969732104954111623176) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1302667) (lf 1144008872412823596) (lf 7453376408669798318116) (lf 1302667)) (node (lf 12819226795) (lf 9150539918246993887276) (lf 12819226795) (lf 12819226795)) (node (lf 117112149942421) (lf 1103490769484300296) (lf 117112149942421) (lf 117112149942421)) (node (lf 2040053) (lf 6272586616372495335436) (lf 2040053) (lf 2040053))) (node (node (lf 117657878806662) (lf 1116998269764829248) (lf 999907981276201030) (lf 117657878806662)) (node (lf 106115691405487) (lf 123159664394326) (lf 106115691405487) (lf 106115691405487)) (node (lf 1558297154224209946) (lf 1103500666968145956) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195149) (lf 7969714097152671875092) (lf 3195149) (lf 3195149))) (node (node (lf 4228112411) (lf 9371864809538799108124) (lf 4228112411) (lf 4228112411)) (node (lf 14564253893) (lf 8043645209526441345082) (lf 14564253893) (lf 14564253893)) (node (lf 53332287299617) (lf 1103509466953613406) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178821) (lf 738672805482364950) (lf 3178821) (lf 3178821)))) (node (node (node (lf 581639) (lf 3506553) (lf 7453232291282698944544) (lf 581639)) (node (lf 26940786663433) (lf 123152013983784) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192783) (lf 9150566962934502342742) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974509) (lf 882806691161735176) (lf 1974509) (lf 1974509))) (node (node (lf 3288473609) (lf 14362435670) (lf 909828290939273254) (lf 3288473609)) (node (lf 91882494649641645491159056) (lf 14227767350) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 103367511405016791359471638) (lf 1103509461450686476) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114783975) (lf 7969732107153134878732) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269787) (lf 1144031962157006934) (lf 7969930299621600002122) (lf 1269787)) (node (lf 1441187619047604256) (lf 139653010145376) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832853197) (lf 1103489672254357546) (lf 14832853197) (lf 14832853197)) (node (lf 3326231) (lf 828753600833699860) (lf 3326231) (lf 3326231))) (node (node (lf 2214830097) (lf 963864884028997672) (lf 2214830097) (lf 2214830097)) (node (lf 14564335753) (lf 1116994970223149114) (lf 14564335753) (lf 14564335753)) (node (lf 1013431976714698912) (lf 6051198663690790535176) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490125) (lf 765694403246637078) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548883) (lf 3440987) (lf 7674728322658879438870) (lf 548883)) (node (lf 2617548835) (lf 102258474139688) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 8855446067257749012544) (lf 1679437) (lf 1679437)) (node (lf 1892455) (lf 7969669054559328321544) (lf 1892455) (lf 1892455))) (node (node (lf 80999653353768227677749252) (lf 1116978478555529244) (lf 7969903254934091546656) (lf 80999653353768227677749252)) (node (lf 12550758563) (lf 11543543852) (lf 12550758563) (lf 12550758563)) (node (lf 15101206673) (lf 1080987063388242016) (lf 15101206673) (lf 15101206673)) (node (lf 17114652847) (lf 5682263784414951669772) (lf 17114652847) (lf 17114652847))) (node (node (lf 10403111059) (lf 17046790270) (lf 7453376411968333201450) (lf 10403111059)) (node (lf 3959775259) (lf 112163071557696) (lf 3959775259) (lf 3959775259)) (node (lf 9076798002144061472918) (lf 1103496267982045206) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089087) (lf 8560262104693537964044) (lf 2089087) (lf 2089087))) (node (node (lf 18143888236565) (lf 864776894657396764) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 981890277923356726) (lf 1613893) (lf 1613893)) (node (lf 105785658228184424664121374) (lf 134704134553680) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260711) (lf 7453367392674450538516) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 3424613) (lf 6125039693076896153626) (lf 1597587)) (node (lf 10773096719422698307588) (lf 1080966172666970152) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 121510062301325) (lf 9150548943038434689100) (lf 121510062301325) (lf 121510062301325)) (node (lf 9076843046387410583718) (lf 7674566185375712411656) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7527046286980976582794) (lf 126452897726504) (lf 8560054952304818077732) (lf 7527046286980976582794)) (node (lf 129753983303844) (lf 7896071249239915102252) (lf 129753983303844) (lf 129753983303844)) (node (lf 14698569923) (lf 9372063014101892137072) (lf 14698569923) (lf 14698569923)) (node (lf 1666396739890462770) (lf 6124994649384040972300) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 954848892909928580) (lf 981886979388424203) (lf 972891874627551280) (lf 954848892909928580)) (node (lf 1423172670513840156) (lf 131955086458956) (lf 1423172670513840156) (lf 1423172670513840156)) (node (lf 15101272279) (lf 1103500666699710496) (lf 15101272279) (lf 15101272279)) (node (lf 3350935) (lf 7231817312605183361044) (lf 3350935) (lf 3350935))) (node (node (lf 121506572181645) (lf 10469802012) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027664488512300269574) (lf 1144034160575987766) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 140202699612319) (lf 1103496271203270726) (lf 140202699612319) (lf 140202699612319)) (node (lf 3359031) (lf 8559982887014198624278) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 936849887898239002) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 1008922871206674472) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989319) (lf 1035944469373681748) (lf 6375989319) (lf 6375989319)) (node (lf 136905372803303) (lf 7305658325498614562824) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1433735) (lf 12483354682) (lf 8191291207615796346916) (lf 1433735)) (node (lf 1564847) (lf 9150548925446248644652) (lf 1564847) (lf 1564847)) (node (lf 9003002018649834406036) (lf 1103503963624030216) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147495) (lf 7674539165976971395084) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675913) (lf 1117004865827602439) (lf 1044949475108126800) (lf 1543675913)) (node (lf 140200686117023) (lf 136353804124246) (lf 140200686117023) (lf 140200686117023)) (node (lf 121510733373595) (lf 134701314867238) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326221) (lf 6272631656766815633428) (lf 3326221) (lf 3326221))) (node (node (lf 6375858207) (lf 963856088875843612) (lf 6375858207) (lf 6375858207)) (node (lf 15638077639) (lf 9150449853951027707962) (lf 15638077639) (lf 15638077639)) (node (lf 1585320401457250336) (lf 6051162634893771505672) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162439) (lf 7674584207470803320854) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1630343) (lf 3416479) (lf 101165807566880) (lf 1630343)) (node (lf 57727649128485) (lf 131948912345128) (lf 57727649128485) (lf 57727649128485)) (node (lf 12396644407632502292496) (lf 9150593984532266614870) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16175177901) (lf 972878683709308936) (lf 16175177901) (lf 16175177901))) (node (node (lf 5436219409) (lf 15033491552) (lf 1044936279760633894) (lf 5436219409)) (node (lf 12550824099) (lf 819254) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881991) (lf 1103473178103300116) (lf 122610110881991) (lf 122610110881991)) (node (lf 1693419988264484952) (lf 7969741114352389636108) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 85232590831888008332066826) (lf 1144034161180262490) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115624272032) (lf 17046683748) (lf 106115624272032) (lf 106115624272032)) (node (lf 15101304989) (lf 1103500667370799146) (lf 15101304989) (lf 15101304989)) (node (lf 3162395) (lf 7969741118750436147220) (lf 3162395) (lf 3162395))) (node (node (lf 6510092321) (lf 1080958476085461032) (lf 6510092321) (lf 6510092321)) (node (lf 972891882010476680) (lf 7822338327135587500096) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 6913040483) (lf 7010429355525432049672) (lf 6913040483) (lf 6913040483)) (node (lf 3260753) (lf 101165136478230) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1138821) (lf 3244383) (lf 7674737329858134196246) (lf 1138821)) (node (lf 11476967587) (lf 123151745204264) (lf 11476967587) (lf 11476967587)) (node (lf 44535388872717) (lf 1144019866924908608) (lf 44535388872717) (lf 44535388872717)) (node (lf 13208400238713586335782) (lf 6051225685288554807304) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 95117487743109) (lf 327691) (lf 8560262115688654241824) (lf 95117487743109)) (node (lf 26941055131661) (lf 139649520484396) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 9150666047623862812768) (lf 1728595) (lf 1728595)) (node (lf 202317723664464) (lf 6272559594774731063308) (lf 202317723664464) (lf 202317723664464))) (node (node (lf 14161240211) (lf 117656804573238) (lf 8560262121186212380714) (lf 14161240211)) (node (lf 102816351084699) (lf 123158187999296) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426882133) (lf 134700509560858) (lf 66526426882133) (lf 66526426882133)) (node (lf 210015244501054) (lf 675621311187435540) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 1946378253) (lf 94568469331996) (lf 1946378253) (lf 1946378253)) (node (lf 55531042021381) (lf 1116998268757737526) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025195727) (lf 1103489673596534846) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522857) (lf 7674737328758622568468) (lf 3522857) (lf 3522857)))) (node (node (node (lf 872488965) (lf 3359079) (lf 7674566195271317061658) (lf 872488965)) (node (lf 11544076450) (lf 963875879145439272) (lf 11544076450) (lf 11544076450)) (node (lf 8707854109071898132676) (lf 9371981929517390020684) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 57731273498665) (lf 6125057697579801018376) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 647199) (lf 139647037456424) (lf 972867685371478052) (lf 647199)) (node (lf 1433647) (lf 7822338316140471222316) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 1103466580228128776) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007219) (lf 7305586270103599759372) (lf 2007219) (lf 2007219))) (node (node (lf 5838659603) (lf 918839882200645643) (lf 909831590682116158) (lf 5838659603)) (node (lf 69823350956087) (lf 119860995244116) (lf 69823350956087) (lf 69823350956087)) (node (lf 136904298930389) (lf 1103475378200330276) (lf 136904298930389) (lf 136904298930389)) (node (lf 3383707) (lf 6051252713483388846100) (lf 3383707) (lf 3383707))) (node (node (lf 990878240020267148) (lf 139648446742556) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821735768159698950) (lf 131948912345142) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9371954918371161194654) (lf 1103496271471706186) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3522871) (lf 828750302432985110) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221601413) (lf 3424627) (lf 7231862355198526914592) (lf 13221601413)) (node (lf 95668720124038) (lf 1117009263874179112) (lf 95668720124038) (lf 95668720124038)) (node (lf 1712335) (lf 9150621005030519259220) (lf 1712335) (lf 1712335)) (node (lf 136355549880550) (lf 765686706665242632) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1695919) (lf 12885426187) (lf 828755801064947750) (lf 1695919)) (node (lf 62126769446959) (lf 1116987273641754668) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 1103473177566429196) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 6272613637970259607564) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972877321) (lf 116557561495636) (lf 7969885257028256448574) (lf 5972877321)) (node (lf 1144019871287689390) (lf 126458467762266) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 120410684874907) (lf 1103490771497566246) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 7231862348601457147924) (lf 3260687) (lf 3260687))) (node (node (lf 14966595743) (lf 1080949679992897564) (lf 14966595743) (lf 14966595743)) (node (lf 15637995657) (lf 9150539925943575281722) (lf 15637995657) (lf 15637995657)) (node (lf 123710025179345) (lf 828739306377019400) (lf 123710025179345) (lf 123710025179345)) (node (lf 3342663) (lf 747680004737122326) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79174032212100) (lf 3441023) (lf 972865486348222496) (lf 79174032212100)) (node (lf 10920940888539839889416) (lf 1117019159478976552) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14027448525) (lf 1117010363385938006) (lf 14027448525) (lf 14027448525)) (node (lf 1974479) (lf 7453367386077380771848) (lf 1974479) (lf 1974479))) (node (node (lf 10805715081) (lf 1138788) (lf 8560172046994641551398) (lf 10805715081)) (node (lf 34638307581975) (lf 17046683702) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441649815) (lf 1103490770289606676) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775456441) (lf 8560054939110678544396) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 102814874558611) (lf 1144037459715145824) (lf 102814874558611) (lf 102814874558611)) (node (lf 4765294659) (lf 136355548954736) (lf 4765294659) (lf 4765294659)) (node (lf 8265136760400524181660) (lf 134702925594672) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3293467) (lf 7674611227969055965204) (lf 3293467) (lf 3293467))) (node (node (lf 123708011454623) (lf 12482723880) (lf 123708011454623) (lf 123708011454623)) (node (lf 1044953874766004360) (lf 8855355995265201438784) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 6913024035) (lf 8191020976244990836744) (lf 6913024035) (lf 6913024035)) (node (lf 3391829) (lf 972859988790083606) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 90117) (lf 3359063) (lf 891813891356016662) (lf 90117)) (node (lf 864779649745649808) (lf 14630469672) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13893214411) (lf 8855401031261475225664) (lf 13893214411) (lf 13893214411)) (node (lf 1859747) (lf 6124994647185017716744) (lf 1859747) (lf 1859747))) (node (node (lf 614411) (lf 9060139019) (lf 972878685319921696) (lf 614411)) (node (lf 102816082665643) (lf 102266124582956) (lf 102816082665643) (lf 102816082665643)) (node (lf 15101206733) (lf 9372026971011221946454) (lf 15101206733) (lf 15101206733)) (node (lf 17114734767) (lf 7674755336560062316552) (lf 17114734767) (lf 17114734767))) (node (node (lf 1543675923) (lf 16107266160) (lf 8560289140584953397286) (lf 1543675923)) (node (lf 16644571321) (lf 119859250413626) (lf 16644571321) (lf 16644571321)) (node (lf 122609976533143) (lf 1103473178237517846) (lf 122609976533143) (lf 122609976533143)) (node (lf 1121531563521802424) (lf 891813890684928012) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 120409073868947) (lf 1080990363466727526) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161584323) (lf 981886979388424246) (lf 14161584323) (lf 14161584323)) (node (lf 53332690001999) (lf 134704670638128) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277089) (lf 882806691967041556) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1204359) (lf 3408225) (lf 8191264178321450680342) (lf 1204359)) (node (lf 15235080355) (lf 139646432886824) (lf 15235080355) (lf 15235080355)) (node (lf 121510062301387) (lf 7896161338824648720460) (lf 121510062301387) (lf 121510062301387)) (node (lf 15638257831) (lf 6051252706886319079432) (lf 15638257831) (lf 15638257831))) (node (node (lf 95118293049477) (lf 116557292929064) (lf 7010510435711887654948) (lf 95118293049477)) (node (lf 3288702989) (lf 1116987273641377836) (lf 3288702989) (lf 3288702989)) (node (lf 14430150867) (lf 1144040757645852772) (lf 14430150867) (lf 14430150867)) (node (lf 16175145169) (lf 7305577262904345001996) (lf 16175145169) (lf 16175145169))) (node (node (lf 10182981046450943836164) (lf 131950455947318) (lf 118759604551728) (lf 10182981046450943836164)) (node (lf 855786745484361882) (lf 139650862661696) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526963769429) (lf 1103473178908606496) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162371) (lf 7969669061156398088212) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397517) (lf 102265050841116) (lf 88521223397517) (lf 88521223397517)) (node (lf 14295802051) (lf 1035940071326974006) (lf 14295802051) (lf 14295802051)) (node (lf 123710025162911) (lf 1103509464806129726) (lf 123710025162911) (lf 123710025162911)) (node (lf 3440941) (lf 7969903248337021779988) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 7969732114849716273178) (lf 2483134469)) (node (lf 1368103) (lf 1144019866924613672) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898083468) (lf 9371909876321398472788) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129454227497) (lf 7305649318299359805448) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1302673) (lf 954857684640038923) (lf 972878685588357156) (lf 1302673)) (node (lf 4228243499) (lf 7896161321232462676012) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522401300) (lf 134702523547656) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1859763) (lf 8559964867118130970636) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546408279781031942) (lf 1008911876090232843) (lf 936856486981271620) (lf 84023517546408279781031942)) (node (lf 96114251527134608856825886) (lf 136353669906516) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 52232909840411) (lf 1103490771363348516) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 7231844334202947633172) (lf 3293449) (lf 3293449))) (node (node (lf 4228128799) (lf 7896071240443822080028) (lf 4228128799) (lf 4228128799)) (node (lf 15503909063) (lf 1144050653250650166) (lf 15503909063) (lf 15503909063)) (node (lf 53332690018385) (lf 1103509466014089296) (lf 53332690018385) (lf 53332690018385)) (node (lf 3350935) (lf 8560009908611962896406) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73735) (lf 3424633) (lf 747685502295261216) (lf 73735)) (node (lf 26940786663461) (lf 1080981565829988392) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695943) (lf 981902373222563926) (lf 1695943) (lf 1695943)) (node (lf 1859755) (lf 999873890375565320) (lf 1859755) (lf 1859755))) (node (node (lf 3288473613) (lf 14228217940) (lf 855785095410728998) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 12482723894) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 47834326425623) (lf 1103492968776024076) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114800375) (lf 7674566187574735667212) (lf 17114800375) (lf 17114800375))) (node (node (lf 1261056276323024916) (lf 981902375571374166) (lf 7969930297422576746566) (lf 1261056276323024916)) (node (lf 1581121) (lf 126458870415456) (lf 1581121) (lf 1581121)) (node (lf 999919527894007962) (lf 1103509463195516966) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227927) (lf 8191093040436098662420) (lf 3227927) (lf 3227927))) (node (node (lf 14966579351) (lf 837764092583575592) (lf 14966579351) (lf 14966579351)) (node (lf 14564237449) (lf 9150593969139103825978) (lf 14564237449) (lf 14564237449)) (node (lf 123709622460577) (lf 5534689829625983565832) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375437) (lf 7969741119849947774998) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 286731) (lf 3539287) (lf 1044936278686892054) (lf 286731)) (node (lf 1008911880453079184) (lf 16107044904) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14698537163) (lf 8486484164185122619456) (lf 14698537163) (lf 14698537163)) (node (lf 1603338648727339044) (lf 7010438362724686807048) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1663115) (lf 10470121500) (lf 7969876233336327274528) (lf 1663115)) (node (lf 12550774955) (lf 117659287601196) (lf 12550774955) (lf 12550774955)) (node (lf 123709085556881) (lf 1144034160576069722) (lf 123709085556881) (lf 123709085556881)) (node (lf 2089167) (lf 8560262102494514708488) (lf 2089167) (lf 2089167))) (node (node (lf 10403094675) (lf 16644137080) (lf 891813892698193962) (lf 10403094675)) (node (lf 16644571321) (lf 131953878499386) (lf 16644571321) (lf 16644571321)) (node (lf 8191327264458147414166) (lf 1103489670912180246) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007261) (lf 7453376395475658784780) (lf 2007261) (lf 2007261))) (node (node (lf 8043618171440365453450) (lf 1144046255204073483) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15235342531) (lf 1116994970222805046) (lf 15235342531) (lf 15235342531)) (node (lf 69825498701855) (lf 134703329247300) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162407) (lf 999900282278887444) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3514795) (lf 8560262110191096102934) (lf 1335435)) (node (lf 1351717) (lf 963872580610506792) (lf 1351717) (lf 1351717)) (node (lf 121509793849485) (lf 8855392030659290234956) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577781959) (lf 7231844327605877866504) (lf 16577781959) (lf 16577781959))) (node (node (lf 6346382602072256233604) (lf 123154362794024) (lf 828755800930730020) (lf 6346382602072256233604)) (node (lf 130303739125901) (lf 837764095402262572) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698602707) (lf 9150666050922397696102) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 8191020978444014092300) (lf 811091) (lf 811091))) (node (node (lf 954848892909928580) (lf 139646432886795) (lf 972886377069330480) (lf 954848892909928580)) (node (lf 532525) (lf 123158993305676) (lf 532525) (lf 532525)) (node (lf 123709622509781) (lf 1103489671583268896) (lf 123709622509781) (lf 123709622509781)) (node (lf 3252619) (lf 6125012668180596998164) (lf 3252619) (lf 3252619))) (node (node (lf 121506572230797) (lf 117658213859356) (lf 121506572230797) (lf 121506572230797)) (node (lf 954875284410613892) (lf 117654455762998) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 140202699612375) (lf 1103503967650562116) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260721) (lf 8560262109091584475156) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630814725) (lf 3408241) (lf 7969759136447480545306) (lf 4630814725)) (node (lf 56628540137507) (lf 1117004865827602472) (lf 56628540137507) (lf 56628540137507)) (node (lf 6376005711) (lf 8855446078252865290324) (lf 6376005711) (lf 6376005711)) (node (lf 13282196222757368004648) (lf 8560027915313891016712) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1433739) (lf 1105974) (lf 7969885242734605287460) (lf 1433739)) (node (lf 1433771) (lf 8265105209906579554348) (lf 1433771) (lf 1433771)) (node (lf 121510599237781) (lf 1103492968507588616) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007253) (lf 7231817308207136849932) (lf 2007253) (lf 2007253))) (node (node (lf 117658348609670) (lf 1144019867529101376) (lf 936859785516154954) (lf 117658348609670)) (node (lf 106115691405471) (lf 14362116182) (lf 106115691405471) (lf 106115691405471)) (node (lf 1558295504352788506) (lf 1103503965503078436) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244301) (lf 8191075026037589147668) (lf 3244301) (lf 3244301))) (node (node (lf 6375596059) (lf 7896161312436369653788) (lf 6375596059) (lf 6375596059)) (node (lf 15637995717) (lf 8265006138411358617658) (lf 15637995717) (lf 15637995717)) (node (lf 1585320401457315920) (lf 5460866824533992112136) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195205) (lf 828752501456273430) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122439) (lf 3539321) (lf 7969741125347505913888) (lf 1122439)) (node (lf 57727649128487) (lf 1080987063388209192) (lf 57727649128487) (lf 57727649128487)) (node (lf 62128917192781) (lf 1008923970986836054) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941709) (lf 891813890416492552) (lf 1941709) (lf 1941709))) (node (node (lf 5435957257) (lf 14630838362) (lf 936849888703545382) (lf 5435957257)) (node (lf 1466419) (lf 14362001462) (lf 1466419) (lf 1466419)) (node (lf 122610110882003) (lf 1103464382010146836) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783959) (lf 8560027917512914272268) (lf 17114783959) (lf 17114783959))) (node (node (lf 50029725442067) (lf 1008926169741606923) (lf 8560262142076933308496) (lf 50029725442067)) (node (lf 106115691389089) (lf 15435874404) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832853149) (lf 1103490771766001706) (lf 14832853149) (lf 14832853149)) (node (lf 3424537) (lf 7231871355800711905300) (lf 3424537) (lf 3424537))) (node (node (lf 4362346525) (lf 1008900880973791272) (lf 4362346525) (lf 4362346525)) (node (lf 15638077577) (lf 1144016568390025274) (lf 15638077577) (lf 15638077577)) (node (lf 1013431976446263456) (lf 6124985639985762959368) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178833) (lf 7305676347593705472022) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548899) (lf 3473755) (lf 7969876227838769135638) (lf 548899)) (node (lf 2885984291) (lf 105557411676200) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921925) (lf 9150593972437638709312) (lf 44535388921925) (lf 44535388921925)) (node (lf 57731273252903) (lf 8191029983444245594120) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000833945388945089052676) (lf 94567060045864) (lf 7969930276531855818784) (lf 81000833945388945089052676)) (node (lf 6862972516324592599178) (lf 126455380754476) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16174948497) (lf 1117015860944076896) (lf 16174948497) (lf 16174948497)) (node (lf 1144046262184165550) (lf 5903624713299868942348) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 12013723795) (lf 112155286749195) (lf 7969885246033140170794) (lf 12013723795)) (node (lf 34638576050203) (lf 116561118134336) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798001593970114710) (lf 1103500666028621846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 210015244697694) (lf 5903633724897170210836) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 18143888236557) (lf 1008892084880736284) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042021443) (lf 1008911876090232886) (lf 55531042021443) (lf 55531042021443)) (node (lf 105785658228184424395685918) (lf 134704671424600) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309863) (lf 7674728321559367811092) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 3457381) (lf 6272613645666841002010) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 1144016568389681192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306155323533) (lf 9150566957436944203852) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908841) (lf 7969714090555602108424) (lf 1908841) (lf 1908841))) (node (node (lf 253969) (lf 131950455947304) (lf 101166076002340) (lf 253969)) (node (lf 129753983303820) (lf 8043645201829859950636) (lf 129753983303820) (lf 129753983303820)) (node (lf 14698569875) (lf 1103458883646619656) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 6272568601973985820684) (lf 2023669) (lf 2023669))) (node (node (lf 116558702747780) (lf 1080966172666970123) (lf 999917870841004080) (lf 116558702747780)) (node (lf 1564735) (lf 136353133035596) (lf 1564735) (lf 1564735)) (node (lf 136904298930391) (lf 1103503965234642976) (lf 136904298930391) (lf 136904298930391)) (node (lf 3482023) (lf 7305604288900155785236) (lf 3482023) (lf 3482023))) (node (node (lf 720662262378037388) (lf 126454307012636) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027736546106338197510) (lf 123152013983798) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140202699579551) (lf 1103500669249847366) (lf 140202699579551) (lf 140202699579551)) (node (lf 3408183) (lf 6051252714582900473878) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221568645) (lf 3506545) (lf 7674701303260138422298) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 116554944118824) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027448523) (lf 1080980466318475348) (lf 14027448523) (lf 14027448523)) (node (lf 16175145191) (lf 7969741112153366380552) (lf 16175145191) (lf 16175145191))) (node (node (lf 1695879) (lf 12482723851) (lf 8191327236412815376420) (lf 1695879)) (node (lf 26941189365801) (lf 8486511174787770613804) (lf 26941189365801) (lf 26941189365801)) (node (lf 9002984002601856041108) (lf 1103509461182251016) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147479) (lf 7969687071156861091852) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972877333) (lf 1144026463994478603) (lf 999917876880851032) (lf 5972877333)) (node (lf 140200551866543) (lf 139652339056726) (lf 140200551866543) (lf 140200551866543)) (node (lf 122610245066955) (lf 134702523793446) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162383) (lf 738671705970737172) (lf 3162383) (lf 3162383))) (node (node (lf 10805829787) (lf 8486511165991677591580) (lf 10805829787) (lf 10805829787)) (node (lf 14027382921) (lf 7822338323837052616762) (lf 14027382921) (lf 14027382921)) (node (lf 1585320401054597152) (lf 6124949611188743929864) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211591) (lf 7969732112650693017622) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122313) (lf 3359103) (lf 882793492458635296) (lf 1122313)) (node (lf 57727112224777) (lf 136347495727144) (lf 57727112224777) (lf 57727112224777)) (node (lf 12396716465226540220432) (lf 9371954913417183887446) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 15906480301) (lf 999900281473581064) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731940489) (lf 15033524320) (lf 7969849215037097885734) (lf 9731940489)) (node (lf 12550824083) (lf 15435874358) (lf 12550824083) (lf 12550824083)) (node (lf 135804653084887) (lf 134700106907668) (lf 135804653084887) (lf 135804653084887)) (node (lf 206716307161192) (lf 8560036924712169029644) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 85232590957989897410068490) (lf 1035951068658057312) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953567392) (lf 131956831289446) (lf 12953567392) (lf 12953567392)) (node (lf 14832804045) (lf 1103503965905731626) (lf 14832804045) (lf 14832804045)) (node (lf 3195163) (lf 8191102047635353419796) (lf 3195163) (lf 3195163))) (node (node (lf 87046201075363972919820304) (lf 1116987273641295912) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1044949476048404616) (lf 8043699256020504772672) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 6778806339) (lf 7231790284410349322248) (lf 6778806339) (lf 6778806339)) (node (lf 3293521) (lf 882787994900496406) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1204357) (lf 3277151) (lf 7969885235038023893014) (lf 1204357)) (node (lf 12013838499) (lf 6711328808) (lf 12013838499) (lf 12013838499)) (node (lf 1495239061920104516) (lf 8855473088855513284672) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 13208400238713586106406) (lf 6125012661583527231496) (lf 13208400238713586106406) (lf 13208400238713586106406))) (node (node (lf 112709673787525) (lf 1138728) (lf 8560289137286418513952) (lf 112709673787525)) (node (lf 3020251173) (lf 837764092583657516) (lf 3020251173) (lf 3020251173)) (node (lf 5839167571) (lf 9372026976508780085344) (lf 5839167571) (lf 5839167571)) (node (lf 202317723664432) (lf 666609713886167052) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 7748434236364146507923) (lf 123154362794038) (lf 104465953177648) (lf 7748434236364146507923)) (node (lf 104466155454634) (lf 12885721152) (lf 104466155454634) (lf 104466155454634)) (node (lf 5973401685) (lf 1103496268250480666) (lf 5973401685) (lf 5973401685)) (node (lf 17114783967) (lf 828744804740546580) (lf 17114783967) (lf 17114783967))) (node (node (lf 18143888187405) (lf 7527046286976412385308) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953868503918561476612) (lf 1144019866924613686) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 140202833862875) (lf 1103490773108179006) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162411) (lf 7969885233938512265236) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409359877) (lf 3408231) (lf 7969714100451206758426) (lf 1409359877)) (node (lf 94569074278532) (lf 981890277923356712) (lf 94569074278532) (lf 94569074278532)) (node (lf 8117504253868195217548) (lf 8265105231896812109908) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66528037642343) (lf 6272631650169745866760) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 647215) (lf 139646432772107) (lf 1044925280483147812) (lf 647215)) (node (lf 3288719403) (lf 8043699245025388494892) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 1103469878763061256) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023651) (lf 7453160222693544607756) (lf 2023651) (lf 2023651))) (node (node (lf 3691241495) (lf 954868679756480523) (lf 936853188446388286) (lf 3691241495)) (node (lf 69823216705591) (lf 123159530176596) (lf 69823216705591) (lf 69823216705591)) (node (lf 16711885013) (lf 134701180649508) (lf 16711885013) (lf 16711885013)) (node (lf 3178761) (lf 6125039689778361270292) (lf 3178761) (lf 3178761))) (node (node (lf 990879889489035404) (lf 864776894657511452) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13893165251) (lf 139646433263670) (lf 13893165251) (lf 13893165251)) (node (lf 9371954918371161129118) (lf 1103500669518282826) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244349) (lf 7231844335302459260950) (lf 3244349) (lf 3244349)))) (node (node (node (lf 11074183301) (lf 3473779) (lf 7674584212968361459744) (lf 11074183301)) (node (lf 1035923583015338118) (lf 1144030862041055272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198023) (lf 9371981933915436531796) (lf 13893198023) (lf 13893198023)) (node (lf 1941707) (lf 7969759126551875895304) (lf 1941707) (lf 1941707))) (node (node (lf 7600842271574581133446) (lf 13690830859) (lf 101166210220070) (lf 7600842271574581133446)) (node (lf 35737416605737) (lf 1144008871808630828) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775721031) (lf 1103475376589717516) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800631) (lf 720652909414711308) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214764553) (lf 1035944471588290644) (lf 8560262132181328658494) (lf 2214764553)) (node (lf 1144019871287689374) (lf 131956025983066) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 999920078253867210) (lf 1103492970520854566) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293455) (lf 7305649324896429572116) (lf 3293455) (lf 3293455))) (node (node (lf 10671579287) (lf 1116978477548732444) (lf 10671579287) (lf 10671579287)) (node (lf 14564335813) (lf 963872581550260282) (lf 14564335813) (lf 14564335813)) (node (lf 123710025179297) (lf 7231754255613330292744) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162443) (lf 828753600967917590) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1138699) (lf 3473791) (lf 1044923081459892256) (lf 1138699)) (node (lf 1400875) (lf 1144040757645852712) (lf 1400875) (lf 1400875)) (node (lf 123709085573325) (lf 1144031961552814166) (lf 123709085573325) (lf 123709085573325)) (node (lf 1974447) (lf 7674728314962298044424) (lf 1974447) (lf 1974447))) (node (node (lf 14026940553) (lf 15436144742) (lf 7969930279830390702118) (lf 14026940553)) (node (lf 11437512784544503578662) (lf 105565599039546) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804250415255) (lf 1103496267847827476) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775325369) (lf 101164465389580) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 120407060603027) (lf 126452897726564) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033730115) (lf 139654083887216) (lf 5033730115) (lf 5033730115)) (node (lf 1826911) (lf 134703328297008) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 7969759133148945661972) (lf 3326235) (lf 3326235))) (node (node (lf 106113677893777) (lf 12885426216) (lf 106113677893777) (lf 106113677893777)) (node (lf 1663051) (lf 9371864829330008408128) (lf 1663051) (lf 1663051)) (node (lf 1892579) (lf 8559955857719852957704) (lf 1892579) (lf 1892579)) (node (lf 3424597) (lf 999881586956959766) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 286725) (lf 3408215) (lf 936849887629803542) (lf 286725)) (node (lf 1008894837821505680) (lf 15033172008) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 120410282221763) (lf 9371909865326282195008) (lf 120410282221763) (lf 120410282221763)) (node (lf 57731139264581) (lf 6272568599774962565128) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1155211) (lf 10469212167) (lf 999900283084193824) (lf 1155211)) (node (lf 11745468587) (lf 105564659515436) (lf 11745468587) (lf 11745468587)) (node (lf 16174948557) (lf 1008926170010091610) (lf 16174948557) (lf 16174948557)) (node (lf 2089191) (lf 7969930263337716285448) (lf 2089191) (lf 2089191))) (node (node (lf 1812111379) (lf 16643981319) (lf 101166478655530) (lf 1812111379)) (node (lf 16644571321) (lf 123157785346106) (lf 16644571321) (lf 16644571321)) (node (lf 135804653068439) (lf 134700241125398) (lf 135804653068439) (lf 135804653068439)) (node (lf 9187586568371679461560) (lf 936849886958714892) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6862900449933387776138) (lf 1117019160485757030) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235326147) (lf 1008908577555300406) (lf 15235326147) (lf 15235326147)) (node (lf 69825498701911) (lf 134705073340464) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195173) (lf 891813891221798932) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335431) (lf 3440993) (lf 7969930271034297679894) (lf 1335431)) (node (lf 12013887651) (lf 864793387331960872) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082829) (lf 8043735291414593568844) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108608413863) (lf 6125039683181291503624) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112710479093893) (lf 116557561364520) (lf 7305658340891777351716) (lf 112710479093893)) (node (lf 11068262641749675245580) (lf 1144008871808253996) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698586323) (lf 1117024657037197412) (lf 14698586323) (lf 14698586323)) (node (lf 132506990739664) (lf 7453151215494289850380) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 117108525670547) (lf 131948911968267) (lf 122058139484208) (lf 117108525670547)) (node (lf 532539) (lf 116561923440716) (lf 532539) (lf 532539)) (node (lf 6510288981) (lf 134700912214048) (lf 6510288981) (lf 6510288981)) (node (lf 3187075) (lf 8191029990041315360788) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682651) (lf 105563585773596) (lf 121506840682651) (lf 121506840682651)) (node (lf 14295867589) (lf 1144026463994478646) (lf 14295867589) (lf 14295867589)) (node (lf 140202833862863) (lf 1103490773510832196) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178801) (lf 7969930269934786052116) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630618117) (lf 3342697) (lf 828753601236353050) (lf 4630618117)) (node (lf 56627600613411) (lf 963882476215304232) (lf 56627600613411) (lf 56627600613411)) (node (lf 1695823) (lf 9150566961834990714964) (lf 1695823) (lf 1695823)) (node (lf 66527500738601) (lf 7453223270889304653832) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1433745) (lf 94567328940076) (lf 1044936279626416164) (lf 1433745)) (node (lf 4228243495) (lf 8265096202707324796972) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530437) (lf 1103486371437723656) (lf 119311307530437) (lf 119311307530437)) (node (lf 1728691) (lf 6051225687487578062860) (lf 1728691) (lf 1728691))) (node (node (lf 86871553228934) (lf 1035933476472012864) (lf 909835988728627270) (lf 86871553228934)) (node (lf 96114251527134608588390430) (lf 139652204838996) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1558297154224275530) (lf 1103492970386636836) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326217) (lf 7305631310497920057364) (lf 3326217) (lf 3326217))) (node (node (lf 6375612447) (lf 8486367050803601473564) (lf 6375612447) (lf 6375612447)) (node (lf 8486466157489704943750) (lf 7527136375461634375738) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 53332690018337) (lf 1103503968992739416) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473729) (lf 6125057705276382412822) (lf 3473729) (lf 3473729)))) (node (node (node (lf 188423) (lf 3449251) (lf 828753601639006240) (lf 188423)) (node (lf 22542605918217) (lf 1117010363385823272) (lf 22542605918217) (lf 22542605918217)) (node (lf 1827023) (lf 8486484176279750525014) (lf 1827023) (lf 1827023)) (node (lf 1663147) (lf 1044909887320358920) (lf 1663147) (lf 1663147))) (node (node (lf 5435957261) (lf 14362402902) (lf 882806693175001126) (lf 5435957261)) (node (lf 91882494582086001678942224) (lf 12885426230) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232641372183) (lf 1103496267310956556) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130791) (lf 7969714092754625363980) (lf 16712130791) (lf 16712130791))) (node (node (lf 1261056276323024904) (lf 1035945571099918422) (lf 8191327255104513048646) (lf 1261056276323024904)) (node (lf 35738356162593) (lf 131956428636256) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305051) (lf 134701583302698) (lf 15101305051) (lf 15101305051)) (node (lf 3277079) (lf 8560027921910960783380) (lf 3277079) (lf 3277079))) (node (node (lf 14966841503) (lf 918828887084204072) (lf 14966841503) (lf 14966841503)) (node (lf 15637979273) (lf 9371954898024021098554) (lf 15637979273) (lf 15637979273)) (node (lf 1013431976714764496) (lf 5682263782215928414216) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3391821) (lf 8191102048734865047574) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548875) (lf 3359067) (lf 7969849206241004863510) (lf 548875)) (node (lf 1008911880453062800) (lf 16643981352) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14698504387) (lf 8855419045659984740416) (lf 14698504387) (lf 14698504387)) (node (lf 1603336999258325028) (lf 7231799291609604079624) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1155085) (lf 954848888546885643) (lf 7453376406470775062560) (lf 1155085)) (node (lf 11745452195) (lf 119858310889516) (lf 11745452195) (lf 11745452195)) (node (lf 132505178579089) (lf 9371981937213971415130) (lf 132505178579089) (lf 132505178579089)) (node (lf 2089135) (lf 8560289124092278980616) (lf 2089135) (lf 2089135))) (node (node (lf 12013707411) (lf 17046757502) (lf 972878685991010346) (lf 12013707411)) (node (lf 1531963) (lf 136351925076026) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571222) (lf 1103490770423824406) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1941725) (lf 7969885229540465754124) (lf 1941725) (lf 1941725))) (node (node (lf 8043618172539877081226) (lf 1144050653854679160) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161633475) (lf 918839882200645686) (lf 14161633475) (lf 14161633475)) (node (lf 69825364451415) (lf 134703463465030) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211559) (lf 1044936278552674324) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3375461) (lf 8560289131788860375062) (lf 1597579)) (node (lf 55528357404707) (lf 981886979388424232) (lf 55528357404707) (lf 55528357404707)) (node (lf 130305886871693) (lf 9150539935839179931724) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781927) (lf 7305631303900850290696) (lf 16577781927) (lf 16577781927))) (node (node (lf 7526974222789667537028) (lf 9060515880) (lf 7010528450110397169700) (lf 7526974222789667537028)) (node (lf 130303739076749) (lf 9371783753541599313964) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134467) (lf 9372026979807314968678) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 8559955859918876213260) (lf 811059) (lf 811059))) (node (node (lf 116558702747794) (lf 918836583665713163) (lf 999907975236206640) (lf 116558702747794)) (node (lf 532509) (lf 13691027532) (lf 532509) (lf 532509)) (node (lf 14564384981) (lf 1103490771094913056) (lf 14564384981) (lf 14564384981)) (node (lf 3293443) (lf 6272586620770541846548) (lf 3293443) (lf 3293443))) (node (node (lf 88521223348365) (lf 119857237147676) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 1144031961552699446) (lf 1630279) (lf 1630279)) (node (lf 122610245099679) (lf 1103509465208782916) (lf 122610245099679) (lf 122610245099679)) (node (lf 3309873) (lf 8560289130689348747284) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9463472261) (lf 3441009) (lf 8191120065332397817882) (lf 9463472261)) (node (lf 56628540203047) (lf 1144026463994478632) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302214727) (lf 9150593983432754987092) (lf 5302214727) (lf 5302214727)) (node (lf 13282196226605860044840) (lf 747672308155727880) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1695883) (lf 442379) (lf 7969903257133114802212) (lf 1695883)) (node (lf 12819226791) (lf 963864884968865836) (lf 12819226791) (lf 12819226791)) (node (lf 119311307415701) (lf 1103496267042521096) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 7305604284502109274124) (lf 2023543) (lf 2023543))) (node (node (lf 963857191810515078) (lf 981896874993221643) (lf 972891881070067792) (lf 963857191810515078)) (node (lf 140200686117051) (lf 126458199326806) (lf 140200686117051) (lf 140200686117051)) (node (lf 122610379350219) (lf 1103509463061299236) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260685) (lf 8560009907512451268628) (lf 3260685) (lf 3260685))) (node (node (lf 4228112407) (lf 8043735265026314502172) (lf 4228112407) (lf 4228112407)) (node (lf 13356277897) (lf 864793389747929146) (lf 13356277897) (lf 13356277897)) (node (lf 12986944728738332016672) (lf 5682227753418909384712) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3227973) (lf 7231862349700968775702) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1237127) (lf 3187075) (lf 8191102054232423186464) (lf 1237127)) (node (lf 57727112241161) (lf 1117015860944044072) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750395921) (lf 8486511197877514797142) (lf 53331750395921) (lf 53331750395921)) (node (lf 1941677) (lf 909828288926007304) (lf 1941677) (lf 1941677))) (node (node (lf 3288604689) (lf 14630469643) (lf 972878685722574886) (lf 3288604689)) (node (lf 3959873587) (lf 14630469686) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748167) (lf 1103469879568367636) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 747674507178983436) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738724379) (lf 1080983764853276683) (lf 8560289163674697580624) (lf 50031738724379)) (node (lf 106115624272032) (lf 16107044964) (lf 106115624272032) (lf 106115624272032)) (node (lf 15101305045) (lf 1103492970789290026) (lf 15101305045) (lf 15101305045)) (node (lf 3490073) (lf 7305658332095684329492) (lf 3490073) (lf 3490073))) (node (node (lf 6509830173) (lf 94564711235624) (lf 6509830173) (lf 6509830173)) (node (lf 15638143113) (lf 9371981919621785370682) (lf 15638143113) (lf 15638143113)) (node (lf 1013430876934635680) (lf 666607514862911496) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211601) (lf 7674611229068567592982) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 8560172038198548529174) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 116553870131240) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921869) (lf 9371954901322555981888) (lf 44535388921869) (lf 44535388921869)) (node (lf 56631493189671) (lf 8559964864919107715080) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 81000834017446539126980612) (lf 94567328481320) (lf 8560226086891635212320) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 131952938975276) (lf 1417261) (lf 1417261)) (node (lf 132506252353681) (lf 1144037459110953056) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974385) (lf 6051198665889813790732) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 116557292929078) (lf 7969903260431649685546) (lf 14161207443)) (node (lf 105015911276699) (lf 117660629778496) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777753) (lf 1103503964563554326) (lf 1777753) (lf 1777753)) (node (lf 210015244697662) (lf 6051207677487115059220) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 15944730714125) (lf 85768618180636) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 105559827677238) (lf 55531042086981) (lf 55531042086981)) (node (lf 105785658223678075989245982) (lf 134705074077790) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326247) (lf 7969876226739257507860) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3506533) (lf 7231844337501482516506) (lf 7158066364012550996100)) (node (lf 10773348921001831055364) (lf 918839882200645672) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 121509793800333) (lf 9150593979034708475980) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454243941) (lf 8191075019440519381000) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 647185) (lf 136348502523944) (lf 855774093315014692) (lf 647185)) (node (lf 1062944631225090188) (lf 8486367059599694495788) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8043744303020015894674) (lf 1103463281693196296) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007267) (lf 675616913140924428) (lf 2007267) (lf 2007267))) (node (node (lf 1237015) (lf 1144016568994218042) (lf 882809992917844030) (lf 1237015)) (node (lf 35738356244535) (lf 139651667968076) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711885015) (lf 1103509462792863776) (lf 16711885015) (lf 16711885015)) (node (lf 3514795) (lf 7674539170375017906196) (lf 3514795) (lf 3514795))) (node (node (lf 990879889489084564) (lf 131951865233436) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12027736550504384708614) (lf 1144037459110920246) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9371954918371161194702) (lf 1103503967784779846) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3424567) (lf 6125039690877872898070) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000375941) (lf 3359091) (lf 6125057710773940551712) (lf 10000375941)) (node (lf 88859811120685952419553286) (lf 1035944469373550632) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027448519) (lf 1117009263874310228) (lf 14027448519) (lf 14027448519)) (node (lf 16712016103) (lf 8191102041038283653128) (lf 16712016103) (lf 16712016103))) (node (node (lf 1433759) (lf 12483387450) (lf 8560262117887677497380) (lf 1433759)) (node (lf 35737416622125) (lf 9150593961442522431532) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002017000365523092) (lf 1103463281961631756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147447) (lf 6051252709085342334988) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214780937) (lf 963886877550231636) (lf 1044953873154637912) (lf 2214780937)) (node (lf 140200551866527) (lf 123159932829786) (lf 140200551866527) (lf 140200551866527)) (node (lf 122610245066907) (lf 1103486373450989606) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 828752501322055700) (lf 3211535) (lf 3211535))) (node (node (lf 10805829783) (lf 9371954881531346681884) (lf 10805829783) (lf 10805829783)) (node (lf 15638143175) (lf 918836585276473402) (lf 15638143175) (lf 15638143175)) (node (lf 123710025212113) (lf 6272523563778688778248) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227975) (lf 8191093041535610290198) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2751537157) (lf 3383707) (lf 891800691847594016) (lf 2751537157)) (node (lf 57727649128457) (lf 139646433263656) (lf 57727649128457) (lf 57727649128457)) (node (lf 12396716473473078771728) (lf 1035945568885309526) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1974503) (lf 1044936277747367944) (lf 1974503) (lf 1974503))) (node (node (lf 10805715085) (lf 1106020) (lf 8560145025396877279270) (lf 10805715085)) (node (lf 102266595197074) (lf 16107044918) (lf 102266595197074) (lf 102266595197074)) (node (lf 122610110881943) (lf 134702523645972) (lf 122610110881943) (lf 122610110881943)) (node (lf 206716307161176) (lf 828755799320117260) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 102815008792731) (lf 1080987063388209163) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953518240) (lf 136354877866086) (lf 12953518240) (lf 12953518240)) (node (lf 14832803997) (lf 1103509463463952426) (lf 14832803997) (lf 14832803997)) (node (lf 3244315) (lf 8560036929110215540756) (lf 3244315) (lf 3244315))) (node (node (lf 106113677910173) (lf 1144008871808172072) (lf 106113677910173) (lf 106113677910173)) (node (lf 1044953874094915720) (lf 8265060184905422045248) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 6778806307) (lf 7674512142180183867400) (lf 6778806307) (lf 6778806307)) (node (lf 3342673) (lf 891795194289455126) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 8191246163922941165590) (lf 1335429)) (node (lf 15235063971) (lf 126450682740776) (lf 15235063971) (lf 15235063971)) (node (lf 1495239061920104460) (lf 9371981922920320254016) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15638257891) (lf 693629112627183624) (lf 15638257891) (lf 15638257891))) (node (node (lf 95118293082253) (lf 9060139048) (lf 6272640672762163413028) (lf 95118293082253)) (node (lf 24741897609229) (lf 864785690750533676) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 9372063005305799114848) (lf 6107603027) (lf 6107603027)) (node (lf 1657386792259289136) (lf 828743704692031500) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1220629) (lf 9060515894) (lf 108863999754288) (lf 1220629)) (node (lf 104466155454618) (lf 126456722931776) (lf 104466155454618) (lf 104466155454618)) (node (lf 66526963769431) (lf 1103500666297057306) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783935) (lf 7010438369321756573716) (lf 17114783935) (lf 17114783935))) (node (node (lf 2214830093) (lf 7822194192156302082076) (lf 2214830093) (lf 2214830093)) (node (lf 11953940561512599404548) (lf 954875276826345526) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123710025195679) (lf 1103496270666399806) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195179) (lf 8191246162823429537812) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483101701) (lf 3424615) (lf 6125057707475405668378) (lf 2483101701)) (node (lf 11074289796) (lf 1008911876090232872) (lf 11074289796) (lf 11074289796)) (node (lf 8707800064226900869260) (lf 963886875201421396) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129454243881) (lf 738665108900970504) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 81605370723245044590002182) (lf 11543830572) (lf 855785095276511268) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 8265060173910305767468) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522516036) (lf 1103472077786349576) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023635) (lf 7674521151578461880332) (lf 2023635) (lf 2023635))) (node (node (lf 5838725143) (lf 963875882433953856) (lf 972881985465417790) (lf 5838725143)) (node (lf 69823216672815) (lf 14227898452) (lf 69823216672815) (lf 69823216672815)) (node (lf 16711950553) (lf 134702523777060) (lf 16711950553) (lf 16711950553)) (node (lf 3211529) (lf 6272613642368306118676) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 85768618295324) (lf 1302559) (lf 1302559)) (node (lf 14430036163) (lf 1080990361923141686) (lf 14430036163) (lf 14430036163)) (node (lf 9371954918370892693662) (lf 1103509465611436106) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3211583) (lf 7674566193072293806102) (lf 3211583) (lf 3211583)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 7969732118148251156512) (lf 13221666949)) (node (lf 126455045701766) (lf 1008923970718318632) (lf 126455045701766) (lf 126455045701766)) (node (lf 14966972619) (lf 9150666041026793046100) (lf 14966972619) (lf 14966972619)) (node (lf 1941675) (lf 101164196954120) (lf 1941675) (lf 1941675))) (node (node (lf 1187857) (lf 13691347020) (lf 891803990382477350) (lf 1187857)) (node (lf 62125695672361) (lf 8855473077860397006892) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775720983) (lf 134699570036748) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 7231844329804901122060) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972959253) (lf 1117009264881107028) (lf 7969930296323065118788) (lf 5972959253)) (node (lf 9371810785588751483038) (lf 136354072559706) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 999920078253867162) (lf 1103496269055787046) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326223) (lf 7453223277486374420500) (lf 3326223) (lf 3326223))) (node (node (lf 12819095707) (lf 1144000075715608604) (lf 12819095707) (lf 12819095707)) (node (lf 15638077637) (lf 9371909862027747311674) (lf 15638077637) (lf 15638077637)) (node (lf 123710025113761) (lf 7453115184498247565320) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195211) (lf 7231871356900223533078) (lf 3195211) (lf 3195211)))) (node (node (node (lf 106507) (lf 3506559) (lf 855785095008075808) (lf 106507)) (node (lf 90067113590792198824411146) (lf 1117024657037197352) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 132505178595533) (lf 8855473100950141190230) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114734823) (lf 8560172030501967134728) (lf 17114734823) (lf 17114734823))) (node (node (lf 14027071633) (lf 15435874315) (lf 8560226090190170095654) (lf 14027071633)) (node (lf 11437512784544503578646) (lf 112162668904506) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122609976631495) (lf 1103500665894404116) (lf 122609976631495) (lf 122609976631495)) (node (lf 136904835801273) (lf 936825693676109836) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 120409073885339) (lf 136348502524004) (lf 120409073885339) (lf 120409073885339)) (node (lf 5033746499) (lf 139654620758136) (lf 5033746499) (lf 5033746499)) (node (lf 53332690034775) (lf 134703462531120) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440925) (lf 101165002260500) (lf 3440925) (lf 3440925))) (node (node (lf 123705863938193) (lf 13690830888) (lf 123705863938193) (lf 123705863938193)) (node (lf 99739700883462732043010058) (lf 8486457142587358347328) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15504007363) (lf 5682272789415183171592) (lf 15504007363) (lf 15504007363)) (node (lf 3473749) (lf 1044917583901753366) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 548869) (lf 3424599) (lf 972878684648833046) (lf 548869)) (node (lf 1008911880453079196) (lf 819240) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13758980291) (lf 8265123235300205346880) (lf 13758980291) (lf 13758980291)) (node (lf 57731139018789) (lf 675614714117668872) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1269899) (lf 10470088732) (lf 1044936279357980704) (lf 1269899)) (node (lf 102815948431523) (lf 112161729380396) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027432081) (lf 8486511200076538052698) (lf 14027432081) (lf 14027432081)) (node (lf 1892559) (lf 8560226073697495678984) (lf 1892559) (lf 1892559))) (node (node (lf 1812127763) (lf 16644104312) (lf 972870983906361386) (lf 1812127763)) (node (lf 2031801) (lf 12483067962) (lf 2031801) (lf 2031801)) (node (lf 135804116066455) (lf 134702523662358) (lf 135804116066455) (lf 135804116066455)) (node (lf 1121530463204868280) (lf 7969849200743446724620) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 8043492070650799079562) (lf 1117019160754192486) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624729795) (lf 102261292744758) (lf 13624729795) (lf 13624729795)) (node (lf 53332690001951) (lf 134705744511024) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227941) (lf 936849887495585812) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597575) (lf 3473761) (lf 8560226081394077073430) (lf 1597575)) (node (lf 15235113123) (lf 918836583665713192) (lf 15235113123) (lf 15235113123)) (node (lf 121509793849541) (lf 8265096220299510841420) (lf 121509793849541) (lf 121509793849541)) (node (lf 15504007367) (lf 720650710391455752) (lf 15504007367) (lf 15504007367))) (node (node (lf 112711552835717) (lf 117656804573224) (lf 7969741127546529169444) (lf 112711552835717)) (node (lf 95119232770189) (lf 7084387488397454164012) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 1144046255204073572) (lf 14295916739) (lf 14295916739)) (node (lf 974947) (lf 7674512144379207122956) (lf 974947) (lf 974947))) (node (node (lf 117108525670533) (lf 136348502523958) (lf 127555697705008) (lf 117108525670533)) (node (lf 483373) (lf 117661435084876) (lf 483373) (lf 483373)) (node (lf 8120901717) (lf 134702523744288) (lf 8120901717) (lf 8120901717)) (node (lf 3195139) (lf 8559964871516177481748) (lf 3195139) (lf 3195139))) (node (node (lf 86322065875085) (lf 112160655638556) (lf 86322065875085) (lf 86322065875085)) (node (lf 13758931077) (lf 1035944469373550646) (lf 13758931077) (lf 13758931077)) (node (lf 140202833862815) (lf 1103496271069052996) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211569) (lf 8560226080294565445652) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 7969741122048971030554) (lf 2483200005)) (node (lf 56628003282983) (lf 1008918473160097832) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436465227) (lf 1008922871475208276) (lf 5436465227) (lf 5436465227)) (node (lf 66528037642281) (lf 7674584199774221926408) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1695889) (lf 1116987274648551468) (lf 7969876235535350530084) (lf 1695889)) (node (lf 11745452199) (lf 8855392013067104190508) (lf 11745452199) (lf 11745452199)) (node (lf 121510330785989) (lf 1103489669972656136) (lf 121510330785989) (lf 121510330785989)) (node (lf 1108019663920054450) (lf 6125012663782550487052) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 963857191810515078) (lf 1080969471201902603) (lf 936857586492899398) (lf 963857191810515078)) (node (lf 96114251522628260181950494) (lf 119861129461846) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1558297154224275482) (lf 1103496268921569316) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178765) (lf 7674566191972782178324) (lf 3178765) (lf 3178765))) (node (node (lf 2080595991) (lf 9371810766343270563868) (lf 2080595991) (lf 2080595991)) (node (lf 14027382981) (lf 7896071256936496496698) (lf 14027382981) (lf 14027382981)) (node (lf 53332689952801) (lf 1103509466550960216) (lf 53332689952801) (lf 53332689952801)) (node (lf 3547567) (lf 6272631657866327261206) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 3473785) (lf 7231871362397781671968) (lf 319495)) (node (lf 57727112241189) (lf 1080983764853276712) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712209) (lf 8855419057754612645974) (lf 1712209) (lf 1712209)) (node (lf 129757540335786) (lf 855785093397463048) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 2214731785) (lf 14362001419) (lf 891813892429758502) (lf 2214731785)) (node (lf 91882494649641645491191824) (lf 13690830902) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 103367511432038939215151126) (lf 1103500665357533196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130775) (lf 828752500785184780) (lf 16712130775) (lf 16712130775))) (node (node (lf 1261056276323008520) (lf 1117010364392734806) (lf 8560262136579375169606) (lf 1261056276323008520)) (node (lf 4362477601) (lf 136354475212896) (lf 4362477601) (lf 4362477601)) (node (lf 14832853205) (lf 134702523826218) (lf 14832853205) (lf 14832853205)) (node (lf 3293463) (lf 747678905225494548) (lf 3293463) (lf 3293463))) (node (node (lf 1318945) (lf 954857684640038952) (lf 1318945) (lf 1318945)) (node (lf 15638143185) (lf 1080966172667314234) (lf 15638143185) (lf 15638143185)) (node (lf 1013431976714764448) (lf 5903624711100845686792) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3457357) (lf 8560036930209727168534) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 7453367393773962166294) (lf 286739)) (node (lf 1335331) (lf 17046683688) (lf 1335331) (lf 1335331)) (node (lf 8043708269824413548682) (lf 8486511185782886891584) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1603338648727093284) (lf 7674521149379438624776) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 42334217805837) (lf 85771235917852) (lf 7674737335355692335136) (lf 42334217805837)) (node (lf 12550791339) (lf 123156845821996) (lf 12550791339) (lf 12550791339)) (node (lf 16175079633) (lf 9372026973210245202010) (lf 16175079633) (lf 16175079633)) (node (lf 17114652879) (lf 5534689831825006821388) (lf 17114652879) (lf 17114652879))) (node (node (lf 14161191059) (lf 17046683659) (lf 7969876238833885413418) (lf 14161191059)) (node (lf 4228341787) (lf 139650460008506) (lf 4228341787) (lf 4228341787)) (node (lf 9076770979996205891734) (lf 1103492969447112726) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16376496348) (lf 7969903243938975268876) (lf 16376496348) (lf 16376496348))) (node (node (lf 1286173) (lf 10469310492) (lf 1286173) (lf 1286173)) (node (lf 8338874188302428700867) (lf 963875879145439286) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 105784551419033653416149022) (lf 134703731900490) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227943) (lf 7969849205141493235732) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3391845) (lf 6051252716781923729434) (lf 1335443)) (node (lf 55528357437477) (lf 102261292744744) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912724033677) (lf 8265105227498765598796) (lf 114912724033677) (lf 114912724033677)) (node (lf 15503777959) (lf 7453205256490795139080) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046280383705464964) (lf 6711214091) (lf 7969759141945038684196) (lf 7527046280383705464964)) (node (lf 95119165653132) (lf 7527136367765052981292) (lf 95119165653132) (lf 95119165653132)) (node (lf 14430134419) (lf 9372063008604333998182) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 6051207673089068548108) (lf 679987) (lf 679987))) (node (node (lf 116558232961156) (lf 954865381221548043) (lf 972888576092618800) (lf 116558232961156)) (node (lf 368669) (lf 126457528238156) (lf 368669) (lf 368669)) (node (lf 136903762043093) (lf 1103492970118201376) (lf 136903762043093) (lf 136903762043093)) (node (lf 3318163) (lf 693635709696950292) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682637) (lf 123155772080156) (lf 121506840682637) (lf 121506840682637)) (node (lf 56630687883331) (lf 1035947767908483126) (lf 56630687883331) (lf 56630687883331)) (node (lf 140202699612367) (lf 1103492972668338246) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326257) (lf 7969687076654419230742) (lf 3326257) (lf 3326257)))) (node (node (node (lf 10000343173) (lf 3457393) (lf 101165404913690) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 963886874261880872) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6375989323) (lf 9371954912317672259668) (lf 6375989323) (lf 6375989323)) (node (lf 13282196226605860028456) (lf 828753600028393480) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1302663) (lf 1138742) (lf 7969930278730879074340) (lf 1302663)) (node (lf 1433767) (lf 8855401020266358947884) (lf 1433767) (lf 1433767)) (node (lf 9003002018649834406084) (lf 1103500665089097736) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523817079) (lf 7453178237092054122508) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214780949) (lf 1008918473160097803) (lf 999913478834339920) (lf 2214780949)) (node (lf 140200686117039) (lf 131955757547606) (lf 140200686117039) (lf 140200686117039)) (node (lf 122610379350171) (lf 1103475378334548006) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293453) (lf 6125057704176870785044) (lf 3293453) (lf 3293453))) (node (node (lf 6375596055) (lf 8043744272225569259548) (lf 6375596055) (lf 6375596055)) (node (lf 14564335815) (lf 8486367067296275890234) (lf 14564335815) (lf 14564335815)) (node (lf 1585320401457315872) (lf 5903588682303826657288) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3342661) (lf 7305649325995941199894) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1368199) (lf 3219847) (lf 8560036935707285307424) (lf 1368199)) (node (lf 26940786647049) (lf 126450683117608) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192721) (lf 8855446079352376918102) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177933) (lf 936849886690279432) (lf 16175177933) (lf 16175177933))) (node (node (lf 5436088337) (lf 14630871130) (lf 999900283486847014) (lf 5436088337)) (node (lf 3691405331) (lf 15033172022) (lf 3691405331) (lf 3691405331)) (node (lf 119311441748119) (lf 1103472078591655956) (lf 119311441748119) (lf 119311441748119)) (node (lf 2039929) (lf 828753600296828940) (lf 2039929) (lf 2039929))) (node (node (lf 85231410240267290920763402) (lf 1117012563415990362) (lf 8560289168072744091736) (lf 85231410240267290920763402)) (node (lf 12953567416) (lf 16643981412) (lf 12953567416) (lf 12953567416)) (node (lf 15101305037) (lf 1103496269324222506) (lf 15101305037) (lf 15101305037)) (node (lf 3522841) (lf 7674593213570546450452) (lf 3522841) (lf 3522841))) (node (node (lf 53330676293661) (lf 1035922479140667432) (lf 53330676293661) (lf 53330676293661)) (node (lf 1044953874766020804) (lf 9372062984415078187066) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 1859683) (lf 828743704423596040) (lf 1859683) (lf 1859683)) (node (lf 3244369) (lf 7969759134248457289750) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1106053) (lf 3211615) (lf 7453376400973216923670) (lf 1106053)) (node (lf 11208532131) (lf 117653515976744) (lf 11208532131) (lf 11208532131)) (node (lf 42336231399437) (lf 1035933474257403968) (lf 42336231399437) (lf 42336231399437)) (node (lf 13208400238713586335814) (lf 5903651732698609958920) (lf 13208400238713586335814) (lf 13208400238713586335814))) (node (node (lf 81000834017453136398098442) (lf 1105960) (lf 8191327234213792120864) (lf 81000834017453136398098442)) (node (lf 26941055131685) (lf 136350985551916) (lf 26941055131685) (lf 26941055131685)) (node (lf 8855446076609906966672) (lf 9371981940512506298464) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129454063665) (lf 6124985642184786214924) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013756563) (lf 116553870131211) (lf 7969930282029413957674) (lf 12013756563)) (node (lf 105015911211163) (lf 119859653066816) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287348821) (lf 1103509462121775126) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884563509310) (lf 6124994653782087483412) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1946378261) (lf 1116978477548240924) (lf 1946378261) (lf 1946378261)) (node (lf 55530505150469) (lf 1035933474257109046) (lf 55530505150469) (lf 55530505150469)) (node (lf 123710025195735) (lf 134705745166440) (lf 123710025195735) (lf 123710025195735)) (node (lf 3408169) (lf 7453376399873705295892) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1089541) (lf 3539301) (lf 7305631313796454940698) (lf 1089541)) (node (lf 94569074278532) (lf 954868679756480552) (lf 94569074278532) (lf 94569074278532)) (node (lf 130305886822541) (lf 1144026463994675276) (lf 130305886822541) (lf 130305886822541)) (node (lf 66527500755045) (lf 8560009900915381501960) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 385055) (lf 136348770959400) (lf 891802890870849572) (lf 385055)) (node (lf 129753983254668) (lf 9371810775139363586092) (lf 129753983254668) (lf 129753983254668)) (node (lf 1744981) (lf 1103464381204840456) (lf 1744981) (lf 1744981)) (node (lf 2007251) (lf 7231799293808627335180) (lf 2007251) (lf 2007251))) (node (node (lf 3691175955) (lf 918839882200645639) (lf 891817192172601406) (lf 3691175955)) (node (lf 69823350956091) (lf 117661971955796) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101272277) (lf 1103473179177041956) (lf 15101272277) (lf 15101272277)) (node (lf 3547567) (lf 7969687075554907602964) (lf 3547567) (lf 3547567))) (node (node (lf 990879889489084556) (lf 136349911810076) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12027736550504854511622) (lf 126450683117622) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 8265145767599913156766) (lf 1103509465343000646) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3473719) (lf 720658406972850198) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11074117765) (lf 3391859) (lf 738678303040503840) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 1080980466318344232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966989007) (lf 1144030862041186388) (lf 14966989007) (lf 14966989007)) (node (lf 16712081641) (lf 8560036922513145774088) (lf 16712081641) (lf 16712081641))) (node (node (lf 1695903) (lf 12886007872) (lf 8560289139485441769508) (lf 1695903)) (node (lf 62125695688745) (lf 1080958476085919788) (lf 62125695688745) (lf 62125695688745)) (node (lf 9003002018649834291348) (lf 1103472078054785036) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523800679) (lf 6125039685380314759180) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972959255) (lf 116557293060180) (lf 1044957171689521246) (lf 5972959255)) (node (lf 864796144299262110) (lf 14630551642) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 122610245001371) (lf 1103489671985922086) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 7010501419716539875348) (lf 3244303) (lf 3244303))) (node (node (lf 12819112095) (lf 1035913683048103964) (lf 12819112095) (lf 12819112095)) (node (lf 14564253833) (lf 8265096210403906191418) (lf 14564253833) (lf 14564253833)) (node (lf 123710025212065) (lf 630578717843881992) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293511) (lf 8560027923010472411158) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740061023700435124228) (lf 3408255) (lf 936836688792387616) (lf 9740061023700435124228)) (node (lf 10920940892388331929636) (lf 1080990361923141672) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12396716473473078755344) (lf 1080981565830103126) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2089201) (lf 7969849198544423469064) (lf 2089201) (lf 2089201))) (node (node (lf 14026940557) (lf 819211) (lf 7969876236634862157862) (lf 14026940557)) (node (lf 34638307680295) (lf 16643981366) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804250415303) (lf 1103486372243030036) (lf 135804250415303) (lf 135804250415303)) (node (lf 206716307046488) (lf 7969759128750899150860) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 120407194837147) (lf 1117015860944044043) (lf 120407194837147) (lf 120407194837147)) (node (lf 1597507) (lf 139653412798566) (lf 1597507) (lf 1597507)) (node (lf 14832738461) (lf 16443179056) (lf 14832738461) (lf 14832738461)) (node (lf 3277083) (lf 765693303735009300) (lf 3277083) (lf 3277083))) (node (node (lf 123705863954589) (lf 442408) (lf 123705863954589) (lf 123705863954589)) (node (lf 1044953874766020744) (lf 8486421113790339317824) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 6913024067) (lf 7969660047360073564168) (lf 6913024067) (lf 6913024067)) (node (lf 3375445) (lf 936831191234248726) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597573) (lf 3342687) (lf 7674755344256643710998) (lf 1597573)) (node (lf 11476983971) (lf 131948911968296) (lf 11476983971) (lf 11476983971)) (node (lf 1495237412451287052) (lf 9372026958916594040896) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16577798375) (lf 828747002958528520) (lf 16577798375) (lf 16577798375))) (node (node (lf 112710479126669) (lf 3624206347) (lf 747687701318516772) (lf 112710479126669)) (node (lf 3288703013) (lf 918828887084285996) (lf 3288703013) (lf 3288703013)) (node (lf 5704933443) (lf 1080990361923141732) (lf 5704933443) (lf 5704933443)) (node (lf 16175177961) (lf 7010429357724455305228) (lf 16175177961) (lf 16175177961))) (node (node (lf 5704425491) (lf 126452897726518) (lf 111063023042608) (lf 5704425491)) (node (lf 104466155389082) (lf 131954281152576) (lf 104466155389082) (lf 104466155389082)) (node (lf 6510288983) (lf 1103509462390210586) (lf 6510288983) (lf 6510288983)) (node (lf 17114587327) (lf 7305586274501646270484) (lf 17114587327) (lf 17114587327))) (node (node (lf 10477894764999764770828) (lf 774704904525938716) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11953940565910645915652) (lf 981896874993221686) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 123710025162959) (lf 1103500668712976446) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309867) (lf 8560181044298291658772) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3457383) (lf 6272631660065350516762) (lf 4630585349)) (node (lf 94569074278532) (lf 105559827677224) (lf 94569074278532) (lf 94569074278532)) (node (lf 8707854109071898132620) (lf 8855401042256591503444) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66527500754985) (lf 828752500516749320) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1187979) (lf 11543085067) (lf 891813892295540772) (lf 1187979)) (node (lf 4228259887) (lf 9150503889449974857772) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522515988) (lf 1103473177297993736) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023603) (lf 7969669056758351577100) (lf 2023603) (lf 2023603))) (node (node (lf 5838921751) (lf 981890277923356679) (lf 999903583229689918) (lf 5838921751)) (node (lf 69823216672799) (lf 126458065109076) (lf 69823216672799) (lf 69823216672799)) (node (lf 1117015867454570708) (lf 1103486373316771876) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3227913) (lf 720657307461222420) (lf 3227913) (lf 3227913))) (node (node (lf 2214846491) (lf 1035913683047727132) (lf 2214846491) (lf 2214846491)) (node (lf 15503777987) (lf 1144040757645852726) (lf 15503777987) (lf 15503777987)) (node (lf 9371950412022486253726) (lf 1103500669920936016) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3277119) (lf 7969714098252183502870) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221798021) (lf 3375481) (lf 8191093047033168429088) (lf 13221798021)) (node (lf 126455515504774) (lf 117654455762984) (lf 126455515504774) (lf 126455515504774)) (node (lf 1695947) (lf 9372062998708729348180) (lf 1695947) (lf 1695947)) (node (lf 15906463915) (lf 891787497708060680) (lf 15906463915) (lf 15906463915))) (node (node (lf 1140957193) (lf 14228185172) (lf 972868784883105830) (lf 1140957193)) (node (lf 62126769446957) (lf 9150666019036560490540) (lf 62126769446957) (lf 62126769446957)) (node (lf 65426915254343) (lf 134702523580428) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986798647) (lf 7305631306099873546252) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972860937) (lf 1117009265149542484) (lf 8560226106682844512324) (lf 5972860937)) (node (lf 1144019871287591070) (lf 139652607492186) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 999920078253801626) (lf 1103500667102363686) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227925) (lf 7674584206371291693076) (lf 3227925) (lf 3227925))) (node (node (lf 14966579355) (lf 9371981903129110954012) (lf 14966579355) (lf 14966579355)) (node (lf 14027366537) (lf 8486484160886587736122) (lf 14027366537) (lf 14027366537)) (node (lf 123709890961569) (lf 7674476113383164837896) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244363) (lf 7305658333195195957270) (lf 3244363) (lf 3244363)))) (node (node (node (lf 221195) (lf 9060024331) (lf 891813892027105312) (lf 221195)) (node (lf 10994466657705893576714) (lf 1144046255204073512) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15101206735) (lf 9371981935014948159574) (lf 15101206735) (lf 15101206735)) (node (lf 16175128751) (lf 7969885227341442498568) (lf 16175128751) (lf 16175128751))) (node (node (lf 936836693155217544) (lf 15436177510) (lf 8191327237512327004198) (lf 936836693155217544)) (node (lf 11437512780695877238806) (lf 116560715481146) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 118211661586583) (lf 1103509461987557396) (lf 118211661586583) (lf 118211661586583)) (node (lf 1121531563521933528) (lf 972854491231944716) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 120407194820755) (lf 136348770959460) (lf 120407194820755) (lf 120407194820755)) (node (lf 13356277955) (lf 918836583665713206) (lf 13356277955) (lf 13356277955)) (node (lf 53332690034767) (lf 134703730999344) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178785) (lf 972858889278455828) (lf 3178785) (lf 3178785))) (node (node (lf 123708011454621) (lf 14227767336) (lf 123708011454621) (lf 123708011454621)) (node (lf 12175202411205714526218) (lf 8855392024062220468288) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15504007331) (lf 5903633718300100444168) (lf 15504007331) (lf 15504007331)) (node (lf 3490133) (lf 855785094336987158) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p37936 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x242396c0150e5a1e4a974c03107554b9e03792e583aa0512971c1d501b54b8601983aaa4d70f0c2874759a4d60a0205ec759017948e6026806b24714b7e02891aca5bb115c06d4079804a007403c478b8f16025296dc48f0bd948860a2801b24414b660408762a5af1f4439d52c380c64b0a96ac85710751d5605e87dd0ea94b4e1be8400a48f491c05e522f858248ba968c7d30fbb21bc3ee475380c602f43a9886d0e7601dc0028240a59f194c31851a1a34211d2966c69508e94b260e4807f25914b2e22b85bea593041c17c8762a58f121c06d52c580720252395c0e9089a1caa961c26905d2472491752c1888e018c1be83b2a57f018c1d952bd817a1d4c43687eb08e51d763ae80bca577171c94d52b98e7e1fba395c27500c61caa95bc72f076d4ad63a980bca56702f43a9886d0e7601da120c24104a1215e43888570d61284619b8a10a5631fac23852af8e7e1ea2956c36505d14aae2e38474a48f491c12a47bf908e1efa91dc015017a48ec393479f903a1e7a954c06d03c613d40a347cd90ba1f32953c21905651f663e187d8a54b06b48e6478b8f1602f2951c05725430a9c94fc219046d4a763aa80bca47b0c4c05e923d02dd467e05e919f08e14a6e05e8475233f467c3a952998dde0c1a94bc10924d94a5639f874a84fb0c4c13e5293894215f42a352918afa3252947c49d09794a36040827ca51701ac0279220a5131bf418552878fea1f0c3a8472d903a1cb2942c0c3019e4932941c3c30a25485e24e8527242d1cd639a87fea50347642e7527f8a6a0c1a93ec6cf0de549ee43b880f90e2203a8e3c5cf23b21bd2431c86510c51d6e3ad80bc90132024415887c8ff321c43fc479b8f36471c171527983fe0dca93bc6d90b0a1c5a93ac1dd06c149ce31b918ca45303d4914487390ea21cc906527188b2036a937c4650b751cc60798730a4db01b40f08144a4d702f491d879ca4d321b43cd52678bb2143a3c7c85d0f1d1cfe42e873e8ec7019405e87630285499607e85e30415498e06b8360a4c31e7492782e48e9321bc3a4522ba4560b9292fd17b105948ce3589233105949560408067042a495413f878d24bb21bc3ce5247a48e1e3a92dc1ff06e9491603392548fab06fc0c980bd01261e2e3a9886d0e8d1cc6042804d01551cbe3ec80bd0e621d72392c78b0f261c94397873b0fae49123abc75701791cae05e87530eae1c94395873b0faa49169228076a4b321743ea52578f2620743eb5255842a0942929c09105c649463a4924f90de1e9a926c04f00f1492e045924988a6036a3b1c763248f21743ab47ad8e5e1eb2922c007076548a604281ad24511d864368760a4870b3412cc06f04b11dde4238776a46b48d43c5524190da1e2a3b9c86f0ee51f4643687d0a47f02f491ec773247721bc3aa4189810e062291cc0f300f148de08481448ecb1d944238790a46b21b439d523390ea2152918c72f0f2509063c980bd0e5e1d6a11cc239003a09020c6c087031948be10a824e831b04440c6522d85c648ae05e87a510da1d4a914c0550155489e06180c506c1213e03782cd042e0962399c733109d48968be86f0a447007c0198236a44303e403c521f810e06328c0c4610b7d0d6e367918086b30d6c06a83588f731b2c1d28573099d1cde39b87b8a43b088411186c6a3db15dc8f6521b84923f8a90cc6c90a76195437f5217897e48563ff86f50e6b1cd44345213a4061ce639c8872a42307b42e7520f813e110a906c6cf0e2d1ce639c885f0de9482e06c85bca3eb1b248fa52098d9e1bd2903d1bf006948162e7849b104a1fec25f52038db61c5a3d8c8750f6148063fc8871104547fe24e84bea3fb15a438751fb893647aa8fcc13f05f91fee43287fa8edb1cd43b651f780b608ea406c875101947d632886fea3e71b2432b86fea3e307fc2f648598a8e1ac4408886510b147be3fb880390ea200a8f6c1fb013e06da8f5c6e10a3e47a609f84e6a3cf1ad48c851e585920a4a8f1c39b002a1f244368722a3c319ac2b484090871477e389869910e621d442451dd8de2476e2e591d990c6219441251d78db60ce417d51d5893612f28e9c21b04320c828e8c34d0639473e08681288a230e1c28851cd821204a28e5c129005e08f28e4c78b238f21b43d251c5818e035c10251c3908e1d920a6c1e30a0a05328e0c0cd01a600d28dfc21b043a1b1a8dec6e30dce16d28ddc0710dfe1b9437383c4a373119406d51b78ade10fa8dac45723653e767d48f2509c23e728d9c1d90b6d46c607c91af83aa08128d6c0f9235701ac03c51a9821204aa106c56f0885082606080cf0411081e10680c3040d1c1e29e8706a34f19cc38751a58d921c1a8d1c6c90dc61c0a8d0c7d1233f21b43f545118116116c207450b8a221af4285519d8bc21c3a8cdc5d50e1d46660ec82050bae1c3a2dcc08b070246622dac5b901ae16d28ccc42108a6103a8cbc6d50a521bd28cac67323271adc8c8c5770e1d463e10f8292a31b1bcc305918b90c220be438882ea31319cc8c3c56f0e1d461623f849101b5460e36786310c664606379917f8e2a45f642f917b90ea21ca8bcc6d30a421bd28bbc119030d30fe61f8c4b0a3231ba61fc51d0a4630fa5ffc6d50de92b1e5ff832b158d45d625384a90069098610f82c704c145ce2be91718942151213bc24904ed) (ReplayFast.packedGroup 6 0x4fde3f3841ea7eb16042e753f38ace129426853f18ff220bc30486ab09794fbe1ca841ea7db129426a53eb82fa06e29f4c4a309a54f9e25184d0a7cb0a2c19053e38d721c3a9e8c56927a14f862b593df82fa15729eec5810a914f6e3dd87eca7b307c42e953d788ce172a9eac68301b54f4e0fe81f701b54f46204855aa79f14dc2f253cd8cb61c3a9e5c28b06354f26235841ca78f079c1b953c5a52620449e1c8630de94f0624e854aa4eb0b2418b9274a77f019c3eb925924621d5c0058250a77b021407a80daa777006c11b53b98ad2158296ad2d50c314ede02c80ac868f0c4c1a353b580b608f29d9c7490fa53bf607580df01d23bf29d8c275275f0df49d6c3b327574b5c03b53a983b203f496e47618ec21d1a9d3c03f01d209d403b4341857e0d943ad87c106814e962b881baa747013405653a182224b929cfc0870b4a166c06d8023030d16a62d484ab0ab54e763398440a73715548bb5399818e17ec99a539783b605129cac3ab07c2159c26853938216074c0d08184a7230394022841901291d7e0c281890232156a11ac29704264982091c75f0f0e005411a8122a71f13740a1538d807a01da981c60326054e2e313862b0d8d4e262b993878d961c3a9c2c08503714e0e2ba870ea70348e40d9537f8a7a0c2a1c5c38b07121b1a91ec081058648f23acc08105860c4c3ac537da46a09429bdc49d0a89495e92b8252a6f311841e2537788961f6a9bac06d03c2036a9b9c5dd04154dc637585a10e414dbe3a287f508e94db602d91cca6d7078c0a253698e6e0bf29b3c66b0ccd4d9600d91aaa5c701b4971536386260b0c3b8926926be003c14053618cde1c3a9afc313039205ba9aec34b01b54d6e0f291b8a6b31a4c9abc5fb0ccd4d5629684a30f714d4e2e48470a6a30de41d8534f8cf2036a9a6c4d9028d4d2e33682b4a69304240a3530783c201b4983534784a24d1600983b2a67f119499f51b985a246e211ac3930469495e92b83b6a68717ec31853418cd2199a99fc71f26694cf620c8092a67715cc26853398c420f1299bc7db0eba1cec3ec8077000e0ec23e1c6c90e1d192e128878d0f2a1eec3ec87c3073e0ed428c864aa66b0b443495333831e04c2998c2d106ad4cbe1bf83c4a65b08549348281061a0d5a995c2ad0e1d4ca6186816ea64f46fc11f532580ee48d491753238e7e01da990c6c906094c7e02891aaa63b184c98dc37907654c6622a83c4a62f0dac18053158cda0ac2989c5f123194c4624786a4a61f121435252618576498413f530d846e0874333530b8cd61c3a97ec71f25a70b441af52c9805e08fa962c0f7085e02ba3cdc081052e084c3cd52c381fa08121c2c1af0e1d0e0e1c283830d8d4afe02b82ad086e02ba95ac1cb0fb54ab602791aaa55720a42e55255857a098c9265253825e15d40db524d81c6010c15091ba8f7b49743de52478062051a8e5c25524ae0eca3cdc2bb0f3546ee03e92528f1701f43c5424180ce090243ac067248d1f5607087d48e57020c3954871857a4b0a392c0690e4909f6040827c90df03ac238486d88964aaa432c2bf2559217604192d290b70b1496448558d9246ea428c05b2395211e22492be908b01f49624843858249520a6c06d02991c1e364870680ef018c03b416f80fe05ba127c067049d025603e809484ff020413f417180fe05c20b9c07f02e50ed603483b4876701a41d9409180fa02421ffc08307fd0ec603483b0877301a41dc43b780d20eda129c06704a5095e033825684a3019c128425580ce09520a1c06502850ff604183fc812701f4049409780fa025a20dc46b08350a0604082808803020c20048418d924bf241fc06d249920f6432883c900f219440347b590ca1ed23b5c8650ed520c643288308fcb21c43f247a190e21e8200ac85d002920ae42e88408f0f21743c3475f90ba1d7a3edc86d25691c8e43687228f8f21b43ed47998f8e1e623b7c7c70edd20a64158828902b20ac40a47ff90561ffa3f4c82b0fd120e6428883e8fcf21443f3483390a220ca394c8750e51207e43a88388f871f0c422481d8f86207a3fac7c30fe91f3e3e187ce903720744214789903a1e223e5c84710351e0e42387828e4f21bc39347bb90de1f2a3c2c86f0f091ac642d86b08e53215435843318f760cc200ac72900291c9e39380148e471c8c00a5309862607241618340a45f019c91752198dca48628f2c08923c9473e02d91ce881f022c20740af810a02ba12ec06f04b9096e037825a84bf01bc12f429381120a4a8c7c089231d1bfe36486fe89a31b2c268414580da05120a5c06d029502b604280ac8157021405540b1810a02c20a4c06d0291051e036814689af1b2c26b44d38d96134a267c6cb099d135636584d48e031b2438047058d921c12381c6c90e0545de0439176830f021c0c34185810e06120c5c087031547d637291f484c301bc130530785a249c23cdc79b04fd4c160ea923780da48da981c60100694c0633486a4a5cb01b497252ff8ce60ac297ec5350dce1bfa927c2bf01da0d94171522180da0754910479da49e1e7297dc673087146d62ee91b4a5f307642ed8204a5ef176c10343c580e20f1297ac1d90b7d4bce2658132a5e316ec2de92ef89561582976c66d05651f0640e87c08fc31f0c3f052eb8e8e1dc643687708f2701f407182a10086)) (q (ReplayFast.packedGroup 6 0x38227b9ce0f1ee637bc036806b2a67053c7044f7380da383c0358e289c1f383c0aa815b1e35383e7a081511f711d9612b8765028537d6707814f1be9398e0aa90849c6b01b40358e132a7238d22e6c5cd01a6033c29a853b0b7a54cc7b98e632a6a225a731c06d00d6384c7468e6304d65482a9cc14f1bf154d67b9806d2a6a09b481655379ce640240a88f8aaa6b3dcc0a88023002e5484097826d1f593dce037806d00d6008c00b8e551fca05440978f72aa671bf41f3914eaa631c5c955d2ab10f954be1318e64aa5b15ac0be81b4aa37546c8f5508985f24222a91c15502b63c822e6d5230dfa145429d85ccaa5738941358e26a6d309b413a90628b9b210418085cd11e2079c9b49529869a0dca9b4c1e71196239446f88d1027e0bb4370849b23d60dcc405833326d1173642085cd11bd47ee47a88bc8b9b23c42e68825100e232c8fd88e4aa4f15ac38755259f0237b41368f66aa471b8c037806d00d61c0429a83e7200a43ac737952104d24482735c07100da01ac8018e6b02aa41faa90c8a7027e2272a8fc26904ca42caa8ec017004a08f2a8dc803104147be8f791eaa3fb19cc8fe55198aa2103aa8bc01d04b1545615e82408e4b1c9412852eb81ca072c0ca8543267a4baca7d55138ad606eaa88c0df089e150c1bd841707fa1f7c3f0873f0f9a1d4403b839d045e0252a87c12f025254362ba84ceaa170ecc05d8250aa1311c4991d3230fdd541e00f8027005a00cc8ba84d2aa0b111c20983fd0736540e3e687deaa0341ec134906ea9ff035c063820aa9fb0e0420754fb820a06540b854f9a43a0962a7bc54302e553d60e38107028553ce03281cf0eb553c61b5831aa9df155c28854ed822a13fc0a354eb8cc21b1aa74c5310bca51248c254e78402122c2f454e5a7a6535aa71c9b102422cf2a70c8870242237a47ac8f5045e225aa6fcf5b1ec2138478a54dd80de096c01580daa9b72184417860890b30bb40b68858a6330fd498c83f8a9b314ec3dc54d78ae217a2a6ac1d7286d534e0db81b500aa02baa68c4090881533e2c08544a99b19cc05482b2a5d3006c9745357811602249ab54cb90622132a49d48929262352a5bc5ef23194df69be807691ab52dc46a54c99006139aa63c0cd0196022c04486bb0dca1b8ca5554c58242526277ac2a11de9530e117860ea983092496a54bf8a6a51ea75bd4bf1d7a104c75b54bf882a105c80854bd8dca1c02a5dc02b04b152e6299947aa96f0c9c46054b5890617b2a59d17b0e2952a604580850cd652a2a58c7ff097952be04280290032021c09781b8a95b15dc21f54ab8cce19a43494ed98aca3b62a54c483087d529e29b84cea94b02140448f2ca9471c34159503f810a021c81f526b8dda49aaa4fc56d0a564f9a85acf3903263a52856c33b06b5248636a86d112413cf62b282049db3022c043859b0abd3b260448ec91db2064c0ca8f3c9db33b2404280891d32064476c50a38c8e1bca81fc57103fe06da467d47f019602fc00c802b23560964a4f925306d6233c46a889b213a08dc460903f045e23e281fc089207d427600c802b047a524a81fd03f213a0c4c8518e4104d242d284ed0ad1f8e0be484e54a18a4a47fa471c88b0242238aa4fc88b06522352a4ed49d02b20be47b8549d9be205647c7549b8dc247e2a4cc49b0a3612faa4bc6e1027e146c09084e723de12fa929c085005200640439253036540fe0428089010e3b1481f8299208152562528560a927021404482aea9231c340db548f803200ac11b461d8c3a1b1aa46c08500320224015948b847a0ad2796c67105653b260428089010e3b24819819b1e594ebe22693aea9130064015823ca90f0bf443586f2a9071b54a41548590d60bf2a41c2fd0dea21ae39b886aa90316042a3547f805203240a2547d8e6a12faa3dc6e70e053b460cd81911da151e60ca8ee4a8ef01640574227844a089c3635475842e096aa39c5bd0186125aa38d2d1080151be2ed85bca8db09d4878546b858a07443ab546984ca0844118546789fe0e241e254658b86164aa31c1dd062e0612a30c6d70e29517e0eb80daa8bb076406d545b852a08eaa2cc219052521ce439885ea8af12742a3518ba3161bcaa24c06d28914f7e25593dea8ab10542098ea0a89b513418454538d3651463998866a89b1b9c0eb944ca89f3aa40ac8e8ea4f749ec2a3544d841614cca25c3010e055126038850aa88f03f407a8ea6a88b11249d583b6a887105404954418a860ff2a1fc05b025d50f6317825aa8771ddc3a68092a5734ae42395439a52a0242a1bc0890592036aa1ac103020e3a42a19c05f04794a36109829d251950c633980a105651e7615d82e30f3a4a32a17c2bb04260a5c13f5251a4a20b92a16c4f92857076c0888146a853077418b82c906ad509e18b91e4a84b06bc99552138676484aa11c577015206eaa10d421284628343218b6ea847191c3208a06a8432de4505864516d9507ea0b85850fee45ec389541d88d6477aa0dc24921c5481628b9204a83317c430554178936145c25f54158c32504e40f882ca823161493b85cf105221f2a07c56d099d5036255855c8267042c0c2412d8266006c096540b874a135aa04c5710f85501e25287b8a80b0b241af5403894a133aa00c6690e1d4ffe2328692a7fb03dc24b53fb8cda1c3a9fcc0f7015d) (q (ReplayFast.packedGroup 6 0xde41da55b581ee02c2455c297249d1c964558724ab6711940f2871f0b7555ee02d8130a8f30cbc54b503baaf651e481d55b18ada1342ad7c6dd0da61b64657518189fa4602ad6c60f29961a6a8dcc06b01e646e29d1c5c908e946a610882c5049d267e07993a2933b013c8d4499b9336267c1ca899cab5712942ae45ff8bfe00d2912c6cf244a1c4aad4c37b08260ff2ab8c32106c1429685282692ae1569e02586070739569622e85570b75568e088926cab43263c4cc822f13613cf60d28f3d030d567e2b89562ab3b07841af559b85160ac2accc71510f21ed441e82fb0d5a1862acbc5f1282b5054a0c529b857e03c434b929aab2b0164055559388320114072844906f2564c9a887d324b21eec3f7839b0a4a11c2ac9c419008a039428d851f07364f6c238559180fe041c0e3923a82470124091558f8a36147c2908c4c8e5f01fc03484db03961cbc9a8558d86f2112420c804527221e2c3a5813d2b1749641d854db8da217c4a6d86f2ab1315dc0dd47878e961e1c11955878ae61352ac2c6b70d66144aac1c1a301591ce639c8712aa2b0844a8a5581a4620942abfc5410b6d55f62ab8186aaf7066c0c88ed2aaf309a445a557783fe5382abac32d05c555ce2b4843eaae3099485b556f83360384049556d8aea4f9a975c04925d555ae15080949dbf219c37b4435886a3b7aab4c33928c1411e36986f49de3411c0c98ef0a48b0b04922556790e649f2ab2c7850f4d558e338870eaa2b098ca8a55618dc61bfaaafc023002e1b2c0974e839d06105c6ef555d849222d2aadc6c10d76143aa97d52f1cad224644881ef12911f5603f87d4aab307047475037a2160a6488e4edf886e1c3a766cecd206e065476f4ecd833606447665555886a1c3aaa8c6cf0e2554fe33980a908854eb61be83fc92371bac48d53618ace1c3a6e6cdcd1bce372c0c98de49b9b37346e781951c2d37360cd81911b993dce0a785ce9d0320a42e74983819e030448fc20b0725247629d812e9157004c00293ac913b1b8c38048838aee4d822e6c39d0f761cf2237c5f10c110e4e036806b1ee50186455853b2a7e555444e85cd11561bf429a86570caa0f84a9e895b13063a042378469123a25ecaa88883123e091c122806d00d601847048e69027a04e41cc839324755546036806b027e382248ec06d00d65484704489d8b9a54fcaaa88ab0c66145403080eb2ab21954a9e895b09363a0448e803f2aa221fc44e88ad116201dc8f5839304961cec40287230ff2047ca0b4983930622ca4adc95b1145247624d84bd0ffa1fdc419880323d6247c44e891d04ca5062aacc535115504de09d813724755556455953f0dfa5554037806d0046005c7ed8151025e3da2aabc73b0fa20ec2aaac06f00d6393aa9fc8ab00de01b401180170a6a14ec09788972aaa555caac82752a7e3f9aaacc06f00da3f6403781511ecd555e037806b002e009472b8e4d04e208f471c5555915614d429d88972aaa555c135889704ce01ac00b8025047a38f2aabc06d00d654fc70a555580da09b41348ffd2a7f008c00b812f2a7e01bc0358f7502a2395aa9fd5210046005c097806b004a08f4a9f952f1c9554fe0a882651ec922ae44b953f115601bc00b8025047a3954853826f21bd550613490b8aa7f22ac44b806f00d6394c00b80252a7d54e67f28e0302ae38927f2c06f00da05640b08fb491571734233807100d622ac1fb86f92a7122ae37f8fe511561954aa095532a79260e4918249130543762708fc4a14b429413790dcaaa71b9c48d497b923a09244bd55519196092447d554f84c60994730554da55e0b92aa5cfd31c92055482e554982a63802aa3c26902be3d4a742ce0702a637b247ac06f00da01ac72988a79fc6055483545cd914e3a142e6806f00da01ac0118017004a23d47f28e531fc608f485381511ee204bc48d90df04de54827f2c023002e3f9448d812f2a7701bc036806b2a76380c0af8f16aa7701bc035815902a637aa7f2c8e50a3e23c24b9c1591f8923d62e688a71d0a1bfc47a88ab12361954aa0953c923701c403684a30a1d22ae32a88ab123614944adc95b0492245248dc91b049225ca455c8ab0a4a228a742c0d3019e1b9ca9d48f58b9a01b40358017004a23d47088e851fca5484a9fce6104c608f47244fe580da01ac06980c100e2008c00b86e70a1e1bfc251812f1bee538435184970cd6464a47ac5cd00e201b4011801711ea40947f286e70a1e128c09781511f493f9603690252a4209a489848f5aa7e229c2e6806d11ea3fe4134889691eb034c06788f5108254ec37f48f581a6033c060807100da008c00b80250df2195c11e849702a205547f2850f26aa04bc7a48f61040a23d4132919511253f96a908e5584d2099485c48a78b9a01c4037806d002e009428588a71c26395481490ff2a42099411e90d29cab01bc0368e551fca173445395412a8b1b94aa1c6550dfd550628f8e81923625cc12488aa9cab173445381591c2701c4036806b1d12384c2708e80914f173472a806d00e2142c03788a7123209244b286e50caa4d0a72ac06d00de01ac87f8e5502b23f92a9fc5cd2a7154f64b289190492229aa9cc0d3019e01b4a9c953f02b254f4804553f81a6033c8a9953d8e0651eca9dc6e30b7954e606980cf00d61c0ca3d86e30b7a39caa9ace7102ae) (ReplayFast.packedGroup 6 0x5ca6b5d91729ee752647b984e6ae4f14a4b91572590ee5c7ab91c46b0c8e0b74add572190221fec947571f8db25a1ab8ec5852c615c6e4148852ae3315ec19995f6ae2f01640dc5715894215f48f554058642501418e571386665182b88c86710721862b87c6ed2e1d1f2639187c907395c3e1e18630acd315ec37596cc8a971514b34854a8ffb1f9c3fe570d8daa485494751dba3b61bd2b85c1b5037203d40575481893a5202b84c5ab27bd5c1e2948c4eae0b0b74b6355998db65662b81ca8906562c4ab80c45d0b7945be04380212dcd45ae8b590990b8e45bab7fd6df06355bf636796fb8daa1b445df5689ad122a1ab34c1692cd15be636a86d315d55bde545832b16295bd6b798b5f0afa2d4ab79c5850b022d1ab78c9fb06562782b77c5290a422d22b76ca9506562c7ab75d6d7063a5ba60eb81b4adcf0c7418f80892dbd2b4628f8ad0acd315ecb3456e5810e022418f56e3817e03241059252adc3031c2db56df85e20bcc01a5385810e4e12b6ec6f50daa1b4c5c756db841606dab34d6692d995b661a68370adaf06d40dc80f504155b5623285b6ada703642db56d186365b3e33186c6ad9b0d3439047a3894615d43d156cb89461e8ab64c1fb06e5131635e84c50dfd5b1ea29927cad8b128c29784cead8705a42a556c18942595ab5fc58524215af6408880723d559062519640ad77201c408568f8cca5a3ab5cc65707dd594e2c09652ad6f0ce493b56418a5e5902b51d6a316415ad6b428a92ad672a6419789b8ad6307c48e356afa1d609a47374c6b8b1a31aab56c6c3063551e6a3c89b6ad5708bc50756338dda1b1aa58d633241920d6a58883498d3126c6345673acde59ca907c577241d5966b2c86f0ad532c741958a92ad435a8458c56a7872a4fc2b52c2430c615a8e1958a96ad430cac547569f962e5a761958a8cad372a641958b22ad33195c8d2569781ea02aab26c56f2c995a562728eaaad272a2419789a8ad230514289568f869a571ab46c81b0fad1ffe3ff8834ad170cbc4d0568986562c42b43c5850e255a1619789b2ad070cbc4d8568183020d542ae967f8d7a1c82939c5f10da249cab3ed5c5141959ee3688af2acf308bc4ff45598ab21b1a244c4890bd159de400876f02cd59d609f88010ede058ab39c99906562692b33c6d12ccd59c628c852318d559be196832f150959b602b80acacd703dc05647ff8ffe130ab34c6bf23a1599e31b86f298f3324c28b8c78accb0e548ea566387de014c1fb55c7ab8e1c82631c49d0936318ab30c31b03ba061ab2fc0a705655976215870eacb71bac363565990c2203c8b956578b1a1512b2ac0d706bd47662e791d90de1594e2c28c62a7871b3c9e15651821604a2b27cb05064a2c62b26c4890bc9592e36d83390e295926018801f025d591e2338698ac8b15bc3e15643865226b2b20c6e70a111306260963f8ffe20d2b1ec9b3065a2c72b02d60510f158ee0ed8111030d58e6320869aac6f26dc1968b20ac6b218437b5633866605a418e56318dae1c4ab17d5d50d36098c30c562d865a2c5ab15c49d299d58a601a82f32c4f12bc36356258b1a31b2b11d3f110c1588619689aeac3f048490b561d803e08f2b0dc1d306e5586629184c2ac2f2bfc1928b12ac2b03541055613a3b21bda439c8730de9584635b870eac1f195c987560d890614f42f2560b80be110ab04c9b5065a2c7ab03c9b9065a2c8ab02c86324f9580e0e980daac0326bc1968b18a44b184c91255ff90c21bc27c5cf871e82171c7c555fd93520cb458955fb860e0dc2afccb0b065226d2afbc6e30e4157d610c823cabe7121caf8c3a7088557be5828329135d57b64d4832915fd57ae7a48fa50b8e3ea2af4c6cf0daa2be2af3cb07065226c2af0d5e12bcb0cb419289a2abc70c0c6c955e1934a0ca457d55df910e0cb446b550981d65422a88c03d2a21484e36d9212a76311349d8539580be4e5291ec1c924791d660e48758a377038c8dd55dd8c6a565a397c4510e5d536e31b94daa9171c24a4555058dae185aa80c37b2a094da69b49500a8d7019ca35541f8db2507aa39c45728e551962259464a88b03aca22434785860d1a9cfc1df273d21c60748870a37302148dc4f3d83a63cf2acdc66d2b3555ae021956aa9ef072ca7b54d18ad253429c7c1cf271d51a601e9468a67b039499e54978936525aa37c1d928dd4c3e337930e84fb0b0c13e486d81de21b2432c0ed10c9529e2b694a6aba315acae855db84420972ad4c4472b5156960ef95a4abb3077cabe556f808255baa9fc5772a7d52a62b794a8abaf07540a355d58c6a5062a1ec2cf2879574e19c9202a5fb079497e53df8ad64f7a9cbc111272d211606f8844aaa714bcaa9539b83be4e6a8c7c2c7231d57460be855eab9f1c349e755cd88ca572e16580daab9311ac2e555c78d7e0c6aa6bc5370bd924060ff94d69133085c12c42a58cd22404152866d117e0b7444c47a38a5a133a152c2a50cd224023d0c6bd0dfd0a9644c87a1121219b433582a5117e23dc46d87a3045e190c41894190c1e23f41ca921911c11e8644c88cd0daa428c43087a1054b01f4040866d117e23dc11782a4ab8b18e41179418ab8718e4117879784f250644178796ab8300bc00d823cab7f085c12e55bd8d8618c2addc69d28a21bdaadcc0e90e4951361b5944cab6f)))) (q (q (ReplayFast.packedGroup 6 0x241c46f8523025e547c0f38523238d059e373890709e6145437586ed0dce1b3435f88f101a2033c03788cb11be243447d86f510c221a43fc876d1052059c125836111a20cec44b83072835092e9ef88eb0b0252c20b3c023002e04bc47888df1102033c060806f040a538444384bf2c3248440f6849f0b12174c0b181671e7600fc0758137849a092c09b580d84565752a28d4510de5602e0a8814f1c6d602629a9448a8fb51f4378570586660dbab17c5f110ee21e443d882f107a1cccb1751a98c8e5c12396c2110e5a46a2b06c56f2c19577636b95dc868f07241a357b38dce60229cec0a927395e6e2b5979aa37307948dc556b81c655aaa68c66b29a154ce2b29532ab1b15acbd954038ace500aaa3c1092bad5276032958c826f019409b532d82a252721a0c1c3068110f6160932c88770994aa3439f887a1c3421d4047808e0de430384bb073d5fde2b297f6b01314cc37f58078a6e179ac02d2590765600e07e9270b0030b2c245831f022e061abffc2012ff94f5634093d4affb0d441a780daaff70d3c93c57f984020dcabfbc59b0bd15fd62c09202afe7027415b57f1a00e39c40a88f88adb7021c04296daafdf02140458440afdb021c0458560afd71af435f811aafd3027c21f516f8192032c1af916eafcf03cc05745a98ad616a2bf2c15b029e381abf1c1ff27495f860f2835c8b535edc2b085a903be036a5ccd6df17315f7e25284a9243d2e662ba8b9900695f760629614afb7074c90f4c21837606dc085943e97872f0c61057d983ae06cabebc03502f25b9abd8c4ad071d56bead797b0ae435c84b1557818a52309ab13c325150554ce2cb940c95a32b4456a4e0f9c1e38a4a998deea20b1bb4b1350ab810e02241904ef5a20a3bd485556db817e0324b6d510781165e02857c1e506393bfe85791071dfe0a7485c50afa15e0a5c1508ef6a15f3ba414c90ae95370ce419b8a9aa5df4bbc2af97d588ae16f2bd9c17b2f655f4e978855ea67b011499e578783ba487a9ddc02f27755e061c08034add70c9c54c551fa90a3d246fb81551e4552167198e1102b63efa719c14f02a238ca7c7c30706e90e361c6840e9cef030cbc34c69859a096a5f7d7010ac12f0e5f7833517853116bc08c69188938fe0bb855c973304940bc96ea97171b3ca429208946739dc7c74a2597162e62511ca2314660cd45214a11944a2844509497992f238fca8f90a0af8f0454363510da246430c14b910ca58b0164962517f89565eda4bcc9792f8d289619c833b14492f46367917e8e731b3c39c4b9997a20cec5cc497984de098c727497192f225c42be8968a2cb459430990feafa339d4893826921e15f3e8438e7502aa402abe6c57522ea00d409284d0af9715ecb0254ad815252b25c0c33706722e0273bce7720195f2689e912306ca420a73bc1511ced5f1e86d951f1cb95f1617a8382af87017409757c196420c945864b8b86720cdc5c557bf979216345e357bd821a043c36357bb8cda1f0abdcc1d90b795ebebd790db04da39729cec57727395ede2b5855aa3af09248eb57b58dfa450a3acc2150eb15ece259855caf631b4463f56fb8de649f4b7d57af84d609d47275605ac0a5542bd6c66d23214d761a4935caf5705d418f57a98cda5e9e2b8870eaf4b02741594027802e009c035807107560fc2bd1c46107ed5e8632289f0af3f143c9b58508acc70fdcb3191aaaf3b18dc3208b72af3705f42b05799a5160fc2bcbc0c501860d7abc9c58d2f255e5609f9006af2712848f454b58a6252d2bc8c3010e0151362d0944d26e15e3e29892daaf1b0d349b8544d8ae214cca5c85e703fa5132b3cd6791511202636c88090e255e2e3ee87ecaf131b9429e9542a4f71b642c684a124f61c4abc3c0c70b7d5e1691995d4af070d540ba831caf0312742508c4089170d4c165831a88f7122c23d80daaeff15d42684f739ee645e2bbec51d187917fe37686c70bfb17f42ff577b8a3231ca2a3c58d0a8d202640484e6a96312742a3c86110be203c8bd94b10a8d3dce430885f10d21fe440188291ee55de642f886922f620a490685cf06665dde0f395fa90e71b3c439577582d24f1276fcedf0c154f0e93b93c310f15dce28e852315855326a64885eaedf05f4bb793deaee307c409f8fb8aedf16b4a0253c58a3a4f129f3c52d27cd5db6046841eaed71214bb4c66f08855d9e9438470aecb58fc94757638f8e1d1a76fc8331dbd194637286510e015d86b6480daad771284b5d854684ef20dc3cc8276a96752cc424575f817a1f2c2c7575dabee5d142db575b86022272bacc52f27cd5d5e32a8840a593016c96456abad562a62baac5172cc95d4e2f88856aea31b9c29a91f2ae9f1aa42a3574d8aea5b12ba5c2e12e951c1629a8704ae97190c34d574982a23fe2633c5810b0a319a3e2c6d90db62baa1b4c7c506d1570e12495c2ae8f092430c574588ca57dab5dd6bb09cd5d0e22e85b6a58f11e49635741806612d20b2c13f02c952562ba817d29295cfeb9f8b1aa8971b8ca25573f86562a42b9ec301297d5af6250857d2d7a4a4ab9dc38b07895ce61ca928f2c7e183ab9bc50d0a1e11842dd53f7a7ee204ab9ac055025d5cce16794f8ae63031c2de517fa2fe1bd23e2c7330f894f1636993c4ab77191c17095baae5f04540a4572daa36172ab95c0d7092d) (ReplayFast.packedGroup 6 0x48b2bb8c1e70ada5dc2bbbc3df0bd95dc61ef83e30bd91f3e3e78750adaf014411e49d38cda50224e2c9d303e22712b58c0f92cef07541055619843e0b1c12c55b982124a140a255ab9132014406291aaab4f252412f811501aa0512abcc6e50dce097c06a814aaabb5b5ca96c1d50369532e027812ea90703e4105541b88b60e1c1e253fda77e0ecc4eac00d002609024e3c9d5182a07b44e349d583e207ac4ea53df80ca019c17f53cf8ce20ac29e1c40927714c4e2b2859b0ab94b760848148a5670b3c12f529983c2052a949c6d126254926074954d00ed1cd68ea8735208d48962238472a43b017c11f47058dce1c128e3c51d278546462b6848f279d45e69cb8512a2eb15ac3e144c3acee130a8adc45d081d2b5636286bf0a192b26564852515a945662948527158944f633587c2a20f1a64a65860897c32f8419d8bb2a1e75c141ad507fa2ea133a83ec83910f5400e206855a9f83074419e8e6a9f3b12bc2874f4ba8c2497caea4f258c5e0fd2735c0f1089648b2731c05f220d38d621293fc9c2716ac8bf47fd8a2e106c3fe91d4931b01b4b7381110069261615e95b892df19ac8c8496783a6021c07e924892cb074c0c2494b80c64aca4a4d21d04b922560448085055e22524a2c0f105ca11cc3fa87ae927b104cad34927878a00cc12e491d88a24d4248cc44909c24d42486c0fb00d6079496e48f181120b1c06d48eb889a0df41d848d182225762357c37909760e6a265c15b02aa3c6224fc5672b55059e0b388e485fb05547e9424ba1da0be489e416782ce232c10488f100de01b428f813f1fc6401c18395610caa4f7a0b3c8cb0dc208240b388f101a2033c12580610af615f4390813f11d6127c29d88df09960d5c46882fd0f661fe4a0b94e10ad624343e144cb82ce033c06096cd041654b4aef424b8a7e145446586e10412059c06980cf027e2464483917910be1ec412582fd0b6e129426583e11239132e48388f1027e45e442f880302ce1b843d882fd0af647ac3579483066621a43b684d5023a5ddc0b142fd8e425b3419988d105da0bf2125c8f101a6033c06085670aea132c2db88eb040a15f4125491f81d201da48ec06f00da01ac18388971c123f6c136900a923323c406780c104165862486c327110f19b445e424d8dfa3f0a104c8cb11e2034c06785bd04120934472890d0a2a411c42f917b110e4a6412648918f9a0e72443c06f0b0a221c93b449f8046005c48e424d91ca23c4483890d0b0a0182125c06d1c6a092c7a581551e49092e0a8815b1f81082610480d3019e16f4478807100da2434126824b11c90e4e0a88fa8849b4a4c478824d0a3e0934478820912ce018424f93f30a4a2552126c90d0412034c06785bd11ca23c4038806d04971614709902902a23e72104c90d0046005c09780d3019e16f44788209093e0184125896707260932443c88721dd0e4e48c85291319093629488728497082424f80d3019e16f412580d3019e16f4709806111e201bc28f90ff2af244ca125c8f10a3a01b48148e1302aa23c428e86d9238d082647880d3019e16f40118017094a159c2ae820900c2239470989070a3a04a403681a12052055484b420991e21614472416791e2059c10486e70a3e2392104c8f102ce14a448341678726059c030890682cf059c1c9893d11e20344067807100de082448386e30dca1b9c1af824b12ca25a419c824d227a456487986f90c26456a126c167019e030401180170a761bec097891e841325141c988f109b209340b386e9130a1af4181892711e215f44b7857b01a2033c038806f00da252480190e705f2398c1ab93e11122082483f494980de01b4272955d1fb525160b38393127a23c42c286e31252033c060806d041607c409f8fb90df63efa49ec8f11292018437186e71296161449e439382ce235c1c9857b11e21bbc0b386bd128a243437588e50afa23acaef93e1064a2342731c07100da3ffc2729136928b232c47880d1019e0304388833906be082c18281f120f90e4e73188f12836059c43980c1019e082c377806f0046005c1828e6b072604bcb5886ed2ee207c44a2852d244a43b2bb8d08509e6420ab58c93d06722462731c16728361c4406080cf04161bbc069806d00d613642de83051cc5506eb58941b0dd62392a0dc6cd11e2059ca0d56b191e2059c06080cf04161bbcb0cc30500da235cbb888ca9cc740247318e72a8375ac44a552938a5223c24c6c06f00da43fc17c902892e305b49494881ad1e156a271c1ed1e25059e0b388e511e2138c4b888810a3a1b3437a886710be20e43d8898d2836232c37488fb0d9a0bfc35696190c31263636686e911f6232c272898d0a3a1bd443388392ef1603e17682faaef3186cb0cc63f112d138e4b888cb02ce2394038806f00da506c271813f1fbd138e4788167110225c4a0d88cb11ca147436686f510be1ec4b0c86af09c60bfab0cc16711ca1b3444088f10a3a232c37a885f100647aaa0dc8cb0dd24f7e47d898d8492225a4b8c8f102ce239448685851102258e28e8738910f01b417c90089103059c478890711ca018437185851219127e47889710b0a16044b1424d931a16144b3424b9232161449441678dce241c0b386e70dd623c448688cb0a52465c29694490af65de20b3c6e70d9a23c4036806b0046005c0b394490af6)) (q (ReplayFast.packedGroup 6 0x158aa05c53b2815616e019803105e909367df824d1f71604e01884b12772604c2ad4287b0b20a1cb7f5859806a060cb735851b0a22d0ac2bc46325c5615610b943cb0a30e54599548b8d7200ac0448019010a42aca4588d4b09b03ac0748d8084a708441328252acf3614c59e4c59940a2d841178a8e98a30dcc181467f8d92057433f83071a4d19fe33f8c510a4e14a40af815d023a1b2c384985124724b7cc26984f18b2538c15b86cb2cf1614e1178a8898b348e436481ff18b20c2c6cb8cdf07d60f646c895931b19613e3658b3ab09b03e4c26984eb0a3057cc24c6c9060e330ac1bc3d10bc931460af815d0d921b2c6289849306e2d0ac27d1ab25be014c6a0584da4724b7c66b8d4d07d60f646a395931a85612608e86c90d96316425d8b4298a361246284c598d9261341858c58b09b07fcbf19239197531666cb8d8b07ca330a4acc95929d207f462c584b83fe179a919d2330c1131663858c5901b561263648527024226daac0c7d704220af4ac058478422611615e8250885310a41d5495d87ea0fdc4ae9843885e4edac20c503283560fe1e383d11b5960f66cb83cb1b15228e01688a2b073168c2f358378d9214945b354e98d661adc0ec81d50a1931662cf94e892b3256438585e70bda168c8c24c498a523122628c6c90d962d0a52bcbe11929257e364890a92b31acc35b806d00e2143a451c70b0d961c2400c808b087e0eaa33fc67f11461b2436598371881228e364852716a119fe28a88a30a4e19fc4abc6c9141919fe28a86330d92256431c864512be508435983c30d6e1424232850f03c61c2433f983b12ad257e3648b7492b31b244ac8b6e92bb03dc07983f692b3145429388a292af01b408e870b0d96036c9c288e2914718cc35986c90d961c2435b88a312ba256462a89570c7e191c6289839307a314a4aec6330d661b2436587090d6e18e4322864318b225744af983f18b9228e31986b30d921b2c38486b71146294c4528a590c8218dc52b8a55307f0f0cc1ec50f0a12078c232867f01b660ee24986a4b0731b2c1e18c50b06f1b2c61e8645149d1abe02486aeb06b5fb42db583389c213746da57478dbe5d1a9c1c6cb27055ed61a6836ea2bb5ed48ae5831a7e257fac17c0f90409603e20495d08b671bac2d9872090d70cec36a863f21c221ac93e50af83be42baa97c4ab07194386124980e9c974384a978e4aa1c34384134826521754386854826f21c160b601c894aaacb03a415d8213007a0a5c13782e32aca08c2c15c5c703e560a603180e9057602f2c13c365057e4932c12c4ef29f15f9e10b93b4a6c31b2c9b057718b0255428eec6d30afa477283fc57520fd540e1bd83ff2a060e72026c04d2fcd5d3e02b93f8ae1b01748e654d78a465c32a5dc05d099d15662ac8320a93f1b5485154638cda0a2c18f831b0d86045caec8666a8a3109402a93f8a687042c087855c89ab15d426a528d8c6a1b5c8ef521d81120b2cc014ec7833606447635137a26e184c87151cb858a09525e7c613058a472a5cbcc1d179e0cec5cb45cd807e0dec20b85cd2069449e14e8417150d40d606f80769e8b3d14862912704c643c27a2cf4504e2099c86d4f45a16609ac8504f438b0245ec406974f0e253ccebfe87209e6315cc26b4ef38bca03f42f34ecb8a721bfa764cec9032a064476e4ec99d96066c81a4a7994f23a8a53bca771d2d38169a1869299573aa479b81931e91328679881931e8529e67a281931e6529de79581931e75223e462888f14e629f431a8a7894e308bc5b74a6fa8a21a72462c8c514ee29c431d8a6e993f2bc41178a8094ef18dc3208a76918b18fc3228647193d223e4478ca50c7a3282447c6390c8632aa3c3c88f118a0a74764404380860a843c3956a8f0352ec06d419d84d23bca099c1e706c615b42e086cb01c25dc40ce949f099a17b4a6b81330e1e1e0417e98230f26609c3a6826f04e21e0c0f981c130511e060f3903f06e6079c2f685e70cda4874012849126b504cebb8949f099a535c0ce83630b821e0414a813310a20bf26fec1f30f061eaa099c0e1008602443a3874d24d21e0c0f981bd016e070c0df81c11bfa042c099830d251a38140b08fef062e4032702ce0b28c63812a9ad53502c205548034781a9ae079c2b6949f099a17b40ce977106c61704c118781304a0bf4c13826f04e260a61ee8e14b04b527c02e98248f030384bb8949f099a535c02e819d06c617040e081f30f021d243c982fd304b4eec0945823b04605840aa8ff8b047609470342fdb046058417e582781c21e4c926874d016e1e0c0f9582582ae3982c11ce4902ae3802c10c02f0251607e01c8090a70f15b49c3581d820e05c2a6bc56d293e13340f385e702124daa113c2270525527ebb881e70ada535c0ae85370bda179ca4f951eb00f077418b875ea9af079c2b6980729ad606e22e94fcb00f5dc40f3981b0ada601c0aa85d9293e0584791581b83ce60742ec949f303560762b69806b03737dcc0cc1571bc5527ea4f856d0bb2078c26884a9028d4abe10f862304b53eb67d684e51f3d479611391e49c434abc1714dfd9bfa38840aa8faeb02f09b43098724b02b0df422683b29bfb05840ab8dfcb027077c0c257e583c6052a265c4cb2fca37b2c08c7ad10c91e7610982970f395f1601980312f895de604082bb052e) (q (ReplayFast.packedGroup 6 0x3a4474b807f037e019c15e92bb3117140c75552bb88964aeac44cea7288e03ec1e78e931b960584754588783ca1c7c33291270b7d621607c98839d2662061eb81571d5161fe0e182bf0fb561f604082c30ead417e05a80b920bd515622c871f0bb216f29d2c0b50172511c82fc449088e112c74d8ea31d4a3aac82f941aa55f03bc0f3837d00d2111c0418e9b255e51543ef8757038607140e081bf1d3e3aac74793a51d2161ee9548ea8a74b111c20085412c764e94ad9587983c6051aa2ad25911d61364a2a81c1037e61e2a2ad2af00d2020c22380ef0fb61fac1f680ef088e3aa4a2a9352a55f0ae415d82bd1d324abc74b545587ca5152c3cce8f28563a42c3ac03d30ed5a560a38e8eab23085ca148e94a7b73a6474a8e9b055e0a5c9ed5429843e3a641158e9b055e0a5c1ec83cd1d5a52ac9edc27113d92436228890d1d5508c69ed8e97057a01a41f683e51d523a841bc8e9d25be46b474a803707d608441318ea7089203c448c95910fa61f5c74887852462093c17c8e9f04620daca148e98a7b70b3c311825b003a46b29bec3ed1d5124f61bc84490042181c74d80f10d2e4df43098e97059e61d41d8969508be3a9491293db12795a5607c806b25c6036c74781d92d2961d630383790fa61eec49e8ea50fae206c22f8e9b0d2e61d4324587781d601dac3ac6131d2e0b3c03787d90e8a4964010844900d203c49d394ed1b9603e406d81bd03ae1d5c15f8e9ea6fb4df41d958738c660eb4233851507de014c8d6587181e21a5c23a586f87da3ab2b46cea907c63a82a76c0831d4a02049e6c6651d310b9614b826305c94df6b468648a4c3226474a51cb80ce1d7412087e100261002486c44d08923a94753808b12193ee67538611057a000c66a87530892112c7518eab20be3a4c0aa8e8f03c63ee2001c00300164df282fc61103b21184038862f0c423a5c75682bd04d6008434493a901b63a9c07c8dcb2396417c75251cb8106111c3a9505f8c423ab407c8dcb0c5e3a5c135861103b233549308e9f1f723a3c82f82f91d42472c91a93a69f730f0c7dc5261878603e431084610e3e51bc1fc905f99aa15349e64fb9828e53b4089938a9bfb33543874be397c63a725f6c2d10e3e38f25f1cbe31d264b940888e91039607247558e9f06d64bf25f1c1bf272e3a42118c213052e08c25ecd24f06ca070c6fe461d8c3e18725e6c5c90b86417a11ac27104692efe2938529188d2e5e5ec852517c52e56193832b15f52e265cb8bed066a2efa556cbbb18320cd45f54aa7954e2e5419d8bcc954f0ce419b8b86954b2e5c19c833717112a6e54d8a9d154e0cec55b4a9b95362a9419a8aac9c5303c49304bc3a10638a40ac8fb8944b28945e14bcb97fe2eea5c9cb9306762f2a789c15902be0584789586d8c5e4aca757ceaf053a0a5c75a4eaf9d5e0a647e4586b99820d946624ac9a2b22b22c34c5070d8d619e4cc8121151138fe2b58e3eb0cb15dc21c4f93a8aa3e4a7d0d8651f42105c75358658832104c752532381d64c8c9125863998e10a4665586188c650f4317803307894e8e22493a2b0bf017c1d5584f8d920c2c6c7583380aa04c2be9d7d108e510a602c86cb08515f463f687dd07fd10a61c0842899df00ecbe18ceea44b104c91252e18d96007497056e782aa349a932c1d524c9578e36495e2ac671b241858cf4ab7b19fca63c6c90d96531c28b851d1685531e36494c7309d54ae5298a7314bf146452f55259b1a13946ca4d0d9a1a36cc67c98330cfd531e28c8b66a6d31b241858cc29ddb1b241818d969bc30c840ee831a833b06746f08dd704d6374a6f0c26d04ea3bb20cecf01033a378285ad7af2fa1427e9b4952b1c6d422609089b8a07712f48bd86a90e2540de1f4897e9c97392c82a826d1c4539367e1908920dd392e13982671c4938f636186632ae12e16115959a93270cdc19c8b849323264c0f881ed1321264e51e81eb132530162dd878101b508dea9282371bf609a47ba4bdd822e061211bc23704d637aa4bfce4b1c9a25fc81b8e4b1c9a25fc71e4bad97ba2eb419a8c049c9b392c138827304ce393281bc26b1c711536213854d303540be25196329957022c044934091c711ac2e940218042238c01088f90c6e19d447f4903a07632aa471c9030c8e226a3c3d0ab2dca0d3436186751cb10086010890a8f030334064808b010e5f4a010c781019a00b4319802110820f1211bc26d04ea3d9a010c781019a00840458085005a00a400c802b010e18cc81794bd10aa486446796e7079e0f24097836b073e06cc46e909d11c608dc3c3502f8c661b94bc84f79853a0a647a947879ef21e1a76ac66d26ad22de01c91ba8f031e0445b4989a16a3ca24c3ced5205e065479c4781930e1e0418049878c66531c3804781a926008406480cd017e032c31987810112021cb72834d2ae21b0cade8e5892ff09b413a8273213d22de45b897f0c72190c4c3867513113c0e0ca8ed69d9b40dc7814a799d9a29e26eacdd530be374414b8dd6b0bf0a6414e8e3cab7b1afcade4787810a021c0d9808b1eba3e4430387871d493de604294551ef152ae74a86071d413de60458085073e02247bc51278b7a15942b04f799ebe3de475391271f25396606680cb01160224a55452b894614ac2874e3b8672399a6eacdd51c760a8472c585d8956) (ReplayFast.packedGroup 6 0x13642c7400f801e0e1c2e485150442119c66a8ead07f21a5c23b84110a2201e433285531d2a3a6412a98970c5646fcb6b425580a21a5c66a8501237e50f411f8e97052a09ac10a8e2883d308842338ea51f42111c238407980f2003e1ec800e80f3003c7568271004208ac0388009079a3a84a5580791d3e4d6cad193da80f31a5c2e4822108ce21943d487af10561fd4324815708ee184474798411f41003e0b08dca80130954753800f08963aac004938f1b9500260048ea30eca0954753800f08963aac0f18e8f03b2055c749400f801e3a4c03c8dcb03d23a7c0f083471d1d07a603c8dcb001e3a4c0048ea3068e3a3c1eb81e303d23aaa1a3c00931023a8a03cc00f1d2601e403f8e9103b6625203cc2551d4e08841a380791d2e06f45e78ead04da60943a94bcf80123a8c1ea98a0801f09547538221068e01e474b81bd001e074c0eb8dcb1d223a7c03f82c50ea61efe1348e9a844303ac0778220868f18440048ea304aa3a9c1a38dcb04623a4c1e683d71d423aa42e494ed00123a8c12a8ea700f23a5c03381bd0f7e506c26c8bcf017a1f6c3e587eb08e2104428885410b5a163c7554bcf80f262a474b47bf84aa3a9c7528fa106f65f442384347868e01e4c128e96868f62840048ea300f23a5c0de83d507923ab4750826d007e53b44a5400984aa3a9c03c8e9700ce06f406b80d50892002474781e103b6078c0ea8e9f1d223aac74982c500fe171c0778757017a1f6c92c87bf0fd64c746e592bb08e21a545e784db1d52628c30886130d263ab438883e11d4200fc7d0894b0cca09241a358a38e4a0ecc13683791d5a0f847505465807e3a825e7c0791d2e002474781e11d3e0b140de81db1d2201fc12a8ea703aa3a4c07781e31d56019c95d8695089202f43e5875724b2171c06b80d5179e164a98ec2551d4e11240048e8f03b63a4403f81bd00f23a5c03381d51d2603bc0f08e9f058a02f43e5875724b2078c75580d701aa4aec34a82c11d52136ca328bcf876e1c44308869280130954753844900f23a5c03381bd179e3aa4c518e9301de00242728eab03ca077c74f8e91058a01fc3ab925902aa4ade6e582c187da0f8c756931d1d41002612a8ea731463a4c077844900f23a5c03381bd00123a7c0ee8e9100fe629495b98a504aa3a9cc518e9300123a7c0f28eab0b8e112407781551b962f3c75480791d2e0b0474c83e3076e3a8492c87ef08e219947d058a5b1463a4c0aa8dcb179e3aa403c986f1d2d002612a8ea731463a4c22480ef02aa372c5e78ea900f23a5c162800930df184cc3758a384aa3a9c22480791d2e003c0e981d903ae372c7488eab1d3e03ac272885a979f0954753844900f23a5c27081571d26003c0e981d71b963a4474f80eb10b5095674d98a31d5a2f3c6e582311d2601e474b81bd04d60af407683e907a60f7c7548ea31d42184c1bc93fd04aa11443ca8eab0fb2078c1da84e11d1d628e5e783eb1b95495e1f38ea8979f2f3c75683e731412f3e03c8e97314e628c0738e9303aa3a3c0ec8eab03ae3a7cc5282f904da184c2728bcf0026495ac51d8a700f23a5c13681bd31463a8c30993fd304b0b14c128e9eb1530b049e658a7a71e3aac22898a59d46628e1e798a084ab02ec03c8e970c26114412a8eab03c6079474782f91d3d624e3328ea4a71f078c0ec938eb04b075c0f0938fb12a3a4a397c0ed01d2088674982311b9501e611080791b95088611080d519aa628412f938f0c5a6092110c0d504b2030c00e91ab0442624c7474221842e087c74c82210e5e3a4c0e981d71d220c8c74f831313c73a6474a8e9b055e0a5c4f1407981aa096406180788e5f030c06a8259003a085c8d5872f1b954a6e0ef87208e5f3a541378e9a83d3030c06a98a11b9646ac00e81e90483096474b41e99d5262846e582311d26055c74781db1d2201fc0d980c32356014474a8053037a0b14108872f1d5a52ac133929b048207a44ca529bb142372c75482311d26055c74781db1d220b143978ead00ce01fc2e281bd0c263a8c1e98ea725363a6a397c1611b960f9475083d907d63a8c75380ef0e5d6286754944f02c20754749589f879e3a9a1a3c3471d314d2e130934ab13b58640408e98b13703ac4a55899a356372ac4bc463078961ce15d8e9ab0af07840a3568d85765646b0c8e98a71f096401781488ecf111c1bd83fe846308c4756938f1d4656443b38ea930e63a9c1ef92df2956003cb0c93daab2308c475692df1d2a09c474d5435859e615a9c7c00f2b2250f249ec2f9245e1e543ec84e12b6d192e1e98ea6801f3a5c1188ead1d36192c751800f25be0f34a5593da8c9708c4756826b0ece3aa4c398ea707be3a841bc8613057a03e48d592df006e3a54a5582110c951d9e1188ead07d24b7c75383d71d2a1d9c751423187b23a8c74d823124423a3a3b3c93d30e65a32007c46301f201ac04494d505963a7c06d92e3058a07640e98e8f1d560be4a1a938f0ece48c40078211049e098c74d538fa71e1d961eb8ea8801f4b7c74a4009839a019417c80090eae1d8c3c7800f04ad0026004800b0ec962560aa8e8eaf8f051c08997c6a46b48d403b589382aa372ac48c1551d25623e0aa81451d1d623626c84e52d294e860e781cb038a3a3c74893a11d25568e756869701ba119c0f380ff310a3a3cad196190296))))) (q (q (q (ReplayFast.packedGroup 6 0xa400484450892036c75380fb092b511c2dc427d8e5e003c74b827b02d25fac74781c700063a8c95d81010012036416882cb1d3e3a6417c831304fa050c0b98451089215047558ea70d1a16fc93784af24cd0d063978e9a84af4d1412b41e98e3e39da0a1c0031d4609ec747807f038e040495d876309c23aa42728eab00ca1d6c3e0929d0ee64d7c1899309031e0d041b192f71d25003e16793da8007003c13d8e8f0276141474b8e9b03d2372c24a81430c224aec397826900061d4a282c62f0285125628284951d3d1416007827b1d1e00bc17c8e97059e096224ac4951b96111413d8e8f004600a4004988505a2036a24ac4450286003c13d8e8f0062006c0118029005e002466a81551d3a3a4ca1e862b0c4e3a5c17c8e9f05a20dac06d83572c524e920f4c27b0eb23a3a0a1c27b1d1e050c3ac8dca8287003c13d8e8f02aa3a7474985051d2e0be498b8e9e801f118c13d814323861d040078dcb1d36513c1e483d5092a3a82007c1430ed21fd411883d3079a0f5c7498ea71d423aa42e481e9001e3a6a3bcc77900ed1e9e13482550ef30014127414384f63a3c0188cd50286073c0e081c71d563a4c7488231022e04646e5877904f61e46278944e8ef34e2c1e2414384f63a3c95d81010062050c26c83c50c221d646e5944f02aa0f3c1ea8e931d4e3ab482f82210ef218bc74b477984da000c43a47598462620a2dcd8911b951416017825c892b4e9c756427d8ef21f043cf87750f1e085417c827d049e0b6c984427ba57604040188cd50222044c08a8e9100fe09ec24a82d105960b3c74d8e9f1d323a5c397831300ce52ac2828ea30f563aac9e68ea529ee113c91f450584f60b3c74b82cb1d32085400d80c51d361d640888e9105a23a7c189811306461254080802f13c614140b987790f3e516c13e4505803609ec06282cf1d2e3a6c95d91ab1b96019c397849502223a4403f85410a0a1cf494e844d08923a9475382550b725192282c27b05a204441658e911d3e3a6418982cf0a091d6613498988a0b3a5c10a92bb2dad125613d80c502223a44011802903960724755935b1d3d09ee00487591d3e044408a811319aa125413d8e3d0d8d09ee24a87910f7e1a4c34a8cd50012044408981150eb23a7c3f08ea504f600a401180db01ba3a4495d810110ba0d841af830d06c63a6c17487a70ee653dc755850526391efe66a80090222044c08a87591d3e1f84752861127161efc75147e18cc2199442e86c68f7f09ec014802300121e4406d80dd27b63a5c0888e91257611349fe81bf1d2608c43928dca892b00a401180090f22036c06e87591d3e4f6c74b806702223a4403f811502264aec0188cd50e221c7438f86c71d56072c3308ea5089e150c05e875d0f961f842ca84d90bf61004c4b837d1d4509ee9ed8e97224e3ab413d8ea307b20c463df8dca84f74f6c74b8791224e3ab43ac8e9f022a044c66a861d04f63a6418886930d46199474d8ea71d4a09a46e58231255e3a4a188c113022a2f3a13dc0310222044c08a87910052008c00480db19aa4f6c74b91271d5a187424a80dd0eb23a7c0338e9100fe4aec080827b10ba1b1c8e5871f1d56072c05e87770622198475251cb801255c242ec71d2ae11e46b67879086230c44a7b479197c611149ed8e9700ce0444748807f25761e423c6c44508c6119422f8ea31d561e347524759a7b63a5c03381111d2201fc95d81c92d9e1d64222879188c6119422f875d1d463aac75287e10f1b150c42e4759ad9e044474881c927b63a5c03f811502264aec0048cd50eb218449c5861d1d463ab4893878d1d321e443328eab1d4a11442a191ca8f1b4aec10a8313248a1e34b6bd25d0501449e1358e9a8f23198c33286850d8e1bb489397d08eb300a4011800901b65b3c0888e9127b63a5c08a8113006212543ac96d71d491d6601887910f563a8cb6781111d2201fc95d81c927b63a5c0338113022a00a4011800901b612543ae87e106fa019c0048cd508021504be886c70cc61d62be8c71b0a0a16fa3c8d6cf02223a4403f92bb03924f6c74b80670062044c08a80290046002406d84950eba1f843c887770202335475597d11d4a150ca7b83131d32198c363840106fa3a8c2839896afa33a44b6bc0670cca1d663ac8e98892b335424a8eab08a2113c7518ea5279b625c3309868892b002466a87ab1d4611247538495089a3a9224ad7d1092a198433b86c70a0a16f23d5c503312d1e46b6781111d2207249ed8e9700ce01fc08a81132576008c014800919aa02f422280db2dae3aac3c88449088e3a8c75285032716506a3c8c113022a044474881c900fe4aec9ed8e9700ce5b3c05e80290046002422280db2dae3aac3d5879119aa3a9ca2380fb1d263a6c6e5836504d20ba434a98891d46113475297d10c2249149e657d18d26198438d86c6adaf112c22898891d455b3e01180290012037411080db08b23a9aa55c00929561bb40a554ab822a044c66a85fb0d8d4aee15c802f04b24aea9edc02f04b14e3ea7b8ea4a63b1c7cc4384b30b7d4aee74b8e29857a3a6a5e7c71d2d9d20ae00481468ecb071495d434782c23a4a12ac269123d01e627a97e4801f20743ec8ea1001e3a8c224891926a23a3c26c84db2fca3aaa007c5c90442003c755844b038a61c42388ead0822144431085412836) (ReplayFast.packedGroup 6 0xd1c756826b06fe3a8c30982311d260b2c1688e991d3e49148e48864884f0dfc75183471d5a4acc74b8613004201ac00180091d361a5c1358ea708b20f7c06d8ea105960b4474c8e9f07d249147548795127a1f64747934d2b6d0ee602991aa86ff109c1dc8e9506fe3a5ca14825c86ff0d1c7568e9b087a03ec753869707723a5413882311d260dfc3f987ad10ca3a7c3978009057a0b94ad18e988773109c1a38ead1d3610f407d8ea70d2e0314a3a8e9704d60dfc3f987ad07710dfe21383471d5a3a6c21e80fb1d4e1a5c39782311d260dfcc4b988510da164ec458e8e884f0d1c7568e9b087a03ec75386970e5e008403580030c2218bc74b82bd04d6164c3d487af0f1e1fd4128820f04223a54028803506ff0dfc1c384271d41164e2c98e991d360d1c756862f1d2e09ac21e80fb1d4e1a5c1188e9300122194ad18e9e8b273a6c1a38ead0c5e3a5c1358611087a03ec7538697248a1e3c3d483b987726214747443d9d36118c1a38ead004208c4749806b0012036c15c82cf05960b4474b8e991d3e09ac10a843d0c2209443c787a910ca1a5c325443d84623a4c1688e9f03860b2c74c80811d360d1c75682cf1d2e09ac03382b90e5e0f4c753869710ca1ea43d2878f0fb648bc223844b05f23a9475598411d1d109e9128ea4877308c4749800310ca49b474f43af857a112430998710fde49643c79346868f08c474980751d1e055c9be4345800620aa1a0c2311d26000c2e385c930f63aaa188c44926350b061188e930892117c2328ea51d564abc2e398711d5908867518e97057a01a411084450006002422f84651d4a3aac041837d27421d5c92c988d076109ee22f8ea508ca3aac04180690442111410b821f1d2a3a6415d93a10eb61e7ca1742359d361a5c397825b042e087c74a82351d31095e001926d289d050e0018009028a513a09dc46704d21cbc7dc41199d5a495c7568e9d1d360fac6e5834708b2002411880fd1b9604641348e97059e188ca6e411981fa1cbc22c813b04ae3a6439d926902863a5c167811884af08c46e58077007e0f74750414380060024920922f25ca3a3c17c8e9f05a20dac21e413b8462372c07e845901120b2c97183e7289d0466004806f0c4623c4a3a8e99285e3a5203ac00300120512007c66d056d000e66a803100063a8c0a18e91022e0464007844508a211342248eab1d4a3a9c2ab840f0cc21b1c38d84832b49003e00782c11d25003e188825729da0d1475583b900ea003c74b80031d4609ec7478065257608c46e58e9b266e0d043eb87d924621d1409d87a68683000c751800f1d2e0d147558e9b062208c46e589850c263ab4308827b1d1e4aec032807504ae0ee4a769337039a3a7c99f869f08ca050c748803111d60ec475283790aae103c75084271bf90c460078e9705823a4c11883108583095ca7683451d560ee40078e9700063a8c13d8e8f00ca4aec0e081550eae372c0ab92590581095e1a08075001e3a5c13d8e8f2576040416882cb1d3e3a640e682f925b101d61a080031d4609ec74784e11d5213641a28eab00ea07040e68e930a0a3a7a03ac27b1d1e04fc03a8e9f00063a8c13d8e8f09c23aa426c800f1d2e0d14755802300520024a7694550a0a4d6c12b986f01fd01d60018ea304f63a3c2708ea9001e3a5c03292bb05f253b43ab929d24b21cfc3c782570c260ebc75680750ef2164a03ac00f1d2e000c751827b1d1e019408082450e4e01d495b425784f63a3c95d80650eae1e3c92c800f1d2e000c12b8ea28b270fb46e5450588ca1c7ca3743b9804600a400480dd0442036c22b8ea6868b0d140078e96868b3a6c13d8e8f039e000c751806525761cbc1a28dcb04623a4ca76875d02ae1f64160c2c11d510d16397827b1d1e073c0018ea309ca4aec134827d0c263ab4a76827b1d1e4aec0e78e9d00063a8c27281010ec60554a2782f91d263a7c1b5928884fb4efc4ea83b8828709ec74781c700fe000c751806525763a6c39785050eba1f640a1845f08ca3a94755837d09ca0ec20a1ce9b0e5e09ec74781c7257601fc03285050eba207494e925d001e3a5c0a18e9d05f23a7c13e81692fd600c400d80230052002466a87411d561d4c74c8345001e3a5c10a80031d4609ec74784e5038e4aec018800919aa1c442ca85930a82150c752840f0cb60a04186835706d63a4c38785c708463a9a3a9c0031d4609ec7478cd5001205a4bf58e9b04fa050c0078e9705f23a7c3a08eab09ca1cbc0e392bb00fe0194282875d103a4a743b981010ea61c442ca854331251d4e00483610cca0c349c747418052008c018801b005e1c7c5f683612dbe58a498e83208a0b09ec747800f1d2e050c17c8e9f1d3609f40b480031d4600c400d802300520024228844d1d563a9438f8665068b0d84b6f957082873a6c13e80031d4609ec7478023005200240a18e9f068a1114224890d092a036a1a2ce9b02863a7c397800f1d2e09ec74781c700fe000c751806525760404011802900121d743b187d909b213942708eab1d5211949ad871f28aa51bc16080fe828709f4397800f1d2e09ec74781c700fe000c75180652576008c01480090a0a4a743ad885b02861f743e084d909ca138474c8eab1d521e3406d86651d4a0df420085411cee16dc38885db068a0d94749450580063a8c13d8e8f0046)) (q (ReplayFast.packedGroup 6 0x74c0c34b8f81ea2e2e02a80ac93c72e045c749d595f22da45a996bd16bd24f62ce8e3e921b00cc478c2cb052521fe301824e90eb19041ad486d90da21d4713826520c521d613782631c4921b682b8e2304d24152070c04501c2064ca1d817090bb1b64b438809283e21f40a78e80905719b414582b48fc311ac34c47d796ae280c54695c516b11f061a697448f7f19c435247af8cf64d3a3d3c3950c111db637b81630eda21a23c6c78d0d9e1b545d847918ce60ada3c6c6d10daa1a145d747898062007c0944779968204844da476996721d8e09089ac8e5f563c39785270a5230ea3adc52718911d66045845d28b904ee09d8f011dd60a5c77c475380ca01a478f472fab1e1cbc638474189060832397d58f0a4a3102395d0051f0e054473747278afa320a392cc650b0a321a34fcc8918ce323a325c1df2e8518b60ef921e8c535fc43148f1b02be3822314c15902a637ba2dcc6350be2441a2cad5351785164e1d28f308a8f12842a3449586760bb409f85211715116e28c9664884f1acc3874367864e2c121a3d3e12f3642bcb80434583ca16f212bc66d0516199a127c40926cd090633994ac846b112c0e887da84630b44a2f4221825a383a0a1c19b304d04ee09d9109053a42ea09dc2a1053242c208cc1dd2fb101d6077937680171a4c22f866680131094058400380123a5c00198732b210026714800380ea04641188dcb00060024751800b288e417c2258220801708c403a85b91d1d002603a8e8f023208c422484948007000c03a8e8f0462372c0aa8e9d262e3a4a001ce9b023203741188dcb00c601d47478e9f039a000c3ab878f0fb61cec0048e9705f21e9a004c2311b96002401e8e95042e04640628258801301d47478e9f039a08c46e580630232037400187db0e76031444c813b1d29000e74f80751d1e046406280c100060204041800b1d323a940a18e950432398c750823500121cec920824111323a5a120c2f9049d08d608c80c50462372c1348240801304641188dcb0006002413e9447068d050e03a8e8f1d3e08c46e5826f313a3a5c17c889e827708c46e5826f0232037403b411982760464751807102863a3c0e681c7039e3a7c7488eab010e4d6a0a1c3450276046475182311b96050c74781cf04431e44755414382863a7c08c8ea30462372c27c8256828704ec08c8ea3039a07442c9413b84423a64044813b02323a8c0388e9b046a3a5c15e82311b961cbc031800902861d5c0418ea508b6572a110c13b1d3608d474b82bd0462372c397806301021d5c0a1c2311b963a6c11a8e9704d20884753873f04fa3a8408c8ea30792050a13ec03f30ed088608c8ea30462372c1e78142827708c46e58075289e0464751813b1d56112cc4f413b82323a8c278989f0462372c05c81191d463a6c11a8e97088e3a9409d941a8233000c0048119017209f208cc2211d4e08c46e58e9b0e5e08d474b82bd04d20464392427d86ce4d341b3806d04fa11342138ea484fb08847538e9b046a3a5c15e82311b9609a4397827d0233184c08c442784423a9c004924b04423a9c74d82351d2e08c46e5826902320b2c3098e99248a1e5492087d90e760ed4003825486cf08847538e9b046a3a5c15e82311b9609a408c86130e563a943328e99248a490439d93a7289e0f6c7504221875a3a6c11a8e97057a08c46e582690e5e002411084490e4a18443098ead06ce3a6404482cb01b601b4747842710fe153e031875712964cdc3c78005027e093a213c1cd0a9e3a7a1b3c2351d2e08c46e58e9b04d20af4224872f0e4a184c7568611075a088400183671d3e0b44213854f1d1e4dd40438e9103963aac95481428a9f000c0048cd5038e073c0e08e911d563a4c99f869f0e1e069421ec54f030d109e11a8e97042a020422482311b963a6c15e82690e5e018c00180090eae4cdc3c784d9049e04fcb4a4367846a3a5c10a8081089208c46e58e9b057a09a43978063000600242138757266e1e3c26c8367049d109e0e68be31d1d08d61678234876f00f413780770e7649a4a17427b842e50ca11ac2351d4e01bc08c8009004249c211ac06f001209ec756802101b61a1c11a427b8c460edc7518e9b0012096c13d94dc876f1894004846329b90dfe01f932286cf0be4b4a4347b11e3a4a1a0c5c326de61da119c265042200f4c3b82330f121d0a129c253058300f491a42319d3608c4213861106fe3a8c1a38ead004201ac001800905823a9c22c83df01b63a8416782cb05a20de474b8e991d3e0fa413592451d521e5449e87d91d1e4d341da42c18462109c308837f1d460d1c756802100d600242248697087a0b3c06d845f05823a943f7837d300908c61a38ead018a3a6c2ca8e97046209c49304231884e165474b862d0c520d1c7568e9b01f63a9c1bf8ea3089218440048cd504623a3c1a098710fde49641db84d92f8d08c621385951d2e03ec7538e9b01ba18441bf8ea3068e3ab41188e932d1a0704224806906ce1f443ed800d07650d9e34b87a506ce0ba22cac37f1d460d1c75680fb1d4e112474d80dd084e18441188e93224e0af42ca83ae884f0dfc75183471d5a08c474992b31d2e184c21380dd01f6449c74d8ea7075e0af42248595868255649fe4427a566109c74d843d9d2e0dfc1a38ead004201ac004843d01b611641108ea6887b) (q (ReplayFast.packedGroup 6 0x21dc4079177135e58ac8b995fd135614bc2865177865a26b41fd87c30ade15b428895fd0a261274b2b89aa862b0cb44d695e505e61afc36283fb02d20c54aec963b2bee581cb25927b10ee26ac407850d27ba14cc4d74c998d92095c145866d27ca0c6c6f082d10e1e0d7c2a886e322ee1b1a640c329136d30fe61f8c991902145c62e546d992231dc2c28ca6a8cb0564835545f80ee40d401d8002a8bb0a2c97653b3a68a4ecc9c8545b8112573295ac07f2569515632c83d52345514e0ee831517b9513e07482752a9a4e9aa23cb690b1a2d22635cc6b192945f61a6831a97ff2ffc8be964aa12b511c84a85c322d5511e2e2916aa8830dccb394f79845e2a62658c4ab0a1932be0018f7b05323dfa654cf79000532766578cb10c6a32a262fcc5f0a4a3272a1ec1b3037615acbc3543b81020aec3ab4a219c7a2b1250aca191442148c50a52d1a69a4b4447547ff872a1ffc3d35429887e565421c541f88be53f2a05c4a902511c5e36b85810e2d4ff60ef8188a7b711ac34e53cd8a4647fa9dfc6d10c7e1bca9dbd0c32246098c87653a581ca4e9278ec45f081d32260eb8c8890b7111c42d4df19be2056478e435d85a20d72844d08916894ec6170898e826300c400f81308f3b03a43ce53ad8392071c80653a5882a4e929d5c12115fd4e96223878aa00326dc0908b429f97402c7e5860720014e8e7a6980b1f854e862939780a73332642928c5c83df2d844d881ef16352ab616282c321b12a9e5538aaca71f044cc2b418b831615829bec33b24ed480e19d9202a6ef2c0419489aa9d6703f47594e9f8c6a3a7a1d7c26b075d4dce07793a2a05f1b2c8174405880a604a9b7c08130514d7e0ec9372a69f09a4a36534d889a4eb29a3c4130ecd3fa62b68fe8a68b11249a8516f8ae6502a81ac039206938d62298e34923b136c48e402d805a45ba984c6ef26114d0633882b6a66315bca734b8f835a2e3a5d7c1a1175d228e04288a2831b076c0c6532f81ee610a996c35330014c8e039932ca63b1b64bc9531bae125dba98bc0e9276138ce0a98e32a2df00648b753098d9e56ba97bc5b12d014b6604d95f2a577199c23195caa56f08e411e821929454abe07a93b6a51303d4ac1464b8aae192a903c05b240d4a06094812d00ba500a938c56f0bd949a614c981e887b00f413998768353077c08581a90879494607192510121499e2b685390bc94986166825ea4af0e542919830a42314a4b099210a47f172c2a2846707f66192918d6230ded48be2f897550c6a58fc3d351f18b0a54c23e4c6712705155636286bd2d9a15548e845f98be217e43e4476d827e1db2870c6df21c1472e33983192cbe5b7a8e4d281208d470e33884eb056d449e09a85129ee7126c36985231ee50fe61fc932f07ed442632a94bca20f425437e9080a1634e6c287507d83e214942e7505fac5e58c2807c2ed29353fa629c84d09f8f53243784fb9a8a61bca798c57123e13c7e1e186ed09461422780c12128f93be62b8984a9dd717c4ba34eb388b208c2757c5212f293ab63b7880a9d570e54b32963f0c1112262b784889d5308749da4ea78d16036c2d88f328b5316a420580db1c7f16b471f4ea5845e2db2751c11305e93a86247853e9d3f17c4b18907d2a093a763338e9b85961a4a74cd4b30d313a5e2b984ce9b97372c7578eb29d2b143c084979e9d27097c166831a9d2316148f54e8f852208a2740d0651fb605547274e7b8be21e9a73cc22b24e538f62928a8892fb0bb442b496189564f42464c84d107a5d1a463c44908e51f3e022839b0f9e024a45ac6a70e291a8612786c1278517f628e904689d708e411e8671254d11069819340847713d4a1540259cf206dc0dd80251c7a08ec22086cb0216532c24980fe888308ec3658709004a38f4168871f1cf206dc0dd810b08ca13ac2fe94b52b4a5f0c22045fd810e07941a28e7708f6155cab944eb84761b2c38480251c7a0b4438f8e79036e06ec085846509d639dc2ab9359025e50fc00e97f3284d13ae11d870905a21c7c73c81b70376119427595a524ea4d62275c6cb0e12042c38f81e505a211942cb921f062e39ec9ac423b804a38f416881e50e3e39e40db81bb0216021c232836102fa0c542df95b30d421c3c37685fd09d61b1a012c2d103ca1c7c73c81b712c239e40dd80252abe1a82012ce790376557c0f2871f1cf206dc38781bb118e19b432e897d0c3e18cc038806d002e0ccc2328e81119216fc2958025002e08ec45a48c98e3e079416888c89d03042c29b812e92fb39e42bd86c900c25e2435048c78e3e079416888c712c3232493748c79cf2557c350871f03ca0b4423288c70b7e23260be8360918f01c403786ed2f1e381245ac8b506b6258446485271dfd22d6037806d00d625f446388b5045e0bf443646a1a8024cfa2fec5fd2732013c35080fe89d713ac24885ec9cf759242074e798ad615c4ad94e3d8e3e0794168935b010e0d7c0db903f0ad649ba714c6232565062e0c2818b03be156a704ce7b082a39e26feceb7201d372e0468eaf1f8e0a847f44cd5811a0a6477a4c8f9366048459f40b181ea02c2644d3310e41321e2888c7107e11e76189879c98e3114c2074c49889e510261dd8770892555a5f6c1b700aa06d25f1c05b00ae06e25e7d3ab11d52f0e085818697630154b354baf8216) (ReplayFast.packedGroup 6 0x166c36086610ab5224e29986c68e0b0bcc0944533802e4c0a104c0170b363b6418a41678ad24c2a067d6cd0d7a159444040c18a3a476a038d71b0fc101be2b484090cd64f442af919309660612036c59b0bcd01aebed81ba80c32e3c0d68129025a043c3dc4027862e0622011ce091bb5005e44b8017280a0184bc488fa802f005c013940500c214cca24857b2f6618cca818611049224a4ba886d71246417c4bd4017804e005c06794050046554c09780610a6601b403593ed2a7655dca424027819e0184037806d00d6008c00b8027025207fc10495390412018406780170046009c09481ff11620304038806b02ae05642708e2c8183018400b8023019e5014013812903fe50240b380c12a3a01b403582fd1f65082644b816700c2501406780170046009c09481ff11ea5024a8e806b1caa3924060c66d23f5009e01380cf00da059c035951f00c2501445681ff0ada1b24387951d0182005c8b780ad0412197477f88bc804f0184456856d02ce135ca028705019e5474060806d002e45bc1ee92670bda07fc01380ad0cda1974449953b2a3a01b40358e3b12b647ecaa448ad8e0a059ca0280610046005c09788ad2a7622c428d8655122922c603094052f1254f2456c017019e008c097816700c25474036806b2a3e07fca708f2312b65482382c167280a018437f86e5115a245438288e4915b50140b380cf0dfe1b9435e956100c25474037806b0046005c2b695b1025207fc77c85ed0af6119c247897f116222e4459928d11591c160b380cf00c25474037806d00d6008c00b84b70a3604bca8f81ff12fe5384a908f2282cf1c14a024061a80a01842bd980902cd224e44995211b9556461bc839a8edb14843b6558f860e496aa02d405112d4bae2098544a3bb14748ee4e73a1a63a2413290fe9cdb09a47f34e6984c632fa70fce730b8e39ba6eccdef1c3e37647348e6d25d639caaafc2490c7a5662a02d51d060e557a4adc06f00d6256ca028deb04c637b2a02c26504de3d9a7f2c6cb0ada4fea4adc06f00d63d3c6f482691ea525567b38ded04ca3d4a48ac95b12aa3f9448a53ed80de54ec7b84fe5819e01bc0368023002e04fc7f1953b27da01bc036806b027e3f9470153ed83fe04a27ffc51b23a93f662b393ec9d975d247bf4e4b9c06098c7004e3b82be05641328f149307057c0ac8f1892d321b4c11816102ae0bf41318e02926b09947ec491b9baa3bfc0ac8dca920f3b2c29c86bd2b61237e72590611c6e099483740cf8602033a013c53d0d921f0c8cd856f0ada009a46bd2410e760952465c1070a55221e2a0840e8a5715040b8424b827e3efa104c06d00d619b415b870f171e333c67e81511a25034e28e91c881a302a43c840cf91ae008c00b80cf096e04bc4c188cb00da01ac00b8023096e04bc31485311c1e177c472813f1a0e1c3c1958886819f237c06880cf00da034c48d88cb1d5e2392069c52d0a6e059a068c0d3120d033e069890700da01ac46f80cf0b2a14b429b8208819f034406780c100de01b4105853711960d7c295824b200d14ae06880cf11960d7c060820300da01ac10585370c52068446b807100de14844b4852b0d7e501449a81591cce0be4727496980da01ac4b48e3b067205647ff493580da0c947ff83391269560e26697c28e0f1b9438140d381a6468c382c5350a7a059a069c7050caa195c06880d30d251c163838705113a0822aafc06f00d625e2aacc5f12e21555e2b685e4aa071684a2445f9aa064f022fbc5f70bf1459e81584e522cd55361378e52aa6317c431a8608aa0b0a4419054f780ba5c5a9f1c66d27c64f92a76d6831521089e3638319044d539e36186bf0d8a5ccc31854c985da2bbaa5ec079253257daa5ac57509ad2b16bb98acb0a322b12a59c5231511262620a8844930f261c4c454ada95a06540c98f46a95b000c0c88ee29d8b021cb01411b8d6e1ae408d4987930e066c0c88ec4a88f5bd4a238b54a2db1c2c2f2509ba13617248b654ab852e3b9a838d0870d2e41c2767c07d01063b3aa51c55308ba0e32a3ecae105b6307a943c447082a11c49438094a25b14dc811c56d09ad407627084dd2259405e8119017089e4072811c451089a408a75dc4b3096200d26feceb71bfa3aec20c901ea8eb19cc3a054438a32148c52e53b180820654a2152fd82124a140a352d38bda07642f251d78d123a72445d2db091e5e6218ac7210bce3acc2f242fb862a19dc34282fa862b59cc4d295e50516581c4d083390db61c5443c87b51116378417583150cea26cc8eb898e862b2694af2967305164b4c97e866d2c12002c18a89b091172694af2967325a64bf493d82570516222caef835f01b60c6c18f82f305e2061c20698590132517297ec6890cf60bee17d9608a5a759cc4d295e505161b0c18d92939bc24b4a93dc45f04ad45de02b823c993318dc5c2929285f726944d9927b05f617bc4c782e10d36213441e974713410bee4d289b3111626c4af2967304ae577ca2e959b00ae08ac939963719320bec20696de862b269434296071342592c43d8733062a190c4c74315934a4ec434d42fbace6579464c86bf05d61b1419689a104ae0a2c3368315063e0ccc97e82d122ee1a1433b89b32c121b7c93d898f04920b8417d869b0e661eda93dc635136145de19689ad13420fecb03959d2c96)))) (q (q (ReplayFast.packedGroup 6 0x539ac00cb3b12f62caabffc9fb045e2a124bec49d12f92aa6192832b15515ff6557832717895f6e2b895b0aa5b052ca1592dd2a5956c637595b0abbf1bacaef5539869a54e2354c5230d514ec607293b0a0bf1b5c82f526981be49a29a9c0ef26a55c0607797daadab1afcb8044c989925b52013c1dd004d4fae2b593ea880b15a4202535f81fa4d7a767c07f1d9d4cde0349336a6ff4dfc96d472d80ce1cb21a0c0eb068158be321962ea93b0394a4e45a9895616a282fc64320bd5fc601f8bceafd703b4c3f4075838a01d2129c26504a52f660768bd885cb0aec17249598a6225629a9c44926a55f6e0e2982a931b5b944c657d984d22612143d6e5050d5216b729484ae031b14b809312afaf0e0cbe8c05d07555f368fd81b4af571bb41e184a30a5a5e7abccc151205532266448720af2b1bbcac74a31946219145f3495b8722256abc9cb1f2f1f0c94585577daa763abab56d6ad16355a961d696a4a9a7030ca694cad994e18dc65655b18a62577a254c14925ba12a4ad84c7d98ee18dc63e4f1f8a5a3c7ab98d7312efa26628bcc4ab22f15e16502852313fd45668ac832f1352148c4d7578195de148c574577d864e268abbdcbb90c6e2ef250fcbb90c8a287abb9c6ef284145e61e186ed22f26172bb7c6d30daa2eaab3dc56d2e8559c63209608ab97572c4d856258a5a4fa2a73c2bd24913c0eb298c6a9887310c291977a971306045c4855f0d8a42ba5c4c1810ac12a965528b889d8f1ae4a734a7794ee3b1c7819030988f59c46234c178daa59ea392c7250b025892520cc170c6e19145205761931e0cbc4f057498aea5d0ab75d6eb161d5d1e571832715015d0e37683c30a5a128c74a93e6ad2315ec71fce3f09565634b4844ad806212b4bcf574183ea0dcc0f281e10a155cce58383271521589e06280c303f60d841b94b95972a589c5425731865e0ca4541571b872a2feab8bc32f131d5b3eb6782b0ae2303d415957098ce64e22b80c59b28a61c820c3c1df030d5bfe645857d18f54cc69b885a12662512275dca95065e26d20bfcebb02fe4ee2b7ac10930f15b4e06a96d282575ef409556e9814210fab6fc05700b606ea625c5270a52312ab6bd28b0bda124495656d5821e5f0aa21c0c501b2125a527d443149d16ee0f285ba985f148c28c8c2eab5f50acad756d1b12e598a627c0c50159310e627851d188507ae0f589c4ad9f59b415956c38afa325ab5ec7bf091b3acc1b7447d891a11f406d56ad864a2c1a0b9c10502e55a561d193d2ad1b15943874c17982e18fc51f5687990a53b253dca7b2d0d321631b8645141131ae6358c84ad0f29d431f8ca2ad07191431f8b6a94f718dc3228a7aa9a707d42b5817729a538fe2558e3ead031d6c31b8bbeacd727e419389e0acaf030c06385baac7f030cb985635a4b261f2b14c4810926036ab11c7f92ea9311ebbe8c46949f293c28e8a50ac271c2435256038b7a077c2b055ffa00a05547375177856245dc15954bba9761342af9c5270a422cdaaf2c1e501b5516e8c2945b01b53dce2c28f72abbf168418a42098aca08222ccc5990816156a348c46529291a3e348868f01b557662ba93e6ab9b0afc11a55cb865a2c6aad7c1091205258e2c2896294d332443238a688bff12b42ff55a38d0e1a249ae97ab01b53c062938f009c5b15dc7164cb1afca401a2cbc597196156762b5940c92b715dc4ad55998d0e565634480daaaef0acc8df917684ef09dcae2555381ea0dcaaa4c6cb265b15d4a0050038a3a400a2d3c34d2dca540c2d3834d265a5fe406d553da6864a02a5bc22b296d54ee0ea814aa5a309843334fb385fa4b4482e81591f654b4617e8e229d07150c9684ddda04a404c20990208047008c741841308323772a9cc8d5289101ae03581b8aa4315d4a8ec17d27c5540e3718314a9cb4e5caae54e183ba5ba2440d6d52d9915562aa8880a8b708042f64187a736061c17996d0819f166c0674017802e516a762c0171d893aee00b8eba862b005c18a5207802e481a95dc017257516a600b85a89d67005c7594ea7802e3a9a8e5c0172395110600b84408eb3005c3ac54d5802e53922ffc0170bfd1ebe00b87aea497005c9254e63802e398a118c0170461525600b9760850f005c1434c05802e30124acc01712b13cce00b8f32a0ff005c83f521d802e4872a42c0172dfd512600b97fca86f005cbff5405802e600a4b3c01712cd4f5600b93d4a7db005cbeb4b99802e2e629aec01726b94f4e00b97cc88f7005c23d52c7802e4b1a9dec0172dbd4ea600b94d4a6b7005ca1b5303802e4ef28fdc01727a5472600b93a8a327005c9ad40db802e036a8c2c017230900d600b8034a2df15c4a0050038afa47227d6c59b27a139562f886dd2f0938ee7d68f269c2715ac709865b0f851d7e3af855e9c5b005c05494232a7e4e744b381b89c1319cc3e14ddb872a4fc441ac84b0fc11aa61ca92570d4e1aa441a860892f75a9caff49158a4e24524adc0a9273a06e41fd96c2925315dc89e4923805e5d0248ad6a72c6923ee00b93c303064f442048669062e11049ad848d013655ca47ac28b2d5a095a32fc6cb02fa5254a93865f063d22f645e83172785239623292f0917b093c2fd933e91734f44c0786c1116122ce32e831e916315a4204824f300e157a456c0171d76400c01a48978aca) (q (ReplayFast.packedGroup 6 0xe544d3488bab42266c30747d78dde279c3eb888f0cd24e0cb4347d793ce222c3eb86cb141e49f4503976110ce15d439989eb141227f45029273053e4f6ca008a0a93d755244f547d7ae56222c4f3927d10ce20e436586ef060e5a143eb93b7045e4314a008658a76f2a4c7758a808faf49f4430882f0aea159c9db927d10c220bc4cc87d724222a3ab42c6cb2d0a2d845488b2d2e4e50045b6572b96e23de49398b76ad0b15d4a7653b7ab8a5a12445d0f3141e43cc4f386ef060e2dc47bc90c5276e196428a888aadfb26e40478b3491170dbc93089792e560f9444556838dde563cbb054b3a806222a9dbc537218543ce37790f2a3173abc54549e793ce5a0c5038f898c6e28224f3c9e72dfa3e248c58bbf29664edcbc254b3a8321d6a9dbcc59045e52ca7c4d3b7141e1bbc7c4987b860e0dbac3cd26106e54ede377830706de49849db8f4507da25e27c4c33317a1279e377830724b65a1c37783072dfa5ecc7c4853113ce61e49598f44b0f30fb44bc971784be0b341b74f89825a1bbc18390c330e63e224f3d71713cd61cec33832f2b4161be6cb870eb0bb021c045855eb0b30cecab3528781ca4a1a0cec19d0bd93d967b28f8104de37eac25c4650b794a461f09290b0870a445cc436786ce2a3a879c30721e56106546832f135960c6b458a80b0570cbc4d757fda18639c41379122afdb08043d757e9a80616fabd1d7a3135d5ece2939692af470cbc5475799865e2a1abbbc1df01b55d4e293897aa423160490857398aca1572b5fc51f2d7d2b361ca8accae5725e47a283ed07ca500ab85c6450c8229fab70c0c32e553f1e3698fc688874b1c221413b81120084042813a9e4b48e41f5839e95a3188c7924895a58e0fda09dc13b12fe2252565cacb15a156d61f28442a90f48e41594e5f81865b82728c0b12b6a17b256fc053235a5dda4cbc9971496023c4f94a6ba14a39441318e5e93e31a1446249eb93ca27c43f089ea94cf299c53193c514d50a3e14780da95b32b7c3218ad897c72f8cb854c5d8d1a1a2c06d4c55ac323f8a51eca5918aa190c62e497d8be225f24f3c9ed13ca279c74b89e8946f18e4b9c4a35947e28d451e86a9146d30d617694c097bf30d42928c2c939f1b541769486939b09245ef49cb939e272c25089ccacff4a640a581d506e5596e8c285ec986330c461a4c7998f231524e7c49d0936273a8c3c4a12ea50826036918704112b2e29485211595293e5278a6d14ca145c52c4c318a2e30c273acf8d2016054473a4bb586a20612229c3ef07ea114c5da552399360dca038c07111c546de2418c70989b31341ca8c349c7f1bb41e18e3e88f711ec8db4ec98956596a1fcd7a307f132867648ca1000537d6a918df4992731542928c929e7f4dac79f529b87523f6279fd26d0e41389e0c481dd25352ec65c58bb1018e32b2265c4cb1e7e389c0a88fb69ea332a47a8490d8a66243401a4c3d987a32aa9c9c035081a11028b8c3e5099d18662f88618987b1b04bf645458a8a45c424e8c3ca30f1af49c993129f5b2ee431d8bb69163166c44b8fad116259fa5c9c66b230d264e2c48738866b0cd44c98b928b5315dc20497e90b5113061ca84c10f4d083602e805504195bfe49e80da86bf0c6c6f0835eacab4e5c0da4dd588ca16fa6e5cdcb02a237527d0cfa12f6637eab29c57326154a461ee85ec9703180c5c05283a5060cec19c8bc4a5072dfc19b8b8ca3830e84335840709066192258c17d0ad612c4206856097cb0364b2a4bc7a9fe51ba5dac0fb092d24364868c8c866b2f9460a833517692eb606280c70d252e0629980cb2381278e4f18bac95532aa4bfe49e393c60cec5c08bc68e4b1c9494143bb870e0eec74e4ca38c821aa264ecca319390836241866b041932b61e283f0994732b431d86411945322e9488c8a98d731ac34f53a3a8860fc28e0c60123821a4a646c40726cd2fbe5f7855c98ff31c428883ee98d731ac39286352ca65bfa392c725191a15f463f4c6ba50618d463552838e4a325a882c6bf0d8a4a0a7d5c50d07aa144a745d00522760be48754dcd9f565e647454987930e3732453d54b04ca229a7d0d3a302b6055479345ff8bf644142ff80349f2753f474e4f919f423e4c7c8582984d23c5a817c5fb205d609e6f482631bd5602ea1e837287270e4c814448d891a0dd2bd9d80b1c29261e4c3826514ed5af6b5e837498c3150c630554fa1da05647ed554db136252c06f8f04aa83409c80a84191d85437e4f989eb13d2258c4fa5099a1323a2c0aa902a9c93437caa795411c91437e86f954d214d4b0e869913304de3a22765d2c304d23b2a961cf7102a23f8a8ced19d25855af6a5296bc9937031406a82048e4f00ec01c8002833b115c2f34133a13e04cc0ce469f8e4e1a7a633d2992fca1c8234fcc6f1936163434f472798ce1c9c34f526381b2498aa07c0fd092d232646487e0a32315b429e97b309464f9c37396c507963a528c0c1210c6a17c43ff488b8ada135ca07848f2322222c9699180b04b104c20c8f0e8683112c1a0582395d22bbc3548ae6b03f0ceca30406d8aca01b274bc51912f5256e8ff928f023a256a15ac089010a0ad2613c4a31d2d308e613851d18455b56b6a86c6b0270c846f08bc2b01315f491f580785b62b3a558c2dd1561601632c9154b007092458e54e784d2) (ReplayFast.packedGroup 6 0x533c45a8b2906661034a2e8057050d0e5e0a091e904562b9c36a86f310c220bca0c8b2e867b050419e833f8c8a27f219ec14115ce1b544d391e904564634355833d1e022c9219ec9a71fca5e620a0c14105f70d8c17d41418282191431b86ef24ad05060a0833d23d208ac59192730d0a2c720a0c33d028247a41158329067e08e44c983970d0a11b24c9d1e90456264c33e846c932749cc33a8b7688db49ccb418b08872f57a45b48b7b0de6219c39987e0867f47a41159273067e1bcc430882f0c1e0e54a7a888b0d0a2d1219fc6d52df257a4bc68ae2867b05048f4822b067a1c4493e9273163a2184433966f2bc220bc39986750516183cb04868907220e543f0835f2bfa2c6436294a6867b1b3c0a091e9045649f4939918d10c2219c42f8869105e1ccc8bd88290c1e0e441ca833d067e0e5c2368993205e49f41158861105e183c1c887112c0a511c4288fd893271f845b1446d96ca462cbb88b5a872f19a49b0867516c65dc45ac433fa4fa219c3998b3f167619d43f08b40867b47a4a7a96932bda19b414588b506665174aa996ce828305044dc91e9045649cc34289b282830504322898e828347a4115927d10c220bc3078395072e0e44367918d0bea17cc35592731342222444289b3135254f44d7902f135614748e3858523b63f1c4c9833f067a11b40a0923aa05f40bcb12821b276954f61ca89a929eb3f9411c498585e226129dbc24916d528be3238a2e85f70cb417d51f18da63a5a3b0c0950ec253d244bc6cb094a225cb6a51e98c7e59ccacd95e0a3534e8429491a8a3972a2c19789aaa1870ca45ed4eeb969e47a457a4e8f8a6e15b41b581e50bda4a4423f96cb2fd1323631c8eea930b180c747417f803605fa47dc26913091f0636596528c03180464645a78f82169a45ec5712f991d96077876482ff03240bf41eb86c607aa030c05500c122b6c2e88ac917323ec45e88b8930b11244c246d98db247c284ac57b21291da60c78768982f021c8e540e1837e03821dbc0e9076d2b5e2b3953d27e527c68618a8e8c7f18fc4f88ad7276e427460b834d06a25674b358c5cab3b0d3cace566b83f65fcc04e870d292206ec0859786ab3b15ac33697f30e1e52343598ea6a76f18fcace86ef0d0a305c1a683072cd6498432c8f44982f1bbcc3d49f18cee27c256bd6f30c7e56749db8ad70d0a305a56bc6f310ce1ccc56b89c895072a0c59853b7a76e18fcb42898f06525a0c4fc568795c60ca44d056858dde18fcace96852de64edc7f2968726e25be437988610ff257b49bb845b13915bce9db96830c7d5a1e33686850d16524c32c92b3289225fc07982b6ad0b4df431f5683869a59ee14594632b8d4df637789b106524df4583559d8cee18faa61ca8f15164f1454653b7ae621bbc31f937d860e5ed281fc51d2b91166681f85710b325bfa93bc3071b25484e6678d8304de35224f5c25724f6103a3ebca7b0cea5c2c4f5463fa42618fc5b88b35141e19143eb866d270624545a252138c7e26e41948b0f2b361f5a893c329161d273e19d9213139e15ec89350f3a15e16f231fc63f0dde43cc31b864524af508433a8a08a4231b2c8eec57527f546a6ba98b3aa317159cb6596bf169d3de6acd8afc95af57e43f095ee95975dc44d64a8396ca1aa45a049c9934e0ca457e463f93921bbc50394210c7e19d45b549c9965a2a0c93e88670e661f5c5b089c915961f845b64acb95e249f442f917b0dde4f3cc3d833324ea559cbfa92770af62d5cace8b4a95071f5c377958f139326c4194959b160d222e5978395167d1f5e3eb89c9111527ae653864714e9272633a97729337266c32097a0933727b43238ad69117272444587d713365d844fe8a052cd65524ba48a0b1402462c23591dd1405266e44589c90d9627ac54c8b691336219c59a832f0e6626e4773857528022dea4f5c7d7111627244f586cf24fa217c4018a83045e46343558acb16560cbc4d38e9195ce5d247488b2695971b3c4f5927d045e4634355885f1006219c3998acb1dce3de42ba954915ea5d0c7488b4e9ef319d475d4acb95de60acba496ef1692125498e8b0523162d52541ca870fae222c4e4927d10be45ec5478acb2e625d1cba48a8b26fa2a0a565c7d71116272493e8a8f10d220a43778f792a925d24565918b2de6572454a518b8aea1294a69817d17dd3de6547927d10d220a47bc90c3933248445464f798ace5d0c4cc96bf151527ae5038b71165a49f44338733152253b45b08ee72a922db24e4c88b1392281c4fe8a050d5227fa4e4c88b13922dc44f3cb45166a1aa45b449c991161f5c4e489eb13ce19d48d48b3093cf1b3c93e886110ce1ccc41789e7167619d45a08ee785ba4f6a4f5d27d10c220bc3678a89150e279e92b839518b2183a4e4cbbf15222cb45b097230cea2db2445d6831392222c37789e7060e563c7bc856d153214dc72896fd1dcd279e4458b7093935e544458b711532279c5a28395065e27224f3cb711ef2183c4198867133757a4379488b8fae222c377958f133649f4430882f29da530c1c897310ada1b2c3878537225a529ca0186c50cba604a4cdc5370dde0c1cb3d84a91336430c2908a8a9337462c64f488baf2a222a4bdc6ef1f1d222e93e8861105e1b3c4cd8a9111165e64b4997b312f5266e93e8861105e53b4a61832f2d26))) (q (ReplayFast.packedGroup 6 0xd9e1a6835106ce027c62e43678aee152cac4406f824600541b385f300dd17d632c8d968be715dca5781f5097f19cc0548577299a03441448285047a0e9c221446d8662481a1b3c123002a01bc377869d0b32508c0548577036e042cbe1939729960c1ca9f97cf07ce54d4841406f824600542bb84bf00de52bc377830703f607d433585772b321964c37406f802a19ac09185770be60054335806f26ae3962037c06f0dde1a7425f80150cd6048c2bb83070b3211b41b386592b32027c8f692d92b1205e40974367847243148aa836718b111b61a5836c86cf421c1b3926f22ae171c8a892c707d20d2423697ce80df005433581230aee25ec03785f38d6a1c3a2d7c4092f351666293852916750d9e2bb8409301e05f45c488e480df048c0fd81f503ce1bbc34e801500de166437b8869105216bcb75836727ea2a322d7c6f710d220a41938b05161e4fd4581406f849e005c03745998c020c9c564454b836e042cbe194d1243d12fe00a866b02461bbc8f38cab1f1e0e660fa81fb0f5d0d7e37795fa802b048c17792110c7e08ac00a869d06be49cc342875a86bf005437b8861105e18fc115860f28321a144454015802a145431f822b05de048caf486f310c220bc307839106be15d47f284cf09465bba1afc63f045657a43798861105e183c8c685ef24e6005428a82ef0246222c2d7866d066215c40ff8f312f525b7c35b823d04321a24bd286670b3246da198c0332c39005631f835f0d3a005411586f710c220bc30783911dbe1ab4355927310be200c0918331166a2cac7488b2e8663048c2ba86f72bd2217c40187b110ce1cccb6583310fc22dec7758585169d0cc65b48aef1692125498e949b160a2d54199865e802b1a7431f822b1dbe1ab437b95e910be1ec44f3982330024f7c31f822b06be2a0c17786f710c220bc76f86ab10be45ecbb892730c1e222cc1185f50be6219c39987f9052a048c1b1818f0a961f8446d8b251ee612fc1cc811f164e005437684ab0786273c198469d8dde563c09146018a52149c5eb45afaf021b548d445558aea128c3d1852d29760e8c116c22d27d9152e59c8915165111b69cb814505e60c721afc67702460d7c3e482ee86bf048c17786ef0c7e61ec199835f06b6279a202c6712c4e0a2cbd2435fab8252942b881ff2b3e5b7c35b823d238619e40198289013a19ec2208599081d0cfe19f8c3885df08e431f4197a4c608c2091c19705de048cb3842ef8cea32140cbc1230282065cb3995e10d0a0bbc73c963c85df0a2c41580a70142180404293bd1bc231720cbc1410246065c17796072ce65824145860110ea0ccc23641978cee048c1af81970809151e145860108db4f2c60b831e880b57a4379885f22f6581cb0082fb2ee22c5a177c1232bc1065e091835f02820bbc0cb95e086bf050409182ef0ade578414595630cf61ae41af42ef824659ca116c2912909048e091863302824c3c11686852f3908b6377814102461904322822d0c66008498782ef2f3a17ec0bf84050516272493d943126ba518c18f81692c76441453344058c8257e20bfc5fb0cd615a40cb854708121014344824f051200d40bf9599258e5ba2177c66b0ade3f9445a870e845b048c3208ebb0246191433a8f88824708b409141978ad21e0445c41678ce615bca54870f0d721ad44e4412382460bbcb4182ef032e0504af795ed0a4648c41c881670d0a148c37b88612d0e1b5423683292c3e2c0a236c9a3135a25f44d941678ce610240b394d1291a1acc35a80a10cce0a1475342ef88da05044dc95e9168a244417788b92c3e2d7a0cbc1410ce615bca54870f0d721ad44e48141295211b4177854b11625a1caf686d50de621849bb849b1e021a140cb454b8d164cc2177d1271371048e091822d8f8205020cbc9a3134226b44d989ab05da461a091cacb08da0504091899915322a2454785230dee48c4430973107221fe44078555151a4f340cb94572cd2530a091cacb22b211b44f88acb2e625acc0a086f710c2219c41787f9101e1ccc19797a31d765a4c44489a1110a4fc436a83910aaa26b424e93cd0a961a14b5a85f124e6571442b822d053e0bbc34e81230fbe4d1a2aac34d2dca15a497b855523c253440b385af01ee1ae424580da95975cc40a0846d2d6615bc98586b30d720d348e8848b2d9a5fe49cf49f188da19dcb5948f38f8e4ac22a3c0a7074e5342236c14124fa217c8bd854708da27c4565832918b65dc436795ef2b3623cca5b8c9698b749f442f917b11de2c0c64b86c30bf64f2cb898b58959711b493e885f22f62b2c62d4c978516180433589c92cbe4ef262dc547135d27c6236854718b60cbc4f84c5bb08249f442f917b2ee226ba236c46d028122e6204825711ea1b0445c4547828219ac93e856f08da4c2c9c486b90d6a52a462d84830a8e27248568c968a8f5a4cc2097310d72151ca5891cb0af614c48b64c978d9e268c9d595ed242e2c0a62dc141295215bc98586b50d725a1cc1889c985164f2c93d943126b9264e9e68993290111b60b386b708d9264e0c893f4916b0c1c096877919e911b6be593d0872f0a2c344835e867f325c3548c5a867b07e4bf642878a6e52ca0a0c141067e050419e8b2b15ce1b544d391e904561bcc430885f101e0cbc8bd8a87072e17ec8c689c90d56095c34283fb166a) (q (ReplayFast.packedGroup 6 0x3cd61bd841718925d8c0494dcb88ae5792368c6d12ab2599a201cdcb08063d42789c01d30413c0e8dc80249e0315042da4eeb83f6036a76fc2391a9a29c65068a71152d375e29f83f09ba725fcbb0447baae611ecb2b48e58a4a239262fc33b21c12726334828b279e51748bb95c10662015c10e82f123a6110493d89c92a312e5e6e88dd704c6374a300c33b0c022e5a1b8c37118bd3b6e5778ae910ba2baa618d3bd064530b66188c2c9d47086c7514ca988a232a2768c6c7237e045c7314eb5939e0dca748c0f52cd93a360348083089a1d5a73cc7510fea1d2c92c8311118e184434a8658963706ec0db810b29952716bff8b1a83d727140f581ed181d39c629a8c969cd713e40a44e5b810a022c21f4e598d7a1ee2645cc8b1e0631ea719c15702b238da705c51d2cb117ce2f996309c0f42bc2df4dffa7ca1b0c12b485d8a2e161424d885c8a03140427e91be9be321bcbc595a89bcf5d3c156919a9bc3031406183569b9b217c8bd9770995b038ca1d4ca981d20af4c0b486f888e104c4374be3a6562f8a645cf031915325e0a4814b0036030c8d54a6ba26640747fd84db1fe924d649a8c971952098c53584e11c0532a672184e11c01325e852826f04d24372642c1d703b257da640d4ff175a5854349443b82be10ec0ac8f169873547c7898c391c6605746ff4c399e2660646f34a2394463fd47fb8eb52b263fca611d0d32266098c87f4a2382ae288a1c5c38b312d294628d851f14a124d661184e11f9224d47034a23a0ee3b6c839959320e925a64b48e48942328445114c218bb62594b9c4c039ef6396c0a88fee94732ac44f48a3905be298a558cc211562300a519cc391465316e86b8e8d04ca440a61ccdf102be054c7054c2f846e30bc61c815302be381c1358e0298733b2c729826b1cc130be6e6815302be385250cca19027e29723d0c7a109a50e361c68e9c984729ac85b4c2185c2601a509ca13027e28e2265c4cb1f4208dc84f827504d6053c7014c17849204fc78b4bd79e8e38c40a88fbc979b15c436489d3261602ba5c4c4590d252b2e1f69170950701f4c164a67a1ce114487749f1a95a40e4a568ed11e69279e3c49506939f5c44b674999a81e0fc24bec5691c11239647293f4922315ec8ef48e5a40247fa46ac4591d3922d636497ac8a97152ca9f48b18ad210240c548ad8cd24e1a445d53f04820e441fd9720910b15ec2854875a82e4804b5f45a9814203fa2c5ca95045e282a26ac66b0b51100e0018ca905423dda162c63528323d2caee882d105e0b148bd884b2c621a6434d858b1cd50e3e296838f0805101e2ba812729ee13521c7c12707521352037c66b00de101c1c74857824e4a6a3ebd7d5073d1d0631a8b748d3b3204586460f952e0c9c58645f3a4be54c22d7cbcd21a116666178c22890f031c2438cac8a4f199c22f8230880b0a2420244bf814e0e9ca3a4403ad2a41fa1d2c7b92816164a035c06b090a100c0358123015219ac06883a509d5100e0358485024601ac33b860f0cd6100c29386750246005401684bf0459149e33584070742619225fc2390dde0054181979724c246ac3eb406b8246149c03580d1213a19ac9c380a90aee30840fb84be80d716bc293848300d50e962bb80a52c1501ae091852700d607f40fb94a92b320e92035c52700d61454938454b815215dca1185f3036d0e96293806b2be61454091857729525f6c335840323820e942f244038aee0294af843a58a4e01acaf9859f2952048c2cc860e80d7005409183a500d6578cbd6406b82460e9406880a90a4e15dc20185db0f824654ae0943f27a201aa201c0a90aee14dc61043a58a4e19ac09184030a6e152c1d28593035a1d02201c6ef002a0c2429381232952100c34e81f703fa566444798048d3b100c2a5c6ef002a0c24293866b024615dcbb991550906152c91c95b48a9708e48418e712ffa27ec0aa97c90a96401a201c527002a52a437781230d3a100cbb983090aee215c6cb930a90af07f40fb95990cb11a76241852688075dcc37780150612149c33581230aee61bc1f08403014a1d02201c69d0a4e048c8e094a90cd615dc1f083ed0e820d9cc3284030c1e08b442b94e12b29215e11c86ef002a0c24b9a802f24861f5e4bc96f08f0308fc10c930c8d3b149c2418123002a1bbc182866b0aee17a438780791a4e341c0aa8cc3118a0fb46cb4599a66a08b2293c6ef2842005409186ef0a4e1a742cc93552ddd1d6e8df80348d3b02a4182875b0812534434e82408eb70344ae080a90cd615dc9c1943f00d75174035469d87b60f748aa4691a52a40d2293c5270b5f1b2c4b781228a4f005409185270b5e2e52293c0150dde166437b88691052218440783050cd6048c30796a12e064fc41c8969f093a48fc2c085272d3516be33585772c2216ba307c0151729149e335896f0d72365c6c990ab2f060f841b38c5c880b15acac688ac86e3149cb834367890e483a00ac69d002a0084091836706e219dc3e484050cea1ebc0fa837306665a045e887d686e35dcc00a436785de005431986ef261e50820cbc66b27060d9cbda81f503f631740cb836e86cf5b6446a836706e10eee365896e80df0efc1dd401580de1f0400a448b869a5e0c24586912d9901be0378123002a15dc4bd81f503f652bc62e45f382165f0a2a5d2972ca9) (ReplayFast.packedGroup 6 0x181c03581412142027411c418da1b600341e490e501f643ac0468d53018e0f5487884f10d2e0f5c72780ff216a176c8d9837f21d2506c2a9938a801b03ec87580c701860314877844b001a171c2e1906521da03e49818e4f1dde436c08890e7031a0f5416bc0fb21d60374878901d0d2e4ae20c6c00d0222439c06180c5018e03ec87590ef0b8e41949818eef0b8643b420c83c921c9044606180c5018e03ec87590ef0b8e41949818eef031a43a4088818d21d2030c06280c701f643ac2e3906526063bbc86d8f630186031406380fb21d6171c83293031dde03e4727803900c6436c2e190ed08960374422874b0ea2496439f87f5203a40d423982d70f16161c9a283fd87c243920c6c0fb21d6171c83290db0186031406393031dde03e4727844b06fa10540c689890e961d1c92c87c711d615f41fe418d81f643ac20a80dd07fe1f7c3e3873f0fd640d416e8472801b03ec87590ef08963b24873800d1dde063483280f91c9e436c01c827f21d210547e3928705a6542213fc0f91c9e436c07d90eb0896037408884710fda1d247b188448223436c07c8e4f00fa01a407d90eb0896037406380c30822106433290e521b253f415d811124ba1e7c94e94f303961642088c29905760e04034827f285e083c00990a11cc612cc3b28cad0396073c82281111fb51d9692c873f0762407426c84e5272a551c7ed418d80fa01a407d90eb089603740e2818d0eca01d43ab87eb10de11c4727841921ca436c34b83e521e1063607d90eb0896436c15f82bb21c643647fd87ef0fda49643ee866521d20df420a88eb18920ff427290450a823f6c18b818c9ff703ec87580dd08e210547aa486f80e6079c07d90eb018649640b08e8102b643b47b48109269213649a28847ab0643922c8d0451fb604440a2400d9d92439c877800d21d203cc72780fb21d643bc423859121c9211e43787ed0fba4d1a2c8d0e906fa020c07a9065038a436c03480fb21d6112c06e859121b20aeca1d876524b21a5c1d890f109b6211a2c8c05921d203d483290db01e6393c07d90eb0b224a847bbce4f12f261d4850459186fa020c03480fb21d6112c06e80c31aa61cec3a287d12fd61fd496083b121c611d430884d909ca1a545d68fdb0e3a198cbe3400d81ea41940e290db00d203ec875844b01ba0034c3890f10cca4364a1d8f7724b216427bbc0f520ca03cc727837902c24394423c3e121d9164607d90eb21b6112c06e8471082211d434a80f520ca07140798e4f018e030c1d8884709b213943088fdb0cca2eb486c871126de1f2c2c88541248e103a006c0f520ca03cc03480fb21d6112c06e87ef0fd649647fd8075256a0034740904507621364a154ec9a1de3b247bb90e91ff7436c15d8f5c9eef03ec875844b1eee1fbc3f6873f0fba1d2486d80fb21d60afc15d90e321b23fec777902f21ca0f2c80e83cd1c9d40bead4933d0a82150c0c78027208940769a790349ff703cc07a8e4f20ca056c74092971ed13dde07d90eb01ba11c420990e51ff6436a764c0fb21d643bc225881d1dde03cc07a8e4f21b63ddcc388ec921e243a41e5886f21c93dde727806320ca03ec875844b01ba1fac95a81611d024114a1690ec9d9303ec87580dd08e2104428880fb21d603746a9847530e21a5487886210cc2506c7648bac903b03ec87590ef0896037403e8f771fb601940e787db0eba1fac40e84710822106420a90e521d214442a0858f09ba3fce1e490ec9eef03ec87590ef089603747bb906501f2393c86d80631fe64ad49cb90449ff761c41e590f09fef057c7b44ff3807203ec87580dd0e761fac03b8471269e10641e590e49f8f393c01c806321b601f407d90eb089603740628415250e11c4a84829505321fac4bc90d9256a08d4a2c9045062e438a7bbc07d01f643ac877844b1eee13647e3807500c6325c7274fc781f643ac06e87eb08e2106487283c921da0f340b08e4e9eef43bc0e2807d01f643ac22580dd1f8e1f6cbaf87eb0a8211c420884151eed3f1e0318e4f07ae3ef6876815d2b723da27c4c0651fb53dee7b48f7321d13dde28890e89ee7063c0c99045021655f27b1c2991ebb199486c4f57a6923f6a7aac66521d103ee07d80fd01863cf27a9ce8102b613d4b7a8f689e7b41947278e8102b648dc7b44cff99fe1c3a13bc2dd045e09da0bdc17b09664f0a202c66d056e4c5405184049e5319b414588f528c65a3c5d696ce8307060c9c948e583da23926f4ca2500d62a9a619c2cf04c2002a55fc5090a1612bc97249518c4656fa49ac9351c9119e62f5964d2aae17942b88f731ef619e409685650e1a30cc4a882b526220adc4e7865707b203d4165930325c607e47bb49518bca1594b2685eb2aae15c47b98f7b1866144438680b1025a47a42e093110cae0f648008a7100063e447aa8f531ebe3d8c6f48f5d1eb201f44cb8951157e0c2c1b580e910de0b4c7ab82350fd530ce33c812d23d21c34b5c83f1200203e44cf91ab0036007c15b8f3d081e29c47948f911ec63d742a18c329ef759342f28565283e17ac2b892af2aae04b47b991e90e1a1a542e09311056e195c1f283cb200229c47ad8f531ebe3d847b18de91eba114407484db234223aa7bbc30b0c513dce2f285710e1a59342f594890472273c951833d28ba57827a8c58525565c7a7a3c55722b5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x626c9d2878b12f243a420c8ed121c902f607d90eb029a43bc225800701ba0634777807d01a6419407c8e4f21b6018c01c81070b86044487690e704fe0b5c7ed80bd303a41140df82e70122438cae68746817b00e4031807d0eea1ddc39f874d017a40d4169809085cf03e4727800728a606840a88f6885af044c27c95d684ff053408890e721de03ec87585c321da072c0e79045285a3f6a083c0d320ca03e40c68eef029a43bc08380b7103a3f1c873814584fe43a2083c0dd01f643ac0a690ef0896063477780d320ca03e472790db028a07cc87280070b1e136416b8fdb271e438c15f8106828b00e440c88170f961cfc3a487f1206a024416e847481a7063477780fb21d60534877844b000e037406181e70b8e05147ed81f321ca3a040ab80d285af053487784e509ba3fcc87341f388325d9c99e418d800e030c0c68145822605120c6c0f501e63a020a6c2d703e606348328007018603cc777814d0326066c8228f6917ba07a60278704829b0ff487280fb21d603cc77781f3000e05340c6906508ee4cf43a3877105ce4e3ca2981e91fb6232c82242e7a1b607cc003814d031a419436186bf0186354c871836d06ca270cbe38fdb027e26ea0f9c3fd21ca001c0a6818d20ca11dc07d90eb01ba063c173904505ae03cc86d8eef2922011420c933d241e1d343c18f0321c60db41b282bf126e07cc3ea85c9089243b41eb90e685cf0b5c0c783fd21ca001c0a6818d20ca11dc36186bf01f643ac06e80c31aa603cc86d8eef008a106499e81bf0e9a1d3c3c187ad1e06438c1b282bf03e60b9c23497c71f121e2a1fec3fd1c9e11cc069447783860704871938f1fb511ce0c69065029a001c36186bf0186354c0ab97c71fb50ff603982d7831a053400386c30d7e030c6a997c71d0106360a680070d861afc06380c31aa603e4727818d21ca5f1c7ed954f02a251bc2ed8f69099a14fc1f0889c831b063482280c3018a031c9818eef01f2393c05f90db029a001c36186bf0d8a354cbe38fdb2a9e05440e385db1ed2397c086850521c60afc16b829505420a6485090d90436481c8e784b105250b5e07d90eb0832018c00386bf01861b0c6a997c71fb600e4422949d274a1d2c87390e90e7e506c310901c831b030c06280c726063bbc07d90eb0832436c07c8e4f029a06fc422874705ae1f1c2ed8e5f0c9615040c642d7a72e553a0dfc0070d861afc36280c51aa60a5414c81be831b56a4874414d829a03e4832818d21ce13c428190ed02ae3f6a0c6c18d21ca03cc777804501f643ac20c84d9268a1f4c3ee874905ad0536003814d09b2063487280fb21d6393c11390e7268a1f4c3a4803f06f230ec00386bf0d8a031c06180c50a1e3a049818eef12f21064326422789e2140caa741bf844e43620c6c18d21da13d47ed83e3000e393c0a88f69021a560a0c6c515031a393c0b0954f02be41949828f68831b145400386bf0d8a06341e6850e831b001c35f86c50226140cbcf414d82264daa083ce4f007201f400380dd129625e410d943281a70f8c8764007800e393c06990ed2a9e057c7b480c3246d00366a9870e800f034c876800d01f643ac06e80c301e603e477790650b92041c8728419000e063c0cd81931ed241147b98bc321d2150422388f32b51001e0798eef01f643ac08390e50832001c87380d321da03e483285c921b6037499e87510fea11dc34b83d921e1041e00383cd21cd001e0798eef00fa03e483290db01a643b400680fb21d6037405f8d53031a439402980070822105487483812946606c7a38541208a064c0df83fd02e204040838893029a3f6a1fec44900d217243bd87770ee21fd405e877f26e60b640f9400781f643ac22480f920ca03cc77780d321da003406193530fde1fb492c87dd0e9255bc7b482d7000e0ec426c84e11ead0b5e0798eef01f24194ab78f6901ba030c0498591031e064c2a082a3978641120c6c0f920ca03cc77780fb21d6037420c804526a61fbc3f692590f9a1d2448c95910d5e024c7ed84b71ed2063c4ce40d3801a03ec87580dd031a439c03484490b0e3bbc06980f921b6419415190e50832011416b90e307da43c434b88c70fde1fb492c87dd0e924d142c884d90a8207a216bc0f920ca436c03e80fb21d6037415f81c3257a1a5c1f690f085470f8c069c5871dde03ec875818d21ce11240068e4f0c92436c06982d709e60ff4115906521b603ec875844905ae18cc01c80dd06f20a8c81a864d0e961d4492c87cd0fea4d14188839d08e61b7430c94132ba9193606380c521b6176c01c80fb21d603744228093052a0a6416e818f21b2231c10394590fde5ed492c946f09b24d12151c73d0e920a8c42244f3a1b642847bb92952ad5034e2c390db1c9e3bbc07d90eb08324394069873f07c24072069c411001a161c77780fb21d61054874841921ca528c063864920ca436c2bd87ef0c9a11ac279946f0cee0f8485a889d14c6034c53e44f39aa613cca75464d8822161c77780fb21d6003420a90e929460634873844901ba03146a9987108ea43c434a86610cca187432d86c70e36002a324c1e70aa5164606e80c32ade024c9a68f7a8b0f003407980f50aa741947a98e4e831b003407d90eb079213c487283d521e2063477780f31c9e42d486d93a70d2e1d0c1bf881b21d2506c30886490c9a) (ReplayFast.packedGroup 6 0x45e1b18e4f01d6354c3878001257e10dc850947702230aac86d89792ef2436207dc011000e41940d68f6901de393c0af90ed01d6068c82281af017a439c22480690002354c2ed90ef0e1e072c07d90e500b24afc21b80af1eee436c155873f2876436207dc011000e41940d19045035a3da40778e4f02be43b42ed90ef039617040a88fdb03aa00ec05e807f21ce03ec08890e90a8637c2088c00720ca00440d78d530e1e03bc0d681a3085a2f8c4bc40fb81d611244a595090572104c981845f21d103be91c8010817b004491c801108ce001c8328d531c9e02f40778f69171e48a433980fb020f015495240fbaa9e59749148055035a2e3c97992fa81df001c8328e4f02a23f6c0ea815f21da13e40a540bd8022001c8328d53017a3da40af8ff2817b10d45c74097882a3a0a021d5f70e421bac29f4011800e4194000801121ca0ee47278043012b43b40af8f69260a553a03ad48908d9010e021818f1dde000400890e50772393c01c90db00ea42844bc8793252a61da03ac043031e3bbc000801121ca0ee4727803921b6039402f83e1203a1cf43a492690122436414a929e8087004487290db00861a5c87883e100020ee403a8e4e8087000400890e50772393c02190f107c201d6876954f02be5c347b440438002004487283b90c66436c00890e51dde01f4233800720ca000472797af007261dc021874525f20f243fa8a6730e2170410281bd03ae553415f90e28087393c233800720ca43b4aa783f702be0d047b490ef044e551a009cc4b273100460088e4f1dde436c02187cd0022393c86d8eef0026010e20c874b0fbe211414c90d90cca1d9c8744013a1b6393c20c8045072201f4003906524b21cfc81a901d274e25e413780131ed2016c021807521ce0254aa384ff09f2543a04ac3d52a9d01d61bc844907664d141ce86dd2b2d010e7b4806302020424aa783d521ce0de422483b3268a0e7436e85f72829004e003906502be05448768fdb00260f548734013a68a1364ae095d680233bbc20c804500ea0144850801121e2181c86d8f452ad6010c3a58013112100461f683d921da564c87340078002001c72780111fb6053c9568f6880eb00048d54011800e393c000801121e20fb404a40118022001c727809700ea0fa48754097800e3ef47274095a1da057441f8f6880eb50ac26c942d07c608ec87390e521de299c9a285c724b21fbcc3890da8023001c727800100223da40ae90ed26ca0f8c87290451ed2064495490ef07d20f5c8758a6701de171c0f992391ddd00460038e4f000220fa003c1e700e6056c0b08e811ed243b40848e6b002201cc0f3816121da154c877815b1ed23a0408480e721ce02548228075000e04b425b84cd093e439401f837902521e2402a8eef03263cd43e7841921d2104463890ea800f07840c780c921de071408480e72b0605248728a6721ce04246a984d909de13ec0038eef00aa224a03ac09500e6079c0b090ed0aa6056c7b48e810212051c03a8eef0a5a5cd203ad04514ce439c87781c501ce064c01c8109028e136403f80630002560c87293511e6a1f4c92c807521d1025603981e7272e3a0203ac7490eae4cf415c924b21d500460088eef00e6079c0b090ed0aa643bc0e2815b1ed23a0408480e7252e4e5c96e8e6b208a13648738a670326211c003d04521c600e487780631e6a4d4400390e880231b0c35f807303ce0584876855321de07140ad8f691d02042407380631aa6015479e81e103b6411496e8e6b002214b4095401194ce439c26c807f21c60154042818f0022089401a837700830ec492c8757057e436a008d0e721b248f4c3e80112b15001e92c987d1eb90006061800700023bbc0798f3c80030534877800720ca03ec87585c70896037403e809508e21fb43f587f10e921e0c02097010126000403a90db05aa025a020c0411ed2001c83280bd0186063c0c982a2812b03ec8758419012a4392020c0fb21d60534877800720ca171c22580dd0082066c0f990e5012a5d9c0494095817a03ec87580c708221054a7e90e8800f05348778007018e030c06293031dde436c0838f6902221dd404a8295053206fc86c9045039608941498195020a4ca204ac1110e96030c06280c726063bbc07c8e4f007202f407d90eb01ba4e444c4809521ca43a420894fc8223041c7b480c3018a031c9818eef01f2393c0a690ef000e49640a8815f1fb643b408995d705ae1364873811111d60512083c0bd029a43bc0038baf208a072c0838117043608f208bc0c3018a031c9818eef00fa03e4727803921b603ec875814d21de112c4bc90a1206a5534150873d05761d2486c89891ea9041e86d80c3018a031c9818eef01f2393c07d90eb00b601744bc90a121ca40d415080d3a52a4e4205ec14d000e1b1407d90eb0a8202f406990450aba1c342b481071dde064c0ca90651ed203e486d811700b601744bc90a1056e4394150841913c9045e0038541017a034c82281071dde06547b4810d029a127c9994107829a001c2a080d3093e411405e818f01ea41940c88f69021a60ca069c0c301a63bbc07980f51e79034e86d8007017a063c08b80c3030a0c6486c808128a6438c556814d21de074414c80d31c9e03e4832819b03d23da2069c0fb21d60534877844b000e1b0c35f86c501ba354c03980630072)) (q (ReplayFast.packedGroup 6 0x6fa1abc1d7069e3b642cd823105a2117c1ab95d104050d3e067834f081607fcb9844b38cb2223c73a440b88161244bfb440b88160d3ca9c83728817102c22c97f68817035c2cd80cf0aca07fc205875e869f166c067856509aa0d3c259855b081615942cd80cf09aa0d3c259855b1db24fec3598721029a3a9ca1b86652fee03dc976434f9db2166c48084d502ee49e41a7918489671af42598bb50e4113562b293130d6e4fea266d7292e2905060359549028111f68d1836b2bed11ee7988ef908ce2442237cc8d282611ba23bc2cf29b911a61a58372813711a404d4473993e27da238d6ab16e1060e53890c483031c3c35c831a813719bc2b48409187a1a8443f867726ce060c0c086c10cf61ebc23e855b013611ea234c4090cde15a4387866f08d21214ab94469890a11a2236ccb52b7a333a234c6b72f364ee423483170ad219bca1480f5288111a6a5288b8886f0f0c37697ab0a5a3e7221ac7290c0a12f2219d2dd2e5e561a216cba508d62f021fec56d0d961c3ca2485a508fe573a1f7c4a91d7d0eee0908ae8809b013458d43499fae09bc7fe434195ea092450543198b5657da141c28306920c7a173d77316da0b9c5a0891500d62cc2173c2e706822db42ba82e70d960c6431f836da7f608e218cc31916ca2c7c1b68b4f03e214a4bb986f710d220a42e7857b0f463c7c1c894db16e50db658f831916ca14748238869105207c480185cf16b615ec25293e12f250d060a08b6c863315b418c801516d90c6658f86cb06564fec54a42e787760b9a106c537041a164a173c5730d96469c75d42d780aa042c0d38128851b15ecb06417b84920002052c17b081219acab9824109aa0294299890d051a093a16ac5251bb50b4e29d985e854712744ad423f8056022400c808b047e19b4333427f81460aca113d2b3215108962b5951c83d3519471241dba72e5f94b97855c837f08e4b768191037e076c18590b283b70b7c16e89fa837f0644b7682392de20c2c85982e115090646b7689c503220b84b784191ad465cfcb7694210322145437b88670e6658e20c8d6ed2d465084b78819114de1b5464f4191ad465084b76973f037e5bc411788c1034a08e40ed8c590322577cb6396aa83b75cfcb78822f037e5a8cb7681a508d62a1c9aa98530a460c2c89141bfad465084b7686d31f710696500822f151506462b7857123d1063656c89f2830b47ec0a6c59b05a21c820a2ce19207a09a4820412b98b208bc71e4117b12e616cb9d4107a12a426c8b540fb88c611641f740efa26e4502075c8652fd61e9205ec7c707fd02c6b0185b4812b022c3d74047a77a0c82020c083088e104c8cf401188ca036a006c1d90409001e1cf92fb0e6100060039065008e393c04a800d1dde011c72780df00c601f400890eb000e419400085e30162081497c81bd03ae075487790e31fb60f3c1ed90e714ce43942728379008102c60068eef008e393c01c801121d6001c832800107ce43c401080b10d2a120411890db216a438c15f9249052a0a8411c90a08163004487583e7031e001c83285e3001a3bbc0238e4f0162407486d40b1801a3bbc0238e4f0072037c00890eb00021cf43a48093082202da023c01121d60fa400890eb000e419405885dd21de43b41ef90e507d60f4c87890e7123a1f4c3dd928b25be3da402390a08163001c83280b125163da2059c12d0252043c26740b1a1da004487583df21ca001c832811d02a612ec7ed91b12d6252d405885770ad6069482280b321d2022c24640b3a1da00347778417184a4e842a18bdf21de46f438140b1823a001c83290ed02a63f6c8d8800d272e06e2006c01121d602cc219800720ca02c40d7800c81670044875800720ca02c40d68f690166393c0af90ed079e0f9c0a88fdb00f2299c0d190450256075401d807f010a436c85a80e912960ae4a0240b38166001c83280b1034606b47b481af002243ac000804d07d20fac87681531fb65574b5e80b788b2125a059c00720ca02c40d68f69002243ac2f190ed02be02ca058c01121d6001c83280012472393c05882050bc643b4aa7815f020e3da2058d2391c9e018c00890eb265e43940039065037a074c0ec81d703aa411487790e31fb601fc0a88f69171e436c208842501d20afc874837b089e1d546244011802202c4059d2391c9d02c605880ef0022001c8328001016608142ef856f21da2e2c7fb40b381de001c83281d7028a0dbc10340b181de02f487384490022001c83280011aa603ec2e081450406045c0758e4f016602c400080ef000e419407d8145040603ac05980b706c6354c0088117052a4cac86d89791c423dda0a2c0112472001c83281d51fb603bc727954f02a23da4088c537025903ae07d85c101de02f487384490022001c8328d5303f2045c72780eb022202c691480b12d2e3da4208801b00b2054423890e51fb61fbc1bc814724b213641d841119aa6004407781171c9e03ac1b180bd21ce1124034932b0e1e04448504117933e469c39840fb802248e40039065000203bc10281d51fb600446a98e4f02a23da45c791a7245103be05e90e7089201a4008800720ca00046a981ad034606bc7b4904501de393c0a8815f1fb643b40ea80fb041604ac08b90e506f206bc0ea803b0296136427d84ef187625e402b932b264d04ae0e5807921dd) (q (ReplayFast.packedGroup 6 0x27fa324c6490223468c3e58a0f04921c1c08846498f961c0c3e687cf0c92146c09f817b2af2401a324d25b0c911f3e3e6925b28f604844d547cd8f9651ec3e68a010492469471480008f9b1f2ca3d838f0a2e161409f8cb122a51f2eb4c87cd0e0604748d286330d9a1af48d1947b15ea1f2c7f4933b27e60e3c573944728391f2e1dd87ca8f9b468c57c47cba34651ec4d08af924b63b6a3d9d23900a2470a3d3ce111d12139473f47a58aea4f9c0da942b225a14dc79883df18711e7e3d286410f3e5dea3d2c7a51f5a04fc63a47a58c6e18ec7d6879f827e31f23c5ce111fc60f34309901a8f0719045ba477f8d922e4a3b2c7651d0a39823b2c9831d9510ee3bd843b0eca054c725477b92aa609c13782691e9d1dde7958de504d23cba3bac1451c3a098c70d47679bfa0564011476588763a123afc46b0d5d04de5308a17115204da3aac1e71ee2053c0ad8fe31ca64e5c9c0475189463a523a7ca2320f23fe40a78f7e83d307a47da474d82c2055c7064731a11638ac0ac8fba8e534174711815f1e711c16382872920c609c4837472984ce098c83d4705a0ae415413590608db33b7477184131dc11b063fc93f123aa2742358caa1002a2a8a32fd4d9134d15561ab851f2b9220944319197104245ec23586af093612845ac8b3f16ea159c2aa8b7724061b6458483332f76197cb5a455596b21554b1e96a9163a0c94a908b088aab2d6436585670aaa4fec54946af8a3e5cb22aac29511fe0c9cb5a8b0927060d34459865f02ea1554bae46ab8b0a2dda353cefd01e2038c6ef46a1a356489cab083068cdf15c4aef40b38166135a058c40901624f42326c9ff0c9304844c7462d8b7214e4233857b24cd14e629c856d0be64a3474f839108ce0eb426b96d707e11866250858d251a58c443b882f101e4baca984605864a28a22fbc12111c917be3698e0a8bbf56fc9a545bf87ca3c922d5ccab0f5d002607b80088b4f044c0a445a5838e60722cdc2e716f1061e0c393fc8b230224c21458780e6229a221d7ef088514be31e88c8819f033c2d34505977e324a279c5fb1701133e2f8839524650ff677c8f312fca496c2b881ff07d630e409284cf0d8a1294279862d036e49e407b83fd1d1d13ce77c8f3108ae07fc85795290b7d133e2b881ff2522133a274c5250f4e0e54bb2435789aa0d5c1c7c4d5044e2d94ba8865715de59fc5a4813f0a0a2bbc502861104924acc2798fe6844f0e3c5b18685071e2d8c274834f0f6e2da457786db044e2c14a64833b2eae47e45a4422796d22bbc36d8227071e2d8c27497bb0bf60d3c43d88130516095c1fd87150e260ccc2bd93cb063e05a42a88b55288e4f0459d93970a5e2b521c7cb61071e135411397bb069e1edc57785870dc628142c78b050b220ccc870459196c217c411384d5071e5eec57785870dc6163c58286df069e53243588499140a092430892b30f6e19b4ba2868d191a0bfc41d8135027e20bc5a495d5108214d428785b304560f6415b930312d1163e14596cd069a5174a3181ab063d161e1a7887b044e19b45b4981f28c22c14199828b27960bc48bb438f871e13521a7c4d5069e0d5a2a3c5471e5113a61ab84d4869f0d3c27489290b0e2d8c2fd8227125226bcbdd8329160a095c215945c8b0f2da411395ef0a8e0ccc5b08b851e9513a65b08aef107228143428c8d16c50d3e5b08b2b044e20cc336834f15de13a430587a704562cec9c189af2b36161a274c5ef0d4e1aac35685f116c61954372975724322d2459d851b027e5a9c3d9880505fe5a94274418588de06122c3c329160914ce0a8902689ab2c64b10964f0aa62cac2c38b3b16c20e5426a8b630bf6089c2998b651632095c1fd8a050c860b8434d95ad109608ac3f2976d1055161e908822685471fe440782a28aa72c6411396212c9e02a4a2e453389aa141633a8b6289ab135450284f38c722d82278c3251609135626a8b6916322bbcab48879107a2d846468a0489ab2d84113964f09aa32645b344d596c217c4a2586c91632089c28a85350a762d2459d8eab16565eb4b104227940a089c5b284f116c618f45478aef04ee2d82113c4d516ce195c50284f116c62bbc1248b6118b208e431c822689e313c426a910916cd13c626a8b670dca550c5478a0509aa2d9c33a8b6505ba1bf45b08c590472190c85d44d58dde0d5cb50445f8812591c120438f802a2d9a1abcb67002a2d821a9c4a3071d0d3e3218a04860b51f453f420985ba0b7c52141db9ffa39940a88f80830b54c4417884b105a45eca3085b92c6255a47e0869a829b0924088d717000101b63428111030a14f40364111869e0c140c297f7022201b476c856507d256c40ed8e0e822306140368111029a1acc371834f0aca19dc9fd81be829b0614bfb8ed9029a082449e918484130614bfb814d0b361c8476c820903ba4612104c6b70b3615942af865b2f4d061676c859b0aca0d5c10481a12626157c35e845f030908262b2859b06ae4d0c1a783531912082435e8c2086a715942cd84d50d7a156c98984f10bca259c1a986652b8d13c6088835689ab0d5c44b812c8967037ca1c945e86af19dc76c859b06ae1c8435e931303a631741ab93710b361c8435e9313285657dc1a780f9060a12ca205d0010246538a1abc34f0b3615941ab8ef301ea378429e834f28ba) (ReplayFast.packedGroup 6 0x142c36284ab2736474cab89433047a0aa402883f108ae466c2dd454da72e15322e8cf611ebe3d64ac98f5a8a9b42c428542f38d8a0bccbcf83d90ef504ae095854d04925a2a2a6c2391e9e3a9416e8f66825708e43198a9515122a645408a9120be0924237857b1ee23d3c1ca812b2c1a2a1a25cc2612bb63a4a13bc8410c665d443738071023a17442a693e9191e0eec3bc94e304ee619cacd94e30776210431984b9024257b225cc9a913460bb42f886df0e5220b430484b929811ca640f8c8c8a9b210431980710722153464783bb08de538a2a6c6e710820f2c1ee83e500e25d442e8811d0d92128c9aa97592c82143c386854d272e25243948e4902be1d349578775056e2e5c0ca95a08e9b0574436472980e2392408e815f1c86391c7228e1911d61f4c3a493b11ba2057495787288ba30474319822b2b7e570413c84a30ba24fa213cc11d191e0eec3bc94e304925754aee883721121e6479f82790e63057c76543bb87762682383c0ab25fe02b22e9c6e70d92466455f45a38e9e098c79c8f6102ae3c522c5c75102590a36729815d02a63894a9d8e0280e30a348fa8071169a5d44146443b82b2057c78a42ff88763922146c0710e0e24a4bab86e70dfe122c59f8b6b16e62cbc1ca828d0a4a0d5c2b881ff1df206d494896d70b4648dc3a68730851b0e5437386ff09160a3431996a710461ed417f85d30b160d5a2e9c46b278e174a3dac3e507d63cc48ae846b071d1c1e038954516991b5e0d28b4a8d5b61e44bf462dac925f4498c40fb81f63a6a30dc3332abd17ce7b780031eda4ecc7b54555adca233a297c331095b617c98c43ada4724c7c15b414d89264c02038c14d2ea201c217fc11106d63924ae0943f05fb49b461c4071829a1b9c37f86330d9201c4a26838f09160bf429283ad15d22cf413b8a212f5a0bfc59242fd829a1b9c37f8071091624a470982fc89171b9c2aa42fd829a1b9c37f80710c660bf45738b25165a2ca424e85f104921b7c46e92d5186a0bac2458afc85fb1b9c37f863300e251341c782fd095a2d5c6ed8b38895b01c4a26838f0dce1bfc31988350ff20a342568ae9167a17c429744ad871e11ac16a94a115e223e408e82490eaa43ec8359443239211f217ecb3116822d6c5b685f109d101c617e8611051a01c4bdd856b0cda24a425683c10a223a74301866d1d3645da256d7bb0aea1b9c2c58929095a17cc724985f07e21866a218b888be75eec33684afa4720e8615b8051256d01c637386ff0c220a3417e858b071e0e8449482390be612bc30c83e524725d340388b1b03660dcc30d870d272e49d406c955b001501c6ba086e70dfe18cc0f381fb157e01c400b8eff150d186e99a83728c3308e472445f387b23922257c2390ea23a5425794cb1c91162e37386ff13a63cc411c83eb1c910e86494828d0dce1bfc1a083a113a62db411c858b214d0e8659886e7071e0e842f945d187965e7a1d0c3410c661b9c5b685f10ffe5a9c1ca84e9023a208c87b8b5b0eaa173c1e5969085fb0e8414686e70dfe0d041d6835703fe274c77c8f31036a2db411c85a307d6162c91b82fd20a90eb637385250be50e8649486e70dfe18cc30c83a1036a0e3c29282ff2ada2c920dac57103fe3cc40da83eb272e30e21d0c9290c320a3437386ff074215c40ff89d31df25b5c11c85a3246e25a21d0c6330dce0e3c29282ff164a0e84ba642ff84921b7c235852f0fc21ab442688530f6a20f441482ff0c3604d40ab83ad110a174230cc6e70dfe18cc57c86d708f60e3c292855515d117ce5a08555ae9a128cbbf83a187961d42146c6e71c521bfa0a6c611256604440a68aeb04920e841b59299051a44047f3815720dd0e860a6956116a62bac12483a116020cec14690f48743053437f86bf15d6092418e942b044e0a3631c8b4a844f44047f3815302b2055c7ba8e57251639320a6cb4b0c66195c5a78aeb04ee2a2c36497ad164e195c5a785f10c662bac474846f0a5e0e5411383fd166d04468d28657022101be1d0806e82230444578811113ee17cc08891a315f2155438186cd2c5e5c1438a41118aaa1c1ca3d8111029a2802088c5f30f9a15542f88111234a18cc38186bd0e0e468c09f814d141e18644ff849b0a36130442e8a0510120a344fe46198f7227f430c8a0328060e443e7862d044d1f362aa91a5140e38a40bd45f38aaa1c1c2f98af48f97126c2604649ab8250fa2f9c14d141515562f9925b0aaa1c1c59f89b3065e3f9454945f38e0e1924597838f0be6468c5bb8585234a18cc38186cd0cae50745b946498e0e155459f8e590e051556383947b169a51ec38387030d7a04448d18b7715e615544d98af3096e04b409f94970a363c8c2bd85850b1a50ac1ab973916b1155624d811124b60e3c2c291ef282d044638391a30f9604443248b772d322dcc3e6925b071e16142aa8929165d1f360888707191e469432b81110e0e468c08e87030d7a4fcc268870d09a64cecbbf86bb13660ca45848f9324f65ad2324c1110be71c1ca3d8b4c82230444324947b166e469432b81110e06047435e91a328f63fa49f984d307222d4c5a78b4b288e17ca088c7cb0e06047435e8707234a1f347f4933b09a60e44b8b80010492044432b8a0b06ae1f3e31985852e3a17cc43d87330fc229223e6c6490f961c1cb8b80010492)))) (q (q (ReplayFast.packedGroup 6 0x282450385f100e204b44ff864d015627f43bf838f03da14946fb8f4906d6471464d825f26463c8c9cb81d51e6e4c0c0cc800281571ffc2608525093a0d5c5018597272e54ca038d7511416281cbab8a0923224d541c789fd08d601c49f483910b7101c64c78851065227e4acd9760804f044437386ff07d60f9491c898f13ee5d5c1ec8a09140e15342c586df0be24fa4326800305e60dac9108abf0a1e15ec24c86c509560c74501885913f1008eaa280ab00e2008c0138aeb049204acae081492b7e21440a287310519051605580710046009c5758249025657040a495bf10a21742095c22b00e62bac12481a9169502ae0118b4c804f008c5a68071004e3c4c12e8023015605145758249001e2d2c0d2816b12e6429a013c11100e2008c055812b028a009c1b58b4d15d626ac5938b4b049218e40c48121166e07a40d2816b087605447e941e98bbe0adc17f82270e1a0f9426b41899356000c0478a8b0bbe0e347ba83e507d60f642f9402780462d340388023015604ac0a28c3900e62bac4d58b27169605ac12493410bbe2d3c0138b37024246040c48f3a804f008c03889ab01562bac1248145187201cc0b585df14ee4fcc157802706e506a631c87968313055c78b4145a8564b740a4953b192e00bc12e8987135504ae0118071028a214411c95c10ce605240958c3900a257d4a43412b8222008c0a295c1029208e44be867300e221442c98331045602ac09592df0566583c10c823d185e0e9c25f86330df2121c8e28c9b040a09e48d98ec5190a1ddc28085790e4a37e20c3c12d009e0e920b5caeb169a2a2cae18b4a828b02ac3c8802300e2472a095c26104ba56fc12f85df003a00bc06281492356246c54540ab80e202ac130825d2b7e097c00e80c50e0d02ae91c802300e202ac42882392b820cc402b823d0292086c10e812b1d2230e2095c11100460524364859312fa12d461780f58df21b1a055d239004601c407a80ab0256164c02a83a4825701c409682fe815748e436481490296006c01880c301ae02ac1e286731c12555421883f081eb008cb3f923900e203d4957896881eb48e4011807105fe1e245d8402380e21b9c420827701ea4d5409587511e2621441ec825d00462e3c0b5402382221b9c42080f5094601c413b812b0ea20f2cb6281870e1a4d54a0187890782103c789825d07a20f6442886c900460dac9828e49056e3eac8cc80dd0ece0514543822f165905160a281891c0239147238e3910b639020c4c1591f8a09a47e44187a72e06a47d5416b80aa47344b4402381ea4d5442086e700e209dc09587510796500c3c483c1081e3c4c12e83d107b221448c8816b030e008c0c4816120b6416420c86d88313433cc1290c6830f01c407a919126aa1b9c13b812b0ea221041ec83cb07a23c4c12e94030f120f04207816b10a2128c4368189030e197a0c4cdd102c23ba20c3c1931c320584821416b894612dc0c383570cbe07b40c48ecf1c56389470b8e311b9e38bc0228067042254041bd816b23c50626132818920ce3b5c818906903d25444281906c831305847784187804609940c3816120ce3b5c20b9068830f43dcc1290fa8257128c42086e727d20f2c1f2828f2f3d03d613b884100e204b407a8189272e0aa491c83e507d60f640c3884105520f641f583e5247206249cb80f500e204b413b812a830f061c00142a9831209dc038812d01ea0aa217ec34116e50aa61b9828f24d9062607a8071025a30e407a8071025a09dc42086e724720f941f583d900061534095818784720bcc18c412b80060a542ef85f3063626cc12489a081eb061c038812d04ee210437382fd031213f41ec92df235a2afc287801d03b212ac12e82a90b4203d40969751025513f603881872e6201c40c38277025a0a3c4b282fd03120e34adf83310eee13f42bc985f0b7617467b88f1702b237aa2ddc12d04922b9c5748af10eca0e541348df28af3000c14a84111c124adc01b85011bd637b46f1824901c61d82280c7651d960564c1444fd825a0e34364805725463a44995842b047a08749b3438d8ef6098412e825f0bbe4bfc00e8c4e85fb4b94910828e831304441b5812d108206240ec8c850a160f64280838c83130624b9842a9b05e326c12f877a83131b9c0c4850f095603d63738abf0d924fec33685d70ba64674c17857901ea0fc41d392b7056d062636481110dce2104096818906d65d441ec83c1051e0aa4adf82390eee0bf411e82f500ae13f4363866325d913f6088812d00060dac27e95f703320e32280c32916110e364df89df13820cec51942fd8dce1b2410c821d237e140425595f727f619b4976866708560e32154d2b30ef50a3e01795c104ba1dea0c4c18912ca153425595c107b225243bd4187822201c413b9751051e061c1b58546830f04b4147818710820f64ba88547097204b43bd95c105f9061e0c397510dce1b242a682830a8e0d2c154959a863729e465093b313e10a3e08884b9025a21043738239051e0dac3bd923907ca0fac1ec800306361534179431b84720c66ad085d085e729e44818ca12b2627c2147c239097204b442096e505e60c7418d93972c360dcc3bd83d9305e03e4285859f051d0bce11c812d0972210437382f2830f12e442086e70d920d34b669683063208e40c382f323a10aa6ae0926d2f3e) (q (ReplayFast.packedGroup 6 0x4c7c8d58903003a55144d0825d136604ac90d400784f200340dc923900461364003956107ca16fc22e94d10b6d001e2da97d52c7e16f42b483b908ba001a0e9c1d9305d06e6006923904f2008c26c8577037206ec0e9864b01f216fc1dc95610fad003601184d904f25f94364800d18724c2c38685770ad2397c8cc400d80460d5c26c827903d2001436482af1cbe25bc006424baa8a4aca006c23909b25f94006824a855f1b244b7940702590ab6c33822f29c509e613c8569227909e6364896f04f10aa601183570a3e001426c847d288e4b0a13cc02306ae147c0f4800509b209e496e8f1323ee061c1258c9b04b23922125c51f1f66568464f81ed049509e601183570a3e136413c9239192e0a3c15494470afa1b8cb6689ad1c4e240a154cfa92052053c84b428f80460d5c28f800509b2326c23e92df235a511ca8b8c2284f3008c1ab851f03d2001426c828f0b2609e2147d2990292052cafb802f27760354a2382591ce507a601184d912fa0a3c1ab851f1c1215dc2b9812d03d20aa41568279253254ecafb95eb288e425c0ad8e8884f304b401183570a3e136461c847d288e0e4c13c42ad9c1219cc25742a99c1215dc2b9812d051e25f4339802309b21b24bf28e5f23320eb461c41e99c1215dc2b9812d051e25f401184d9084607a4bf291b5237a30e42df86fe83d3119c096802309b207a4ab086e318ce11f41f58c3883d304b41ab851f09b2511c7d483bb03d21aba147c6732c890a36a9d97e50bcd0a1eb9785a70d8d09e66fb8e1104ef04fc1dd4227afca30e2106d619056107a626c84a10ed2272a0dac51b0a3e2cea0d2c6c90dc60e2a0cdc46126f2195442a4145825a48e49458b1a819f48e494592852fbe06da057c13f0b0e3842002c023000a05140cd851f015e0e941068a04815f0514011819b2432147c0028a07071e28240578ad700da15ec50788ad0a72282a057c1450046066c28f838f0ada136425492191412281c2f889f7027e27f4002898f015e280c25081a510b227e40da80cf1ca22784507808f0a723b045058e770cae0a1c24783b907f106d60a280230336147c7f2838e834b226c2bd858d2a06283a0cdc19b03d205140da8023023a06944fb8fe5027e280c1ab81ed2e2a3ab40b1419b8362008c088814527e606944fb813f140612840f4970913fa13640cd836b201a1b840029219140e28242f8822707220ea495791c30bbe282c7f1863505ee48ca113d3f320461e84a8391c50cae103ca078ddc83373c8c7df8c3903da066c91c83ef071d07a60029760836b0514364856727f50696002898e828b00144c7814500462944002864d025a13644fb8357027e07b4791953b1e910516002864d025a008c26c814513fe27dc4c7813f292e3c8c2bd8149029654ec0d241b180461364b3f41a5ab5e179c00d80c30ade02b20a2c0230a3627fa002c023000a146c0a28a51114a15c40ff8ef91e62067496d84912f1215ec2338a0b14aa06940d881b703be516c529928d2ff6296a0d8c0551799069601184d90ae254b40ff97e3247230e20a2c023000a147c2ba814509a252d426281b5071d051601180050aea147c0a296d7071d051690c8a090046001428f814503fe0e3a0a2c023000a147c1c79253028a008c26c85752a5a001496d8a0b07fa05ac31a8a0682d738540b08fc2828b008c00292190aea147c26c813f02b2055c50c88a1143628740ff8f3125b612443d28a0b07fa4ab431a8e36816f1d5483540af8dba1b8450e4005925200144fe40ab8cae4c62002c6c9000a4cb405b8005028a24a405580af003e008c26c967f23ea195c0a6816b299618b20b5cc3924720ee475f95132026105c63f9020816f00140a2802309b259fc05786c9265a04bc61c8657016d051601184d9125247d40579253005e006c01893d325d2195c98c80b7829a46aa002c02309b259fc055818f06c606947fc80b7000a3f4c0c492391c2205ac15595651fdd00161b180ab015e3efc7fc80ed000a0a540c7884f263e3f8c708816b057a0ab40a24005852a3fe40c780c5013a3afc0c48fd311323f8c15e91bb05c6001402280390f52404c708878f07ca09443c5902a83133afc7fc822b24aa315415740b781563fe4505818f06c608e40c48fd3016e03dc75f924d24aa0aec7f196191fdd02de0558a0b0312069449480b7015608e47e980af1f7e3fe407683630ae23be40ce81e526b61e6c7f741a5815e0dca0c4c2391fa63cc4812846b18b105ae0578c39015624a436493830f86549cb2497d10362404c75f8417190e4082055c0ab004504ae09f813508e6552c82e92ad029e01c2057c1111252008c26c86c906c60daca9d81f503f607fc05780ab052a063c8068ff9057e04ac7e992df1c2250940a2c8b71d7d04ae15f818f249a3afc91c81ad03460e141558e111f5e1e7460140af89b254ec0c7823901563f4c8068ff918b20afc9268ebf247206b40d180af1c2201c47d7803701d201fc08293ad129601dc22285830e7640a43b8852b0b6d02ae09f89f680e308e47918f61027e11ca011c0231402009e373802300e247cc37386ff004e27f4055838f025618cc50588350c66122c50396a713fd04ae292848b13fd02ae01389f70dce1bfc319944d2ea2282c50786db08f501c60118929004f04444fb86e70dfe18cc4c780272eae) (ReplayFast.packedGroup 6 0xe3c0678b7305aa2cba067c023001a014c0da800701560014059863309b217c47558b310e5220b4a98860b072208ac0678e48820f04fc124846b204a569c87d40bf801a0e3c01184d9000e003405596e10296014c05f95c1287e041ca078c38820f008c28f8457017e014cae0943f00461364003800d01565b840a5944304be02cc1e887a71d96001205fc02309b2001c00680ab2dc2052ca21825f01660f440f440b38156014c0068007000a008c26c80b30a5e25fa059c22304be510c1fb40af8d3e18f439240ab80a6001c01184d901564ba432b81492f8602cc01980ae8167001c02980ab0046136432b92e92f8605241d5801d015f09740c340ab8046136405580530cae4c641fa96490446061a055c149006202aa029c053017e008c26c94b5024e044405791ad01660034a01836b03ea5d742da82a8819f088c9d1825e815f551402980bf296a049c929907f2a1a02cc01184d90aea54b4006800530f25eec4c280cf015e3eca05fc24b017e0f940598053004613642ba952d020e0012057cc9f18b2147c05740bf8166014c2ba81110dfe131435f86bb0dca109cbbf94bb025648e41dc928b074602fcb64949130f24f4c3508317045104ae01184d9000a003402980b30dfe1b94262977f0aea558409586ad034207d45f797d5055104ae0598005004613641fb822312fd02ce02985750559014e029812b2472014495b8851016613441f284c48257014c08886c90256017c0d486f9047208f410d821d0d8e131c9fd41b184360864b3091d28353014c01184d90dfe1b94adf88512b8205240c3cc2f000904ae01184d9000e003402989e72a8a4c6442895c10cae052461c91c5078a2662029c053030e04ac56b802309b206c4269972f035106c60c3812b15ae008c26c92dd0353003401184d906ae511c28f9029027e26840f69097051e0aa2029c053022206c40d482270df2551400686c91292097c2648c9b1871089e00686ff0dca4984a91825e8447036437286250dfd06a60d88053000a008c4bf8107879624d2029c18702562b5c00680050046136464b83cd07be0f9402983b92a8a05348d680c504be06a4111810718d609c45354223801a0e3a0d4c0050e0a04ac0068023033a0e3c2e285ae830f04ac002802309b21b24ab086e32d9a319c7148187126a0f94095802309b21b8c63380052ac238a436496cd030e24d40d4870d09ae013c05941a9aac204ac01184d90dc6319c0028e290d925b340c3893524720adcb98419d98463f4c27290ca830f118c310811682571b24088812b0e1a008c26c800d0ace397c8cc85b52a520dcc46791928257008c26c800d02561294b6986bd0dfe067444c8259030e3c4c26b419d80461364006812b094a1af437f8e5f094e1b241b6802309b2066cbf28005030e24d495684d6830f008c26c97e5000a0f941e5824b126904ae01184d92fca003400294bb09a21e240948f132f764eec26884d92a8a066c12e8935255a2b2cab0963e81eb4e6ca5d965109a10036003800500461364bc4800d0ae215b409680f52472325c0959561256618cc1ec83eb07ca061ca718b6b182e2bc20c3c12d0266061c5978b3f0a360e547ca41878be2305c57387cb15d104ce1dd8c8f049204fc7f18fdf1fba3ac4ac98fe08257003401184d901ea325c91c856d0ae21594003812b0af6175473b83b92356007c8ad812d02663e4413b8dfc8267269c592949715cd04ae006870d0266008c26c80f5192e48e42b68571025a5e24002818707b20adc0954187af12061c06a81f90bd6123c5c441878dfe1aec006870d01ea15940038187091e11fc24891ab0032007c8c28c7123ad061e37f86bb001a1c3408880f50aca001c2f5836b040246b42aa83b92cc6007c63f92ba826703d4006870d095e08e207ac00d0ada15c4096802309b203d411380f502665e24002802309b217ac1b9929924c224d41e8897e81eb04cc00685650ada15c4bc4802309b2044436482010bc2061c12e95db01b2088c49180f52cc5061e01184d92a7604b417f8004826700342b69789000e008c26c81330bc20cc4c2f989707e104ce1b9800d0ada15c4096802309b24a6461c400d804613641468187001a06a4ae08133287e30e2099c1870bce008c26c85ed033a04440d4948909220dcca2481e525965e24adf86c9000e379c006800528063a3c09941e9926a00120d4c00d03d2061c01184d9051a5e240029879126900360f481870bce15ec2f68491004613641469789000a1b2403992392dae4c7c1f589072fc64fec0d48c9f001a56820f4c1870bda008c26c828d04f20f4c1e38031003e0e24a878c38830f07a40c342adaf7608e213cd7890046136413c41e983fe008c26c828d2f120014b6b87891e26214412e893512fe066cc1b4187804613641469789030e03640f4827983360f1423f85e483d3001400f8331235a0bfa06cc25f01b2249a0c3c6c927f6061a0dccf1904c63c5a0d4d4df0776323ca7182490351061e0ff802309b20a34bc48007000a394411c812b004613641469789000a408c56f92b305fd04ae11c812b29be0eec64794e3027e09240d4815f1fa504ae64f813f055a000c0388f190a360a84544400da92e59e2003c77f0d920034003896f030d001e00692390046136413c97e506ae147c0f480050372074c00380c303be))) (q (ReplayFast.packedGroup 6 0x5fd42bd8bf31c7e2fdc31b886b1469049e1128dcd17e50396035803301ca009c54340e586ae0334035803301ca2cd400a812300d6049c0948c29173a18dc19c95670b023094112832517a504a603581230a46482442f917b025204e4bb88b9e827308941928b7e8253148c904885f22f6048c03583392fea0c94594822515f9049e5608a9f15720ce429188730af6160455d84ab27c22aa2072c675019a01ac59a813324fa217c8bd964b15cd03361ab80cd0cee009c34280e5021b0054bce86a9167e2c4c939822b064a566c57f40e5802a01ac066868516222cbc939822b064a3de2066c06b00662a1c00a8685019a01ac0918033157a2b4ca6d8391072a1e8c59d40cdad52048c00a863729b61aa41c887a32e0500ce0358033019a0cbc4dc810d2a920392023c857096205f42c8804681cb049c01980cd0dde327407296fa824f0d5c019810d019a552407285fd024e14a437b4127aa9215d432097431905039601980cd2e16219c39983570066033459a8b7b27b60b7c00a8b22806700541958033064e2bea019c0e5021a03340168129024e00cc1a94127819a00b40868139024e4ef42c89293045904e608695d9025104ce3228641141504a60948641021a552417341298dde0c24066810d005a04a4a2385b522ae0d5c2ba86cf2dde54b48ed91532012476423383ed02aa387a094c4a5096205f41a38407277904360948015052a0434320806b02575a84b8186a92d1104a633a801500d60cac094863724e608bc51a4129981e2ff45fb8a410d51043600a829514161914035832b158e30443548bf8819b1bbc066864101eb19dc2cd40cd81ea0d5c06686f710ce1ccc00a82950dde0cac03596890d522c4c365857528021f842cd40f5802a039614a9672819b14a41ab40cb890649c205bcf7d1fe2054472e40b3865a2222055c0890116032c066935880a7041c11e402b9bea2f5a00cc019016500a6abb82b0804f1b2c01383a900565eac21b802f0052044c2ff402b804e0ea402980ab01ca0054908802b27ce04a4086810b27ca1a72015c02b2422014c05580e5002a009c1d483a30ace03d405b803503621a7207ac0530156039400a92112b361a7205bc02f004e0ea411e402ba422009c1d4802b005202da072c66d270614b4072856727e62b5c94080f5021a4f94af340e5826602ac7f2802707520e8c29693550946039414589eb290a1b0c35d834b06424e5cb9b40e5804e014c1d483a326aa04ac07291e8826702ac33686cb0dd64e0c387858f2bcd04ae4ed832917d1049695382b681573f9405540cf888e11d2055c053004e0ea41d183910a5a4d5425181110aea5dfcb6d8125015604ac1928133019e5ab2099c133019e5f02099d4db020e0894584412b80a6009c1c8812b2f825ab4a6d8b1c8257009c02981110aea5b6c1d483a326aa2e64067d3bd2636033a088d637021f048cae540538a5a014cb9e40278f4658942969403004e016c9aa878901c9009eb65870d0f464d54b12852d09b20adc4cf8b8b171e030c91b8595021e009c1838594821f5cf418441078066033a059c02b0165033e3368603019d0396336823d043a033e14480ae817f19c475a40b782524f9c059c70d047a0ad2057cf1d0ccd02ae01a96e3025101c601e8c3a808b4264719816a804707d41b9401199ea1c3a006c1af06e9001e0ec8010800b5514029800d000a008c26c86c9015648e40da80710dc64acc003812d29964ab494597bd028a043cb6495291d5215ac007838f1cbe47946118eff0afa2a32003c02309b202ac038956107b20fac1f292b3001a014c0da8c972472001c00280af0266000c7918fa51ee23e547cd875300fa04f409f813901ca1064022844906f22e8c1228247247502be08880ab00e2003401184d9015e02cc1b580f903ea155462e40b38dc648e4a8981b31cbe077c8d5975d1102006ca1e40af8046136405580712ac20f641f583e525661b8c0068053036a325c91c80052d9a57dc23e943d016e1d3c13195c1033901c60388023001a014c0da84d90156325c91c8007000a02cc95691ab07724c7c00e801f04ba02bc0cd9473017e074c09985a31ee102fe011800d00a602ac0da80b309b202bc1c785b50af64c7c956923900e6544c9f581e7001e173c41297470ed60592057c0ab016646ac00f802309b2625c0118005000e003405584d9192e014c0da807101660ee48d5801d04ba4c7c61192ad003e02fc057818f24720d8c0ce838f0b0a11c40c4813f09ca10b48b140af89b20f4c1f586ff08a61af4bdb80af22cd02fe30c84d9192e48e4c4b8c23033a04cc7cd84e5037102ce5d680718cd202ac05986332ac205348d5801d04ba007c011800d00a606d491c80bf2682136464b92ad00e2001436496d107a6033c31c94e32a4e16d46459164819f02ac8d5801d04ba008c0068053036a48e405f934109b2325c9568071016618ccab080050d92323ca9385b50e4a308a059c023001a014c0da84d90156325c059813f0cae40aa059c0ab017e195c05940bf8f6608e2059c023001a014c0da80ab247200149a08c9f21a902ae08880b30df202ac029800d000e001401186c9017e0e3c0da812b019e2db45788b6b020e2cb2095cae9167e2c940838b40819f008c003800d01560e3c0678ae715e648bc57a40cf800e003405580b30c66) (q (ReplayFast.packedGroup 6 0xa648879403274e1cec3b8819f195e0424a1f419f8a8253ec9cb904a8127023477f829900721044210824f221e4e9c39e87490126063cb1d936d20960654657419ba2c244ac0cd8f0d05321994889419b852a050402b866521960a5c889418982264b920c3d245030b19947f6414589f20f140188e6a8027004cb4087410a0904eea44813a82670b0c14087bd0685049e8ab86132291043622b977681cb33f465a815919d502ce1a6945d0516571c04e831f03be3172047c07b0309020e14595a281030a8c445882327ad01fe59989b7011e2a5a03ec36b040d01ee03f8081024e01f403d88610daa1bcc31d88fd0c8221dc342964b130101f603e889e80ff01f444f807b10ee049cb25808100f6218403e807f11fa599c457407f80fa282c03e867d117501f603d8861010201f403f86d50de619144c0812700f601fc43b964a80ff01fc040807b10c24efc47e8675124901fe03e808100f62184323949f24fa24aa03ec08100f6218403e949f119901f603e82e7010101f6040807b10c24efc33e88fc80f7020c072807b101e049c1b180811fca13540598027044a239c08688ec80f701f4041880f11b601fc03d88b901cb04cc093407d91ee1f9403e880f024e0c94497807f024e0cac19688c3044a2232041c145024d01f6041807d27dd01fe03f808301c9049e09388d8829b0d34a2e828b2cf60c7c0d58180824f020400a88f681cb23849e088ec8103039446c80b312120394093808111b2051619588be828310949fc408182825174040814191b204ce19288d281030204099809d00f604e6145831f06aa3172040c0a900fe020c04086710f9245d44878139129e24e44a693dd0b02205443e95d3122504e647b807f010601f409c896b16764f041ca93f6827323b403f808300fa4f742c08813102a1f9c43e841f072a24ecae98916810302a409c814101020514041807d030e1f8c0a64081826602741c7807b00fe02049f2866d1bfe0a2c3618e3520920c7c29391932066171c826414180fe020c4ba8947131625b49ee8581102a21f4ae98924827304cc0c480a90ad6066c09c8947044a05020cec1e5180904e6054807f0102089446c819d0272412482982a705925f84202413988d604e20cec0a9033a11ac4a9833712590676364807f010241241559526833738d4b7092ee831308940a2414da79205320c3c18712820c944984187901a01fc04193dd121d05ae2798256829b04e449c414589e2250a0a0c325126504e6192892c826706acbdd412b8ae214f42f340e581ca2424094c53d0009049e152940881cb0394093890911da0014041853511ce13344664127921200143648127054a549c1c78535111201fc03e81ed0242067c3be87fb282e239a093c8e1054a4d82072c38f12ed0336a5280aa808f0394023812700d60054588801502662c4a023c1270a42005407280cd2dba0d5c42f88030246049c0728015006604a4023812b153a5c54559412b824600540238861101e217c09380e5021a04ac5c8410da78a04348b9412b824600540238803024e0394b8a8b168253048c00a92111729049e06680e5002a2c52072c0cd02522bac094801502460394093804706ae2bb40f8900282530d5c091801501ca049c066806b006604a40958b270bfa217c3d8880302720a2c0a0412b825203340358b27024e048c0b48129002a0394023806b278a2ca2094c6d5002a048c0728127008e033409585fd10be1ec40a2828b025204e40b4814d02cb19dc173414d8bfa217c8bd96b713a9051609585fd10be200c00a812301ca049c0198141808e5c545464139863e0c8419982eb2935011eb71804682571b5407280cd002a00cc0958141159e19042358a6f156227a2095c6d5024603942ba86cb019a04a4ab18b4e8253190423586f310d220a429493d8824f033409383251601049e1928ae3024603940668015024e1904aa4978e824f2c142fe885f100615d437783092a5a07c409f97151d5e402c3b683e1023a3f6458140e5819a01ac0728645024e1664522812300d600cc54386410c6e04a414582250256411c43087f90936217c369843505d60c84594977506ad04ae6148675185504a6192806b0c8a289a093c6410c8a18dc093812902661812094c127064a28aa093c129072a04ac091822502660e540938a1718ca535c63641338da6116c28c9214825700cc562873513d104a652a81278cea0b9a072c0cd064a01ac091801506ae04ac0728afd164e089459493c50bde04360b483fb1bfd0396b7c86f310be45ec3548b3715d25adc5a286850cee0432066c0cd01ca049c0948145027219d40a6813324fa217c8bd81652c962ba20b2c6a906ad04ce06680e5024e04a40a281390cea04ca0a6c35716f6328c5a24145a9b60e545a28b3b002a599c42f917b02462ba419c97f52e062ce41129616827304a409380e5019a01ac09c8a7b067d04e61ab8139174e1aa43228a1c82732cfc2918bfe8253048c01980270f465d241c894db1525049e00a81230066049c01387a32e920e44a6d8ab4824f03940668015024e305460086a90c6e190460e8675183d049e09380151625049e0728015072a536c09382e70cea2c72093c6410d5249f41a7886681cb0054066806b024600cc0728bfb17ea2abc5c6802717e2148c904885f22f6049c5e292832406) (ReplayFast.packedGroup 6 0x208bc239030503ae1838097800a321404b834d2dca5ed4959867718ba1bf405980f903f608e46e940b78a663a1a04bc68d190a1a2c98186e3000a524c62e940501f207ec04b836b0dfa57dc03c80b7001e4acc4bf86c9108214ec08b812d07e65f141d5801d11e203aa05bc68d190a1a2c981823906625704336812505a60bd442081a507e5025e642949318ba07ec07c80dd0d1a501437192b30d164c0c33b8005113a52fca2a83e118ce14ec09680b712f2000411c95c10cda273c4b2836f0cca1c7c04b96af04d2376204bd121224a3bec88f904f223a3fc42728096816f04b4326872b016e3c6c6f78f851f06000422482bd0e4e0de4111813d026d065e146819703ea0d441af4197851e0a3437782930aee4c2ca458307032d0a4e177828f851a25ec0fd828e8237570431f4035823600d2147c66d291a3172146c01526f90a26149802f11610a06340983527a904ce3518132846b08d44fd427995ee0924506427786fe399a123c2470fed092e43d87332e95091e370813f0f62200ca4d971909cd09162be86ae846b600c572422995d609245a640eb8806278203dc07b01d5089e03d82c4844701ec2a7421d80f64cda10dc07b0469085603d989a841301ec396420180f6252a0fec07b2a2907de03d946a83d301ec39141b980f61d720dbc07b0fb506d603d8756836301ec91541ab80f648b2049c0931b2506a6232871f0689067e1828209156e0b844fa419ba32612220c4cc192e3630020c2c5810b1a2ea20b9c7110197032c5ad81478cee2d7a059c34d01661a142a340cb96be051c5ae8a030c8e061c58b82e101962ca40c483570f1a29bc0c2846716522d7447785712fb60c2c0b98b470a6e17b4bbe8aec83132c5c23595bb2d3e148c28e8b39004e2d1a065c18716ba280c32380cb03121bdc2fe8523168e4d5459c418996ba280c32388670e662c5c170869a8197061cb1689ad11de154c06581f703fa3172065c1870aa658b44d684830d2a032c29b854b037d061e5ae801516ad05ce59c891516ad051e0a38b57030e2c5c0028535031214f41c78aed168e04fc59c86e318ce280c32182d5165205cc5818ffd05ba2a3445a964283132bb450186550dfa05c45ac4173800a14d43718c670d920c344b78173025a1d8c793418794061b8c1b1979115da19545ac92b304920c040004185865a26b20b9c0050caa1bf495997b500022e0c4e68a2c82e34acc0bd41478a76001458b969f0d920cb48ee89ac826719941cf412b89de5cba08ac115053a0a846b241159a720a6469d40b59dea335414e90b2812719fc67a408d865604cc0c2808d08a2113c04983cf016a19943308147022a49b40a492e5025505161b99320822b0a5400d8113022a05040a286c6828f1bec27d967f061105166708d6b053235f205ac665223a0a548858ecd052e06a485f409381260f3c8a24093879e44a405a801b022604540848f97012613eca9d815b2119024e6d782950d8e198c0499110816b0f3c89480b502920f3c8948daf09de13ec0a2911105320a5c78590c9010a015c3ad4145a4da02e4095c53518a102d61e7814909de13ec05a91110cc60f6cbd840b5803e36bc14a8093852e4c9c864408d889e02348978445052a024c05a8f0f0542433410c80b92122056c8fb8fa28173075490e40b58596022407b92c525c642440ad8fa300aa4fe4084812f184e10ca049c295222a0a6414b8f0f219a015cba7866b0f010236228844f033602d414a83d1011a371c6c182750cca35c43cd82991a9206a4673408d8cc21994228844f03360f44222857b012604ac04680b8825719840a240b99dfe41e40ad8caf02124db4a1f8575272e06da049c665052a050400484250352006c288910d272e15aca06941b028e19d40ea94d31c6a04ac185408d817211142bd808d1e22024c2108f09274e1cec0a28ee502e24e5c76941719dee3bfc0ad8caf252e4db4783818f26c5051604580fd03aa0624acc819e81273bdc7888eff052a14442a093971da6127c1e38f09274e051439d8caf0ee2056c082817102e63b940c7811501fa5ce48d7408d816a02e414c9119012614441e3808c830b04cc227857b030a40841e79016830b04cc228818503563fd20c2c133079e3fe40c28295036106163328fee828b4b24a1f41338656113c228844b016a04cc812901f203205147908185030e00fc1e49010830b0e1c0458d11283613dc276852d0cc25ef49038fd12e6a3af414e8184830f0f540c39026828b112c2289019089e407c05a803b07aa409c0a281878c2218bc7f0826d246a061a0a2d41b07aa409c29a9301111d04ce2278451089604cc8b49163070e051427f8507037206d47d241b9811636fc0849207219e199488b8297226106d62258dbf089e45a40ad9093031253aa0a2c4510896458c2279169283618ac3138dbf050d04ce228844b0266451c93f92dd2a763e640ad908e826713e4227844b088a05143158627026636e41434133811611140a284f90cca1a24b9784f9253250ac2d38323088a112c0a2862f017215ec9c586cb0d921c2c6ce8d1b1ade357429f855d042a0c4c09985e92f7e080497141b185320a5c75f81a91fa506ae0d586651fd506ae14a8299052e3ae47e781a980ae05020cfd46730d2506a0b9c541272e49b47698f07062605ca046c08d1dfe))))) (q (q (q (ReplayFast.packedGroup 6 0x35f4c238d588313050c00883e71a99050e00882c501f6050c6608cd30312098c3118cbe8313050c66983dd198e03ec0e18cc919820d0430884670d96282c3118cbf308e1e543ec891d302a56dc6688ccb09c2137ca63808b196e120c24885dd03c60dcc65d868f23be61ac0c44143838603ec308803d028635f46db826f01d201dc39d9241308e188c6ac4143807a03ec0e186110d6a1acc1a883dd1b0e368c318826f01d20afc0a182cf00ee0d1c07e873b1b921f443ac98151b790d4601e80fb03860d0430883f506a235ec13780e900ee1cec92098470c46355a1a3c1d1068d0d461bc835106aa09941a94355807a1844030873b0fa249040e683538c463542030c07702c20a34692815f00c233ca1a8c379007a1844233826f01d2282c03b873b0fa2490448e9815076a138426f94c70922477c0e686231aaa356c6b08d03011617740f1868f06e6348c1b28a42868318446e38ccf1b0636cc1ee803d04de03a46d4807706f21cec3e892410c46357c0e6c2112a15070e07d801107a2334c6e3983f07860bcc6a6803d1b0e03a413780770e7a1d2438587090906070c0e6815f19fd07360e685dd2a8e372426e8d1683871c2c384867f19fe070c5c781cd82c234d20e1cd4d1b0e1b2c38482b719d20a84ab58acd158503ee008834105ee334c6a6803d1b4603ec2f18d35079e070a07dc1cd00221acc39082f71b92368c0e88cd31a9a00f46c3826f057e03a41a38db7078e03ec1a7c3b71ae90d1e2288200868703a41468d7d171e136c33f8cf286831acc0e687210c321ad435981cd0e4211e43848e9d1c6a104400882f719a6361c6a68ce9067f09bc348956a851b03a406f8cdc839b1ad4384828d08ae15ec008833f00960bdc6d68cd31b0e35346d180e904de0afc1a080fd0bba125c20880770e761cf439f87d10f8e1d243dd956b19d238d46de837b07360d0c28a83cf1b6e3a34bf89815269a07340e486dd2d750d0e38587091b8e12ec0308cfe86830bdc6c38cd30022353413780e91b460cfc02586c91a6a0dcc03b87430f5a493c14a81be858f361c6d18365057e1ae4455924f01c635d414a8ce9058e463c07b810d0639070e0e18d87057e09bc0748db700ee08043a1844d0f5a36f445586651ae90bde364865880970bdc663804b19790cfe1e383dd0022334c6c38d4d1b4636dc074826f007a050c8e485dd288601dc208842f0e7a33a43a4956a8287334c01e8d8704de0afc38586cb0e1234d40e1833f089a36f42148381084233a4be8814319fd0cfe6698d8701d2080219bc6b50e122352136c26d04d63302193c70b05a20794b2d81a886471844447431b82be33ca18cc2172c320c5e8bb823880231b24183801086130d8c18043058d960e0421083aa802300446c5805f0d961c2411c8331047a0eac217812480231b246bb8cc3007e0c146cb865907a20f9c3088d8d1b260044000826904aa5f6439d844d2482363c92286651acd004638587092fce057c00843058d92508217fc2ef14e10bde01f803d1a810a6e6ba829b1a990bd66238c7885e71b24365872e85d71b2c096870b0d921c24175830700210bae36586c908150b2636483071c1d0b1636483071a790a4e364830b1a4e4da40ad8293269258ca161c631111d0ad635c86c91b12365485782a4855f1f640dc42ad888618fa149c2931a0d0aae65a815519d90aa635a86332e1d0a965128047154d0a7638594e930710a663648ede85275b9c661428f8d92223a146c0890116199a142c303012508de364830683b72dac5788a0716e2317c58341a59bd236220c1c28525d9020629280808273048443a40818b020202071c0e305420b8a035c06b02c903d6178950480d719dc03580f5032e1bbc0df40f5a8ba0216042809d027205d462e406b80d6011c0cb96ac80d703d40b2867700d6060c2b893fb032e1a1437783090be9060e2b893fb032e1a1437781830612319c3cf8d0680d7059403581830dde065c18481a501120214a4780b5118106960b2806b034a076c433873326e20b4434585a12c8e53520edc6850dee1bcc28a89210cdd069633b81a483070084bed406b8cee076c0c181a50c82065c035828e834b065cb764183832e5cfa0b2c123032e572a07ac6b301ea08dc0cb8165034a5ea4af04165846e065c0b281830dd21bac146828fae7e5a248f896f6851b19dc462423782ca060c07a806d0dd21bac37186cd16ea311411b8097051a19dc447428d96662dbc57b84cf05da54a458642378dc62c841928b0d034a5a8a0edc1972e05060e3718b43167a03d40cb81230ae21acc9fd970282cb03d43598b9281eb03d40b280471679059607a804703061ba436681db02ca1a5437a88670e6623141ab87e1165905960b280f483b703d40cb866b03b6011c0c186eb0d9a08dc37a886110d21fe4407882918c612f41c8828d16966024ae5428d81ea011c5ab423781ea011c5b04223812e5b620edc6bd0e364f4207ac6e301ea1b8c3748b75141a18f40ed8a9705ba088c426869a844728345ba88312b8a2dba0edc6e30dd22dd41ab8b430dd62d4457b81a516de2c34176849b245e3954599822b01a21a720d2c6bf0e3a4f2a0c1c6eb0dc61cba09ed223095904de2cc8c2c81d708dc0a88e6d03b5025e3428096816b3bd405a94ab1df5025e04b80eb06de49840cb8b7504f2) (ReplayFast.packedGroup 6 0xb3c01080b1007a02b405e80fb1a1a058405c8d2c81f7115c08688bd092d02f636597c281630f1c3658d4319de02b202ec07f00de00940088045078e0a34053805d1a86335c01c80ac80bb1c2415b86c9007a038c39e8749015a33841508793031e0172056c6c906464c5a053c011008a1b246be8d3b04e600f419193ae80ff01bc0128011008a0f1c01a82cf0012008431986c90d961044241842f112a0a340de807f1afa34ec139803d179e4ebc26c8c3f0c6a0bd203fc28d04ea01fc6a18cd7089a00e41009317179e0afc30884db1a7e4cfc6a5407f807a038c39d873d0f8e1d24ab58ce1089a0df41ff406f804a00440378411084210bc6a28d7f067e338a037c025008a0f1c01a82cf00120084319806f01ee25742148459092e47ec0b08d2e80df00940088045078e00d416786c90e120adc03791e9014e01fc66e40a7802247a438482b70d92029c5388cd6814f011413a801123d21b244cb40898d920a8454b406f851a063c0308d451afe338c138938d252a1e4a030c70b0d960e0418297d100dd009600883c7006a0b3c38586cb004a332c1c0842908420c14be8806100df53dc4b381ba804b00940228cc1002232f41388009078e116401086330e1601bc07b895d258a125c06d818f052a17048fd8cbb0bce2f640f28cc480df00941e38cc9002232f466080450d9232cc030818f0f261d2c92c83233029018665e8cc119660a8438482b70d9201768f48a96804b0f1c664837d089a004465e8cc1082210bc659956b017a1d1a004c0110e120f3c01a820d0011007e65e8607198d00261e780352c320f3c01a82cf08b21454022802100221c2c384802526b2018402e80f7001238d40a080db0bc6007c5f68177236d0186022870b0e1201840448bd100de0ccc0c0408995b61904570406f8d922f4454d80150d620cec55540618d920634022402588b200941e780450042004435986c90d9601ac3908eb3037e29c41b194491a7632f46a18d211a72352c06e80f70576018c13a81c508a206ac02ec11519ba335c14b8cda804b17641e78035059e009402a868508ae1c2c35b9473016216d202ac28f008900d602286330d6a1acc36482c2804b13d402280250bb2115c1ed83cf004218cc35a86b30d721b2c38486b7239201742d990af03be5b84702806f00aa38d4333821f231e4e74053812d006901561b980110d921c2402a405d8d920dcc022802100221c2406d80f700ab0adc0df40258bb2008436486cb0352464c75984f501ee0094205812d055633aa022c01101f601141e783db07ce012c6d68cd31b0e35346db80e30e761f4402a84d92b6e4d443088451267e372202ac04507ce334c00883db0096361c6a680e30e761f4407d86c90d9601542ec853e80ab0f3c1f38db707b636b41bc86c90d96372422883b3076218442728d1703c2116499a82d100d6257c8c2853e808b116400886c9008a371c6a483d106821962022c14301f6004402a805d008a0f740258089015a040409d873b00c234ec12a8d3680c3038c6a8826500c104ee3e892410276064c1379847076e353a09dcd3b1a6e34e41349244815b04ec39d87d12482064416880ac832306440c9cd7d1aa235ec1bc82650399064613798470386355cc0a95b7123a356c26c8d6101160c9a0c4c979000234f4c238d768113004407d814300aa017402283dd0096022410f92428277058469280e31a41040607e93a881130b341ee87090562022439d82c502c21c2c364870901c634940eb930314e20ab40df40e384de247a044c70905620b341ee87d1015a02246b48d6b2b6e2474c0a84d91ae635b40f2808b230a06a2056cd431a826054adb891d1a8a13646a5808b23920c9a044c7d100c6084c0448d7d1af60de4adb81e909b2138408098571a090226364826f01d20aec14b80770e861eb41718363032101166c38d4d04de03a401e804480bb01540a180fb00220f441e38d871a9a012c13780e9008b01dc39d873d24821d24c238d63069e0b346a68d870e12087c02280fd01ee34d415b8ce9284e1e4c0c98d1e808b02249ba93a9008901560a180fb00221c2c384861100ba0f441e3983f1b0e3534025826f01d201dc39e87bb00aa506c1e28dbd003e0ddc0718cff09760e6c208841719d203dc05693f929c24d6c15840e38d96592202ac01100ba0f1c025814307a235346c3826f01d201dc3a187ad0e7a1d2430880fb0e161c2426c948b0cfe33fc09d80f700aa038c7769449066d04ee6a68d870d921c2415b8ce9037e29c417784112ad5038e6c380e904de04ec6b182bd1dda0d8c17180e3052a5144674413b8d6e31a4017950e80bb050c008870b0e1206246c38d4d07ea36dc13780e9007a04ec26c867f179e33fc6de805d060904ee0c483f50c2203ec38586b305e6120c9708c6902764cd499f83148313184417b41438d92334c0a186110cb1050e66983d119920f746638011197a333c66080fb028632fc168818904c656020c4d5b7302a2474a638ccb19a212440f2924a8287004465e86c90e12050c2418cc32c320ac417f8302828703ec3648cd30cb2333c35b82f308da4a5c93540fb828603ec1f38cd281f7050c07d86110d6a1acc0c483cf07b60f9c3188db71b5a361c167837904de03a49c6873b0e861f443d683b3302a11446de8dc9011647241638d348387)) (q (ReplayFast.packedGroup 6 0x179400496130c661acc36486cb0d6e1cbc26c850d0a1208dc6bb8093307a0424a1f803f01c634f200fc6c9060e3652008c5c308964b34004400b999e33343658cd122da170c59d4009802200240058611004a007c0228cc11aca3544c26924524821cec365938d00ee34ec01b803b2b8204bc6794045803e0094005861100220024384806f0472570414a9177003a083c022984d0112357415e98450f1e49043d4873b05c60d8c03f4089b09a1c2411c9177041e007414a95c11416184438586cb0d2e02241b180a700ee00ec0978cf119fe23ec3108cf8814f1cec3a192410f5a611417182bb1a9d02263648709047245dc107801d2b82184403f873b24826114185800080ff1b2c03b803b025e58ca022c0250e1201bc11c9177041e0acc00f8a0b001618440088009199a32fc34b984519a61e5431087d90111007e012800b0022002402a801f3092570430886c90d96018cc26827504d235746b180011a9e19241858cf102be056c0a88d5f1a46340c1f083d506d64aa46ab8d591aaa3584224831103a258d2012c01100121b24012823904324a8c14a823d00be016c022807f1b0233046a88cdd1af633ccc26826d272210646c38e791afa057c1ea8d8280ff01140128219047a017c11c82952546002c00880090d921a9c03f827504d2357466c8d571ac64e4420c8e790c42356203fc009004a4a8c3538045043208f402f8239052a002c00886c9199a32fc6598cc704da029a022c0252546002410c823d00be016c01b8239052a002c00886c914160114353807f199a32cc6638697014f4e4420c8cd31cf21884664407f80fe357467282bd00ee12cc3a187ad2ae901fe308869700fe36b46ab88fb0c42369203fc61104fa1cec39e87d10e920c449c88ce90c423382022cd81198233746bd80d304f9009600586110022002435a86b30d921b2c3848055141601bc6c08cc11a76354401e8211008a18c40128d87052a0adc154843d04660efc39d86410c0e490451e8a651af6094402c83c901760eac6c184110a2e5422022c06f1a7600446a88cc10012613402a8045052a4e3439e878528d101be00880551416002c30880090e1201bc03f8ccd197e1a5cc238cd30f2a011431087d9056e022666498150622618a03fc00b00220154505806f0c220024384984d00fe357434b8d63008a188415b8d59271a1cec3e892c10622356c2148d5680ff002c0088055141601bc01e861111ae611a037c6110022002465e8d371a8e23ec34b8d430c42353202ac05500de32f41348d3680df09bc7344055998234ec1328d50808b002c30886c9008a18cc0088009141601546608d3b1aa261341298a710daa3ee202ac6330c22015465e8d3711f618846a1405581e21b243658a7100d611c41ad9605057e112c0e881fd197e00f410a4045802200246668d5d1b02351cc26826900a9009600586110022002435a86b30c6225fc5058025008a1a5c6668d5d1a8e613402ac2c1308d01163648a0b037e1c2c3848d3b14e20bbc3208665087201541e48d82804b0044005897f0c2200243658cd31b0e370c6b18d4d05326134c23806b0f1e11c41ad9605089607da005c01100121b2432c888f19a6361c6e18d63309a0af4134800b0cca36f40128d4d271a1d0c77687ad06c60a7c171402584724a8c14a8ce9206a4a544c4400b8d92223c32c8dc31b0e09a4022822b0472255c3648659111e35d401286b50d721b2c384806b00165bec16893cb10be210c3d8927303b5011601286c90e123534158823314e200540df40118d921c2412180110cb2223c1308cd31b0e00940228d4d056209bc53889ef0da227b2022c709042e0c5a012c29504720a6a008c011008a00443178025003e002436481bf0472184436586231b8636dc14c8d4d089201ac31f826f007a11c4208944512c65422012c011004a01163118cd2804b004401286231b6d009600f80110c22002438486231b860fcc13d82b71a9a10a401e80e3004a36f201ac6c9060e3642012d2d72581007e11b8d76802308dc6bb86330c220024008801f0d2e18bc6d883f304f609d4c2686c90e12351c01e93af1b7210a467282b70542266c538401f802209d450540118012333434b8709141609c418c8cbc801300440228633001200941fa80351982333c65e801f04e2015201ac009008a18cc01283f5002200d46c18d3b1af609cc30380558d921b2c4478a7314a60f0c52f403580120114319802507ea004402586c90d9603a413a80770e76490401a8055111e18441e18a4f090601bc5398a3d14960e546a098471aad01be364863f0606062202ac02500122b4402a40618d6a1b2c384806b1865017631a8782806b00440048d49006a36ec33283b71ae100d600880091a9201140128da90c0e012c074827500ee1cf43dd863307ea115401086b50e120fec2e6837b19ce0e7407b8411092e364c01a80d5257500d6010870b01b600d42f381f9264100d635c91c91b9642bc1b996ac804b002400883c7006a0b3c012806100ba36ea030cd831a921c24214842100c20adc67391e9011101760048025199e360c0088d49007a0f1c6d98045262e184402a4025808a0f1c01a82cf00420094037807f00ba029c0738d2523920d0c6c2405d8e12004402e92c50562011431983c70012257407b86cb00fe4ba40378025006a) (q (ReplayFast.packedGroup 6 0xafc10e406981d2018c6d28db71b364e9c0e882bf0e7e513c04681b48023002400586b70d6601a42848011014e01a40058009090a00d403186950d9637146c18d9f1b6603a415f81d108a206dc39d86a307ea371c9748275195201dc10e807b1abe00ec2728d312f864b9c67540a780d2002c00480a707221a8c1fa40a78d6e1acc03485090d960024005848f0d92029c3978da907ba371a053c00b00121204249803500424c1c11880b100d2002400586b70d6614240084069806a002c00483c700d2029c0568d0b02b236a2056c3330d661adc28683d1090a123c36486cb015a371c6e48d1705ea04dc26e8395188201ac1ad8c42815b0b4435986b70a1a1204242848f09261c2c01082312c5207742ae8511015a36146828d831a4a34646bf84dd0b8a3182056c6b70d66143413a80ad0163344c0aa8d30815b1b2c24786c9149d029e35986b700d2143400583d10012123c01a86c90d9602b46bc8d9f014e368a056c6b30d6e01a4286800900160f1c24780350d921b2c056983f1af6029c6d440ad801600d41e88069015a371c0ac8d16815b0024005803507a201a405686b30d6e1434242848f0d921b2c0588d051b06137417a8137072a011c62040b1806a00fc004800b07a201a405681d10d661c8435b850d090a123c34a870b0d9603a413a82bf289e080414a844f0cea04f4a0d8d450ab6181c64540ad8d661adc28686cb091e1b246c28dc51b92029e13a8a4e80d3002400583d1078e123c24980350d2a02240348d851b5637246d080e904ea0afc9d387430f5a0ba443283632cee34ca044d47f260d01a60048695001600d4249848f07a202241e384810d661c840348d991af234a46d180e904ea4e9c0ea91af00421d0c10594950f5a0d8c15c82e880d3002434a800b006a01a4249848f07a2022409a81d1014e00fc0568d831b8e03a413a82bf2492023410040ad8012002c1e8848f092601a401a86950e161ae436486cb015a34d46c381d5235e02e41b8820b295e53c46ba860106c650d44388d62815b00d401f800900161214247849300d21ae436486cb004202b469281d5017250d41b8831b041653c46b28d510c022e3c136828d264902b601f81d10d2a03a413a82bf274e08043a1881b0cea1b2436583712d021624626864e814f0f1c35c86c90d9660fc6bd8da91a5600840ea80b9286a082c1b894f11ad2355c1b1860110e102261e883c7011205846d4408982c2360c6e3827500424e9c98387433022367a034c035001600240348d950112349c05381611b25029e2498d7700c61a541f383cf1b2e3634010827508a24c1c03d8d888113002400580690112075407e848f04150226247837501fa0dbc0f0870b0d960814a57848c80d31acc35b808900d21432044c00b00120044004800b0d921b2c7508d92806b002c00486b30d6e00d40448ccf0a1a0042044c00b00121b243658ea1006a01a600583cf2b0900d66688cc10016002436486cb006a333c75084d909f23324034845109260f9c1ed8cd3198e00849a893070fb2331415f81d1037203b465d81d50f5d00d666080090d921b2c384801109b219fc65a81092e6a50fc65982b7197a0a842478ac880231b24365848f0e5d002ec24801100160024b0980350d9202241ea92768113136435986b70a120f8411b8d8d1b1635dc1bc803f187609bc1348d3d12a2000203fcd5504d235e2037c1d103ee06d415f8d508023002c364927700de6134031800900221a5438586c90d9614fc2e085e92a76341c6828d111a2a0c2c225836b08ea34243f582bf043501be00496130022002c34a86c90d9633046668cd1196e333c00f844b07aa3324034853f2856170465c929908ea072c66287eb057e06da012c0090d2a3604660837f1afd004609a80092c261acc35b8fab00120044115802500de1b245a8406f969649cc022c67516990096004961300220cc40198239052a254400586330d2a1b2436580251b8233446c28db51ac20af4224826911f625140228615140e3aac52c40458d9601ac36986f110c220bcb028a5b1cf629d2012c065039e1394012403388c64ce2012c0090d2a36c46be8cc91ab2007c22582bd04d206c2008c00b00121c24b0986c90d96004401280550c460984c3082b1006629c403584710e7213946be826f199100ce6a584e51a8500964ab96130c66009450386cb00d64c243788867107200cc52a8a5b0be21ce427286168067584c31986cb00d600949848709140e1c2c74b804523d2396c01985e9025a193419e96328067584c31986cb00d64c2437888610ff21c2438586c90066437c8ea82b10722199497d40458d9601ac36480450066437c0688a4712c62932022d6130e161b2433c85e903fe0f541859524804b194cb0940118012584c3298a010012584c032800b0e12015413098610562484c1f086d7197a351c6a58d3b1a72350c6a0984d039e112ca1d92592689002e28a86b30d6e002c09a850d0d961c2c2f286c90e5d002e008800b003f61340788cc080231c2c28a85e50012344400895bd19f5004608486cb2f861c2c36486cb0e1250fcb9a8d911a8e5da415b830b0c7e29c2005c5150012584c365801119a2002c65b844b0b86007c65a81092f8604b4b9a8cc7031e07cc659401f8cfe12ec26d8cc707963322008c01f00221fbc39f870b0a2a) (ReplayFast.packedGroup 6 0x1ae4332804105a20794ab840418082002c232857b0d925ee4c25837306060ad2020c0250116002c232859d008203140258059a3f60baa025c3730525010600580250b3a025400440258116002c3848465003e1ad435c86cb007a39dc2da92f51baa381c33280d5004a02bc175964911790096004870b0d92066c1b9937f0349007e005800903be007c2ab80410016007c0048025091e012a012c01f004a10a4005801100120fc4298804b8cee5692012c00b003e155c22e80090e161c240258025056e049419895c1081e398cbb5404b8016007c2ab81df0012010633b8dd4804b002c00f80870022002435986b7004a143c468803d2b4a19ec4ac403d8cee0022012c00b003e1b2436585312b4a01ac54b86cb0a62007c1fd800b0af605a42ab80092b4a1c440a38549102220c4364806b00221ad43598033259e2dd4b3e8b6e803f002c0ef8033002215ec020806900b218cc01e806700aa012c044984d07e2005c03b87450fea009414a809b00e203fc04f84d9179e007c6a1409f8016176c36486cb0a7d026e020803d002202241f8800b08ca0b2c0ef930304760b5c164408980120104351805880cf00240208059007a002c0ef86a32b8208e495180110016002438586b50d921adc1f8801701fe176c33b82572cae062c0fd835d061600d46c4403d808201641ee870b0d961c24033803c80b3021c00580090e121a9424982cb021900f600480690c6600cc02a8011001615ec34a80591afa35646a182bd007a492414a801e80b300241ee86770016077c020801705961194034984d07c21c2c35b8089260601642f6926f0b52027c04d8288811300cc02a800b00e2029c1be8088814f00e401e8cd68113113403b8bcf0e7613643e38e770a821002038c03300aa002434a8d7f1ab6351467182bd007a0a84924405980120f7433b800b03be010400b83e100660154034870b0d96016494483ab0bda0ddcb1f965709b215040448db900e23512044c44d28e223aa034c00b03be021c00880090d2a1c2c3658cc9199611341be87af01ba124cb098ccd2fa6104420a84131966331c02c928907c20eac2f6846d034e04c2033c331254610fcc2f40418d6a1c243334033801219dc0048033091e124c00584570af61c2c16780b1180a07641b98145056900fe004848f0016115c35c86c90d9643ccbdc834506e600d41798ea11b3d00d636482a480670024b0986532565007e36486cb00650046005857b00121b243658709002200d43198653003e25441308cbd056200ce538806b014d007e008803f003e0dcc9b4401f802200d41ea8ccf07a2333401f8cbb0b921c2c2f68cc1197e0af4033801f0066331c00586b90e3e0b440f280692b6632dc8f081c10082332ca77806f8cca55c201fc03f00224da41b58cc280d3002401a86530016140c92387aa807f0044364987b26d100d6008800b08c2002438586c90d961c243528cd32622124c1e780350162333c65b8cc530da32fc13682f9142900ce00483c70796584a008c06900660f3c1e383d1011201bc0348033079e0f1c1e88089002205646824011807e1c2c0058461001200cc249848f07a202c40748011015a01da058c71f05a20672008c275002102b63a1806900660f3c1e383d1011261b43d680090926002c34a80b11ac635540108865015a348a058c7ad01d2002434a82bd05d20d8c0ac93211a0d02b60ec87ae811b0c0c6c440898012124c00586951b52360c6e393a701d2008413a874323261eb46cf82bf10ca0ba4698836326bd00ce00486952c260f541e580331b5236fc01f80891a92484c1bf80ad1b7502266c180092c26194c34a82392b7e0a54a738d5e8067022401984d90cfe0024b0983cb07aa01a400586cb011a08e4ae080e52af602c402d84ea8163022c1de80a9013a321c2d687ae811b022404680ad80121c24b098633001615ec36486770cca0ac453880a7ac0a11c2046c06902b23402044c03309b20024b0983cb07aa01a4046867f309a1b2c04487ef0e7e02b403b80e50c920152046c0092c26194c38486b525a10226004984d0d2a022411c8295015a029c04680090d2a36049128d7e814f002434a80a6815b00fc037402580121a5401280a79af6539c6ab4025b09a002434a8025011b539c6ad92251ab90226025806f011a0222037c1591a1500ce004961307960f54329984d00d21b24365803330c2506c198804b00aa01dc3a287f500de293cc26804b00aa01dc3a287f500de002434a85c1011202340678da6811b613402a80770e8a1fd40048695004a48946ae8d47053e539a044c1591a1d01be00486951b5236fc9128dba80d3002c00481e30a0600d4b099247006500d6005850303c6002438586b70926123c140984a802309a41378d6330aa3532005c0350016002434a86c90d96124c00883e7079e0f6c0348d851b56372407493a704ea1d0c3d6806f2b0a3a82037cd850112368415f886505d234cc1b1926480d30f9c1ed83cf0a2a121424784930d2a1b243658ea109b2561409a808900d235ec6be8d7906f211440e883b10fa649643b9806f01ce0a3469291af01722e3c0c781a31aca33cc68c8313020a05ba037c1d100c661f403796191ac901a603180e900d211440468dad1b464d440e882bf055d02362288275011a36649a892d7274d023622880e903a2)))) (q (q (ReplayFast.packedGroup 6 0x2fac63d897113b9024e76a845f02fd012e00a86850cea002c3e080170dde0bd401088670e663b540238c8b28da05fc323845e80171a1400a86750cda011c005807700965dbc049946d2146217c3d8801516e219b403b8015014e16145f08bb3201e2c12053c0151695024e00a976f008e029c05480ad01261bcc4348829017202ec19d8ba1207e2eaa05dc01517aa40fc5ed40b997ce0cec5dc4093808e191c50f833b012502b600a91c72ace191c63b40a9802a29a45f09566814f00546538c3718f6325423580c0809719b4053800b00ee18fc34280150cea17ec37684ab0786012c7638633015215ecb028ca7177630dc64a846b0daa14a48ed40a98bf61bb4255804b07863a8c289400b814e005476a85fb0026041c058800b0dda0f0cb8786330d0e1a2405491832c0a0ccc2bd858117c214c4bfc850b25c60dca054c0150d0a2dc2005c685002a19d4023976f0016329c5f58c7b21460ca44ee8025015a147464a400b802619d405c80bb0152163400580932c09002e308833b0652002cab340bb802602e400a86750d0a011c0128c8b017631dc5ed864730b102ee012801301720054bb78675092a024c5828dcd0de502e600a976f0cea011c5c38bb921460ca46e689bd004a2eca058c68904b102be37782ef037d02b6434882910be45ec00a8c8b0cea554464a8c372b92329a054c01521862742053c0152d59027e291920910d220a4430880f0ff2264a023ca07002b048c00a8025008d023e29182a2802b0054047409b80de004a04ac55b0025023e02396730ae21bbc047409394621904517408f80da06fa046c121298a146cb3a408b84fe014a044c179051609fc0b540878ce201ba042c085105501fe29a800480f700ec0094007800e0a1a014c007005101d6003807480ef001cb464071800e5f5a037c0072a4d01b6003940080d3001c30e4067800e1562031c0072f59018600397a680bf001c4414059800e53e202ac0070705012e00386c680832c145d99203192900fe003896e807b19cc01a403b800e47f201ac0070e1d00ce2b48012804348245e54013804200d4ba880330a6a00146068c09019624fc0098b910db600ec14a803d015200fc6058635011e0e44a9f84671d320ceca2e8bc8807f00ec009803d0152008401a86550bf60344b878183113100f601080350a6a00140199751181a302401e8643147500f601080350a6a00140199751181a302401e8c0717e611ac065803b004e2c4c1ca85b9181619545c886db0bf65c3c3448e9911320cecacd8bc8807b004c012803b804200d429a80052d3d00d6010803b0a7a001401a403b800e2d5c06587110042004c01a80050a2a14ec5a3838f288e2ce43e28aed027e126c273896f100a588c5944035962e00ce5ab8aed00662d6c501817316be092cb2540339406001cb4e8671002600cc31c93832f5a2ce4594839508dd00ce5ac802106121942012c0072f5100865ab800716ba0084009916f008d00865ab8021000e2d7433680132f4e011a010c187037d007e00389c92ac5005e0039188802726b41968b1700262d740b98b5f000a14ec29e853516720d5c09c8b46802726b41968b57002a2c5a008c603005e0a4417880f5049e5982005c12313ae2654323867513b1002600386730e1e15bc5b04007846e00246bb80070016365c00883e907ae584c6c886971b2e35dc00486b50d661b244478a0b0c6209c4ad58d3c8023364c0058d9700121acc36486cb0d6e1cbc26c809329960424287926b07a6584c009400b80121acc36486cb0d6e0f641f68d930e5e136428780930212532a003c0111b2200240038d9707b20fb41f28d8d1b26362cac9923919bd001e6bb80111b2203c400585c100121b2434b800707ae0f8c6c68d8b08920ebc23a80010fde56ac92c8d3d0622181c30880611949001e6bb80111b221a5c010800b00121c2c2f685e501f2001c167800104d6282a008c00b00121ad435986c907d60f4c6cb82c300120fac6cb802107be362c1f48d931aee56ac1678d3d230a09c4303829d0d921b2ca95400b891e0024b0983ed2c26002438585ed25a6179407c8465002e359c0088d8d00160004329847680230f64004400b801203e46bb8d9101e21a542e0844908ea1fcc3d6931f05ca34f2004c70b0d921b2c004800b0022009426c803303ca007c24785310b3e0fc416888a312b2516c0968284803f002c01981e5003e1c2c35c84650e3e0b4403792f0806700d4364808d006a35e40198d55057a3314074807f00121a54365836305d21ea439f8255271a00ec69f864919ed00d601e8009004a00443658035091e14c414e83f1114600fc11c833130be017c27580a10f5d00fe0198055007e1ae400f831d142100fe364987a806b1ae400f831d0d9261ec01a4025801219dc01f801f00161c2c35b80250ac2010438f81e51ba90106020802500121b241b980330d2a613c9b4830b00c636446bb8d890002349c223826900f5010638586b7003e00942b0800b0012119400891b325ea176c34183f111460162012c00b0012119400f803300221b24365808b004a0104341871f0b6201b406d80dd00964c0c397853f1b7e333c6af8d831b66367c6738d1d04d20af422481c91505012e00480410016022c23280250b621a0c06d806d00221b2436580ff0852375a020c01f0016) (q (ReplayFast.packedGroup 6 0x200bc00d002e223c32c80b0802f088c00b870d005a1a24343805d06e9005e01a801706ea07ec01493852b3100a60068029034248a407a91f70cba02d2014c00d005100b60168787015501760fa8eea8097003404f40278096452a009c0270046004a02dcf0522420a848604053a00a053c840404ba29e150c82840498a760012023c047143a2ef43218bb6808f011c31e86391771011e5058635143501060ec957e8027157c009403b8ac6004a013c17d0025008e2b5801280431594009401783ea11a2004c0090b360034029400980820024009800d014a00941ab801700de017c34a8021109250843f040218b0245ec7a1830f0e31005e006800900260104052801706ae1f0404080488013002401d806e80130034052802506ae11ac20880410d2a002401080490146008c0458525004e15ec8bf83fb08361fa442994210d31009eae4882310421fe481d40238a2e3d42010c0270116147c7a8401f8042021c006c28b003e166c0068023022223d418f866102ea16ac04e8f2c803f0a2c049869500ba0444059804b0082007c02d804704564c5202dc695015e186c2a3404785161a54049805d022202cc020804b0db6011c00985fb0d0e095c1fd805b10ee1c4c38a857b0b021634199835701160c7c00b86ed2a5e58ec288851280bb024c02380130d2a19b41458295011e002402e8363004a5e94059959b06ae020c020822b0b0202bc82f822680bb1a543368067105e017403083fb011237fa033c06b10960024ba5801e80bb024c0238013105e203c03080412d820174045406180121a14042980d015d016e417805b00821a1405795d50011016e4078093008e004cb60808b00b601760138049278258ac0b483570ae24f8a02dc80f0fca024c023801305160444010805b06ae4f740b4819927ca0c7c14193c90d860d2c037927b2862036a02dc80f0126011c00996c101161f94336828b1fca005c024806f26f6016c2bd841d08ce14c44e785ea808f19b445c8077008d016e9e0962b03320d5c0128020808f566c023866d044a4d8402d404784561a540048685015e0174aea882f1096018411f80b300de1f8434d807505c2011a030c28b0d8645f4112811080b7016c336869501560a2c12b840d30be5b3c9768099175a03dc4cf93bd00ce187c31583f280b708ac00486c30bf64f2c05783331e96010202bd23907c60fa41cf4053815a0034054402380460034aa4811080470a2c9e786770046014c19980410cea02bc004822b001a17c405183570c1a0444416822522f61c5c009402380c6008a029c67100c2008e088800d817a01b40119341060e0032011c0a100a602fc153805700b602f408c8022817f52943d740bd80a60a2c05240878652017a02bc053054e470a029c0a100da529433892ed262a015c05e96cf010e014a05ec0570856570422040a18cee028405e86712f4a02fc03694a51392489a05ec0c5018619dc145836130f502ee07983a0814319c4c1d9431014204cc1d391c2801300245b740b9801209e2058c009022d02be0048b74815b0024be040a98012183a053c00928f10296004869c81470024c28409f80125a8a049c0091215023e0048904811700245a840758012304a037c009166501ae0048b2080bf0024586404b80122bda024c0091685011e0048a6c808300245be402980122a5a010c009136d007e0048a0c802b0c1c111400bab1a004a004c00b005219b4010801f002a0334004803f00de18fc08d80530146016c1cc980a801300241734015802a007cb564009801600a401280210012011c32396fb10ce1ccc02080490fc20d5a024c0151659010600580630053007c00a97328043065c00f8b9500164844035401f8016007c010803f015d007e010800b003e017c177401f803e0086145866d00160894acd94cd0115007e00a973e80170054005816516e1002e388802123d252240058009008e00545b58af1021e21ac583945d003e2eb4b3640218016002402380150f8201ac0108b6b11f22bc45b888b910d62c1a010c00b002600544d887c100d62cf400b8b71013e0d5a008c01115ba0b8455a401185b60b7460d40098022002437780210c7e19d40df4021801208e2008c03f0012002e00a94ec801300543778ed50d0a002c00480110f8222e4010816705ea322c39c8b70804317ec342800b0d12004412b959b072e570436286bf05e2398c03a8e2d021d0046005828b262a17ec19889eb0516095c336917701ea154401a400980160a2c2fd825724f619b437680092a5e00a2004c06300163b5445c80130bf60054342801101625c3c3198b712c0a1604004400b8d0a0054023800b0f82005c010804100962fac5dd8c9518ae527c291886110d2203c41480490b96119c0498013011e515c0b689dc81273b54052817e8093203c3fc8523082200542bd8961002615fc047928f279a2774024816d0bf1012e00a8021008e0104323800b002e1a1493e885f22f6012c52b96052ee215ec009840922f1012e02380410c8e0d6a020c0150016005c3e086750d0a329c64880b918a6148c5e840218016005c00a87c10d0a19d437782f50042217c8bd804b0082329c05c920c80830054342800b0f82005c37782f5004221a4414804b10be45ec02085cb08ce219c3998861101e011c3238093002615141fd82412c0a) (ReplayFast.packedGroup 6 0xd5c235806b00561b8c006868525665eec00c866d008a012424d86af0af615f43458f33013604b402b80bb09960182015c00902521a1433b835700922ba40238af48053002433b80450092001428a8b411616126c7ff82ed048d0036004804502520d5c001806d001a19dc371809718ce015424d802915ea04fc015804d07223ffc34287f725660bf44018fb50b8e47aa026ca0b152a08e45b68ea5072a3f32015c009001a1b8c33b8029141601b46338003012e04a4002806b0056510c342825f047240da015c009001a0014001809700da1b8c63386770052011457a813f00be04a41ab8049005648e41f1804d1d6e1334011402b80120014001809700da1b8c633806b005500a6004806d001a1b8c6338003012e04a41ab800508d600a4035c63307da0f9c0354029801200340948357008a015411c86770006001401483e928861a1412f897f140e01869178a0880530024006812906ae11ac02286e300aa018411c806d18ce00ac91c86852566011c09f954120223f447f083950051011e33b8af1008e0b52015c00900c21b8c0368c670006025c02483f300565924342989680c3002403686e318ce000c04b8049000a0f8c1ed92e92b0600aa02ac00d0027012402a8b3c801b0024022812906ae0124002851500c200345448b4516821614ae488270e6627fc773864316790036004804509360034094806106ae001428a806708d601bc1ca96650ffa1fe41fd88232b9215ec2c2857d00265baa037cb7115e2161435740678012011424d812906ae001428a8b7b16da2bd42c291ef2cc90036030806f000f0024022849b02520d5c0338007137200344da406180920184b4980718012015c022812906ae001428a9665000e1fe4b9289b880cf0024022812906ae012457480071341018600486690cea0114094835700da001428a80492cfe026c780857d0942018409f8ae915e211cc4fb8a3715e501860048239008a001428a8fd5101211c202fc00902520d5c024812d0ef2138c4da40598012195c022812906ae001428a87bf08ce3d4202ac009009201140948357000601b400286770dc6025c03a8c6716822ba437e846b13fe04fc321902707d23e8470a8649069101160368055008a0024024806d166e000c5938055169628040948357000a14542f886390ffe13a4334812100b10156024806d166e000c5938055072a2d2a02ac00902520d5c0368003164e2d3c2358049166e001428a8067140201541f483db2dc2052c5a5864327e239f480a882302aa238a02ac00900da0014094835700062c9c235806700be280488486e5009201dc1f183c91d8e0154974807116960b4c0a48643016e018203bc00900da0014094835700062c9c23580671402457c3218b4a80cf002428a83e107ce457202fc00900da2d34500863d02520d5c0018b2708d6001411492b321fa0f6c87c4059813626aa001c0091252000c02bc00902520d5c036804916962cf44d881ed011a2bc2019c67725660bf400040038012583c001400783da04e40468af880070024036804902520d5c0018b4f168226d40f6808d15e9000e0048049025a04a41ab806d000a1454003805700b2190c02f81ed02423d047c6832f193647141ea83e107ce3e147c18f8700ce2a2c9d98e09000600cc98185f7190a2d4a033c12103da531440092050ede13940b1405f801244244d992b302f6268202cc98f001204a41ab81ed00da280404689f680af0024094835700da015c500898f13ee07b404640578012001437e812906ae0124096841100da1454321805f1356268424d813f00b215ec03c91eb1e4e2014403811f0d8220942e781e71f4248e402b8ec307f6192c26680e11f610166004806d1356268409f80050dfa0124096812906ae019c0f38059205a3e842e383e9204d0166004806d1356001437e86fb02520d5c0a4814b297a5cbc73895c101aa26e402c858518b5019e00480050dfa1bec03680670292052cb978e712a76570406a805911bd019e004806d1356268409f80050dfa04a41ab851500920934816807d0b0a010c4dc405f8012190c00286fd009204b4094851503da04840338f4d00e648e464b83d707d2074c19784c300063e7c7d38e3b2765001e02489ff0c860024024806d166e26a403a8ae9027e27fc00286fb0dfa04a41ab81ed025a14540038b4518ce3c9c12691c5190a01f4021805f2afe01ea003c009009201b459b89a900ea2ba409f89ff000a1bf437d812906ae07b428a8585282201bc82f95ed06662cfc2fd9463000e40b203ac0090092442459f8ae902e227fa037c0492d2501b603f800880d7002488395ff0dfa3a1c0aa9026804f221c013406780121704024812d000a1bf43218dfb00c207b47a6807f193654ec44c80ea80c3002400286fd1ec9017e024877930ce0b7411c987321750126024800880bb002400086110d2a195c077805d28360f241e783d7227244d413b913a80bb4504135911a807b2d345d48c6f18e6557c52e401f97360b845e040179cce42f4137911a802b0354905400d8b0a1d7a004c0170012003401e8577003d003600680971f1d0036006830d01590036006805f002a027a006c00d00bd012e336814c807f2d342c696c2805b3c1482881951f0d005e00b80a88053099c5034017814e012c01f8307002e19d405784b90172))) (q (ReplayFast.packedGroup 6 0x4c0078011002a0d5c00289f7000614540f885cf104245ecae9801c800b000c0298005002e05c459f40178006014c5744005800600a40028b4d02e22baa002c00f002a0d5c002849b2a3641f2002c00f0022001400a8357000600a483e88230ff23ffca4c832b072204745408e0f2a6e01b401580192a7e00cc2358ae6802b003c1ab857b000600a40028011002a005c00eca0f0cee023450583e7003211ac013806313f9005e00b80138126004a00bc01d03e2005c5bb817b064a12e45874017a5660194019800106660b8400b802c803b07c457c806500662bc419982e1002f0da4ba540158b0a01245a68a0115d6092419c80170001001600183ed0046007412e8051001e0014010800307d20f8c030803900ae00547a28a0b00c20064007808920e2007c78d8f8b1431008e010800323560fb406280c7011a1a4a002c0210006013c1f691ab018a031c002402180060fa41f69300803f0d5c0a781f11f96012a008c00300a6004200bd2612b7e005a008c007001e000c020812d0022007c7a0808b00f618e47c683ed0441007e0088c8f02e20eea009d2b30001004609680410c9a01c47a0400f80b6000a004d08907760ce404b8121008d000e00780590472000c1f58013004e01fc25c89788007004c00780230012000c0108025003e0042012c00f0472017c36b8091216500860078026803f15ec2c680208007006400f800f0012000c013800f002301dc007823900fa003c011905f002242cc1178a92803f003c02f80d908c60f1491180271e8a0f644bc4003801e08e402f80030b86316485f801f2165003e02f800f004a035c0a5402580be003c004801300d6052c06a8692801f003c0358025010e019c02280350b2a4d6c0218629034200f41904025801e0024009806b004a02242ca4025804a00dc35f93cb010100f635f8036801f48e4007805123560024009806b175900d60eb81e10b29008e009806b16ee01ac5078023059e097c0358a0f004700041248af8803f136c04840038006004e02a8036800700240358003002a454a001c003169a01ac35583568007007c8aa8e29000201ac8918013141e0924001401380d6448c0098095007a008c01a403d809206142c083390079008e024802305f502562c28356802715ec035870d0cda196c01b801301221af42c68094803f18cc02c4015802a4ffa001c003003d025e00189a48023000c0084093800608d2004d699001102460018a38811f1944004408d80065d6c004408b800607aa044c0031901021e0018be4810b000c19a40838006278a040c0032bc101fe0018b9480fb000cb9f407b800607ba03bc0032dd901d6a5e800880e7000c552407180062642037c003138d01b6001935e80d7468c004406780065e5a032d5f70011018644e800880bf51ec004405b8a7a002202cd1a50011015e373800880ab1b9400440538a760022026c6570011012e0018a3e8093000c58a404780062c4a022c00306b1010e00182028083000c10340398e02002201bc703001100b69db8af08057000c5e340298a6a0022010c0210bc9009e00196f0803300640148e6e803300ac8408019229a055c0ae90052b723e1a00cc009003248e401583e30a760fb429a889d005a014c7c3804f2996592409691ab0216524406383672c7e009c005402d8012000c29a8019247200ac84092fd285606cc016835703e22692015c009000603e491c928b24424b7c8d583b91f0e4014860801d006e450c0a98103229a14f41f683d7040e5f74a419151228e096408c8379000244ec7458267041100a6001800900e601048408019040e5f740c780431e0a00a401c86950ca2097c000912100563c1489082bd24a20a5411c805a8053000c0398041210200640218f052fba448401580288087000c10381af035a53943954041801201cc0b0815b2bfe45347c3853525b900a60048029200a54ec9828f8702be14d48a6402980060024103803901be01cc09a81590e5645340d090510a6a00a2015c0732d5e09bc44c90c08053000c89081c7040e063ca7f80651432284c50582d905be02443a38771036e16942bf8041229d0066004853d001252e48a680191f0e4b74802815702b239bc9459080803305740af8153210239bc91090048027000c11c8471033e42e2006c0030601001e8848008800b002444e869280070024003800302520d5c0248b25008a001442e8b34800b000c04b8373001201140018049000e2c9424d8ae702520d5c00291eb10161cdc199834d201e2bf2002c009001a0114001800700da2b9c09f867716621b8c633809702520d5c00285150b8e093434b8fb6801b002400180070dc627f409483570cee2cc4573804500922c9424d80050d5e15ec02196cd06662bf480787b70e661a643218b2c800f002403680070dc6319c009400780120034336804502520d5c00c869508d600a424d802b000e2be4122809a805700240228029093604a41ab801908d6001428a85852b92208c3fc975500dd00a6004812906ae006423580450092001428a8f5116890066006804900322d1402c8b408033003400c8b7100b22db200cc009008a003400285152cca1fdc401801900ce016457c401980120034336804502520d5cb8a809b00e1004e0068677009600ac009801900520e545b640198012001400180970252) (q (ReplayFast.packedGroup 3 0x4a6403c805b000e023c33b913f210a01cc116808a8003000c0028029029200bc003808f0296035412d8001001e035c01883c50036032494c8079009a016c33b805d024e0024116800b0afa0212004c0070cee000c02d8005272e04ac03c80292532052c0648149003600c4007802f011e035412d805d01ae0f140268001024e0044a9d92dd00a600240378f40802316142c6808500761994618400f800600a4002814b000e023c0a48031005e035412d801b253219dc5a6805d131a020a003c0030052000c002812b00ea052c06a80d70292044c00380690d25001e002814b01ae03540018075007201543494005800e) (ReplayFast.packedGroup 1 0x68003000a00a40a4953b25ba01e4029805b000e023c33b8001001200fc0058c8f01163d02004c0010006001401481490062006c0a580c92a76)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37936 : (runProg 6 (evenMask 217) (s37936,get4 s37936 0) p37936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h64 h76 h84 h88 h90 h91 h100 h114 h117 h119 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37936 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3715,(R Z7249 u28 28),(R u1 Z3 1)⟩,⟨Z804,(R (R (R Z5079 u26 26) u84 84) u90 90),Z804,Z804⟩,⟨(R Z1897 u53 53),Z5616,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6750,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z3911 u26 26) u90 90),(R Z7448 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1049 u53 53),(R (R (R Z5193 u26 26) u90 90) u91 91),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u100 Z2062 100),Z5814,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u119 Z2859 119),Z6866,(R u119 Z2859 119),(R u119 Z2859 119)⟩⟩,⟨⟨Z387,(R (R Z4303 u26 26) u90 90),Z7628,Z387⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5331 u26 26) u90 90),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2232,Z6178,Z2232,Z2232⟩,⟨(R Z3119 u128 128),(R Z6990 u88 88),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z641,(R Z4691 u114 114),Z641,Z641⟩,⟨(R u65 Z1692 65),(R Z5422 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2404,(R Z6514 u88 88),Z2404,Z2404⟩,⟨Z3470,(R Z7126 u88 88),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3758,Z7279,(R u65 Z24 65)⟩,⟨(R u65 Z851 65),(R (R Z5100 u84 84) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1951,Z5652,Z1951,Z1951⟩,⟨(R u119 Z2645 119),Z6775,(R u119 Z2645 119),(R u119 Z2645 119)⟩⟩,⟨⟨Z289,(R (R Z4132 u84 84) u91 91),(R Z7491 u28 28),Z289⟩,⟨Z1088,(R (R Z5216 u91 91) u114 114),Z1088,Z1088⟩,⟨(R u57 Z2095 57),(R Z5855 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u119 Z2907 119),Z6893,(R u119 Z2907 119),(R u119 Z2907 119)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4352 u91 91),(R (R Z7692 u28 28) u88 88),(R u12 Z453 12)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5350 u26 26) u90 90),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u12 Z2252 12),Z6294,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7048,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z679,(R (R (R Z4937 u26 26) u90 90) u91 91),Z679,Z679⟩,⟨(R u100 Z1739 100),(R (R Z5458 u91 91) u114 114),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2433,Z6590,Z2433,Z2433⟩,⟨Z3528,Z7158,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3795,(R Z7309 u88 88),(R u1 Z40 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5122 u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1975,Z5759,Z1975,Z1975⟩,⟨Z2677,Z6797,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4192 u26 26) u90 90),(R Z7526 u28 28),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),Z5267,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5986 u88 88),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),Z6914,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z509,Z4439,(R Z7739 u28 28),Z509⟩,⟨Z1574,(R (R Z5379 u26 26) u90 90),Z1574,Z1574⟩,⟨Z2295,Z6370,Z2295,Z2295⟩,⟨Z3355,(R Z7072 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z710 7),Z4974,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1796 100),(R Z5507 u91 91),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2454,Z6678,Z2454,Z2454⟩,⟨Z3611,Z7199,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z88,Z3859,Z7409,Z88⟩,⟨(R Z969 u91 91),(R Z5160 u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2021 71),Z5789,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u119 (R u117 Z2757 117) 119),(R Z6835 u88 88),(R u119 (R u117 Z2757 117) 119),(R u119 (R u117 Z2757 117) 119)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4275 u26 26) u90 90),(R Z7586 u88 88),(R u7 Z336 7)⟩,⟨Z1200,Z5311,Z1200,Z1200⟩,⟨Z2198,Z6074,Z2198,Z2198⟩,⟨(R u57 Z3034 57),Z6940,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z564 12),Z4586,Z7819,(R u12 Z564 12)⟩,⟨(R Z1605 u91 91),(R (R (R Z5397 u26 26) u90 90) u114 114),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2346 u125 125),Z6438,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3422,Z7091,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1858 100),(R Z5566 u114 114),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2495,Z6729,Z2495,Z2495⟩,⟨Z3670,Z7222,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R Z7254 u28 28),(R u1 Z12 1)⟩,⟨Z808,(R (R (R Z5083 u26 26) u84 84) u90 90),Z808,Z808⟩,⟨(R u117 Z1905 117),(R Z5626 u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6754 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4059 u26 26) u90 90),Z7459,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1056 117),(R (R Z5198 u26 26) u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2070,Z5820,Z2070,Z2070⟩,⟨(R u119 (R u117 Z2864 117) 119),Z6878,(R u119 (R u117 Z2864 117) 119),(R u119 (R u117 Z2864 117) 119)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4307 u26 26) u90 90),(R Z7641 u88 88),(R u65 Z415 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5335 u26 26) u90 90),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2236,Z6198,Z2236,Z2236⟩,⟨(R u126 Z3204 126),Z7012,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z649,Z4724,Z649,Z649⟩,⟨(R u65 Z1700 65),(R Z5426 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2409,(R Z6534 u28 28),Z2409,Z2409⟩,⟨Z3495,(R Z7133 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3762,Z7287,(R u65 Z28 65)⟩,⟨Z859,(R Z5105 u84 84),Z859,Z859⟩,⟨Z1957,Z5712,Z1957,Z1957⟩,⟨(R u119 Z2652 119),(R Z6783 u28 28),(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨Z293,(R Z4155 u84 84),Z7499,Z293⟩,⟨Z1109,Z5224,Z1109,Z1109⟩,⟨(R u121 Z2119 121),(R Z5862 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2940 57),Z6897,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4366 u91 91),(R Z7712 u88 88),(R (R Z487 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5365 u26 26) u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u12 Z2261 12),Z6314,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3321,Z7054,Z3321,Z3321⟩⟩,⟨⟨Z685,(R (R Z4942 u26 26) u90 90),Z685,Z685⟩,⟨(R u100 Z1753 100),(R Z5474 u91 91),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2438,Z6614,Z2438,Z2438⟩,⟨Z3547,Z7167,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,Z7338,(R u1 Z44 1)⟩,⟨Z926,(R (R Z5142 u84 84) u114 114),Z926,Z926⟩,⟨(R u7 Z1984 7),Z5769,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2689 u36 36),Z6802,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u71 Z324 71),Z4250,Z7546,(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),Z5275,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2171,Z6002,Z2171,Z2171⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6920,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4462,(R Z7751 u28 28),(R (R Z543 u76 76) u91 91)⟩,⟨Z1581,(R (R Z5383 u26 26) u90 90),Z1581,Z1581⟩,⟨(R (R Z2319 u46 46) u61 61),Z6386,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3373,Z7078,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z719 7),Z5011,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1846 100),Z5513,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2472,Z6702,Z2472,Z2472⟩,⟨Z3632,(R Z7204 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3863,Z7417,(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,(R (R Z5172 u84 84) u114 114),Z976,Z976⟩,⟨Z2038,Z5794,Z2038,Z2038⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z6840 u28 28),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4280 u26 26) u90 90),(R Z7591 u28 28),(R u7 Z340 7)⟩,⟨Z1207,(R (R (R Z5317 u26 26) u90 90) u91 91),Z1207,Z1207⟩,⟨Z2213,Z6094,Z2213,Z2213⟩,⟨(R u121 Z3055 121),Z6955,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z599,Z4618,Z7833,Z599⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5402 u26 26) u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2382 126),Z6462,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3430,(R Z7097 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u12 Z769 12),(R Z5064 u84 84),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u100 Z1862 100),(R Z5575 u114 114),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2504 u128 128),Z6734,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3677,(R Z7227 u88 88),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,Z7267,(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R (R Z5088 u84 84) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,Z5635,Z1924,Z1924⟩,⟨Z2613,Z6760,Z2613,Z2613⟩⟩,⟨⟨Z268,Z4114,Z7475,Z268⟩,⟨(R u117 Z1067 117),(R (R (R Z5202 u26 26) u90 90) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u100 Z2074 100),(R Z5840 u114 114),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u119 Z2869 119),Z6885,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4312 u26 26) u90 90),Z7667,(R u65 Z424 65)⟩,⟨(R u30 Z1455 30),(R (R Z5341 u26 26) u90 90),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2240,Z6214,Z2240,Z2240⟩,⟨Z3211,Z7032,Z3211,Z3211⟩⟩,⟨⟨Z653,(R Z4908 u84 84),Z653,Z653⟩,⟨Z1712,(R Z5435 u91 91),Z1712,Z1712⟩,⟨Z2425,(R Z6550 u28 28),Z2425,Z2425⟩,⟨Z3503,Z7146,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,Z7294,(R u65 Z32 65)⟩,⟨(R Z885 u26 26),(R Z5112 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1965,Z5723,Z1965,Z1965⟩,⟨Z2663,Z6788,Z2663,Z2663⟩⟩,⟨⟨Z297,(R Z4170 u84 84),Z7510,Z297⟩,⟨(R (R Z1124 u88 88) u94 94),Z5238,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u121 Z2126 121),Z5872,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6904,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z491 u90 90),Z4391,(R Z7723 u88 88),(R Z491 u90 90)⟩,⟨(R u30 (R Z1521 u26 26) 30),(R (R Z5370 u26 26) u90 90),(R u30 (R Z1521 u26 26) 30),(R u30 (R Z1521 u26 26) 30)⟩,⟨(R u100 Z2273 100),Z6334,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3328,Z7060,Z3328,Z3328⟩⟩,⟨⟨Z696,(R (R (R Z4946 u26 26) u90 90) u114 114),Z696,Z696⟩,⟨(R Z1787 u36 36),(R Z5487 u91 91),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2443,Z6634,Z2443,Z2443⟩,⟨Z3572,Z7186,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R Z7357 u28 28),(R u65 Z64 65)⟩,⟨Z940,(R Z5150 u84 84),Z940,Z940⟩,⟨(R u7 Z1995 7),(R Z5774 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2697,Z6811,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4258 u26 26) u90 90),Z7558,(R u71 Z328 71)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z5283,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2185,Z6018,Z2185,Z2185⟩,⟨(R u57 Z3020 57),Z6927,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z548 12),Z4545,(R Z7761 u28 28),(R u12 Z548 12)⟩,⟨Z1589,(R (R Z5388 u26 26) u90 90),Z1589,Z1589⟩,⟨Z2330,(R Z6406 u88 88),Z2330,Z2330⟩,⟨Z3380,Z7083,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z725 7),(R Z5023 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1850 100),Z5519,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6717,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3642,Z7210,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3875,(R (R Z7434 u28 28) u88 88),(R u71 (R u65 Z127 65) 71)⟩,⟨Z983,(R (R Z5180 u84 84) u114 114),Z983,Z983⟩,⟨(R Z2052 u36 36),Z5800,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z2813 126),(R Z6844 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4286 u26 26) u90 90),(R Z7595 u28 28),(R u7 Z344 7)⟩,⟨(R u121 Z1279 121),(R (R (R (R Z5321 u26 26) u90 90) u91 91) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2220,Z6118,Z2220,Z2220⟩,⟨(R (R Z3092 u58 58) u64 64),Z6967,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z621,Z4646,Z621,Z621⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R (R Z5407 u26 26) u90 90) u114 114),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 Z2390 126),Z6478,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3441,Z7103,Z3441,Z3441⟩⟩,⟨⟨(R u12 Z777 12),(R Z5070 u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u100 Z1866 100),Z5598,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u57 Z2509 57),Z6739,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3692,(R (R Z7238 u28 28) u88 88),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3753,Z7273,(R u65 Z20 65)⟩,⟨(R u65 Z843 65),(R (R Z5095 u84 84) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1937,(R Z5642 u114 114),Z1937,Z1937⟩,⟨(R Z2635 u55 55),Z6765,(R Z2635 u55 55),(R Z2635 u55 55)⟩⟩,⟨⟨Z285,(R (R (R Z4127 u26 26) u84 84) u90 90),Z7484,Z285⟩,⟨Z1079,(R (R Z5207 u26 26) u90 90),Z1079,Z1079⟩,⟨Z2083,Z5850,Z2083,Z2083⟩,⟨(R (R (R Z2899 u54 54) u55 55) u64 64),Z6889,(R (R (R Z2899 u54 54) u55 55) u64 64),(R (R (R Z2899 u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4334 u91 91),Z7683,(R u65 Z431 65)⟩,⟨Z1490,(R (R Z5345 u26 26) u90 90),Z1490,Z1490⟩,⟨Z2245,(R Z6250 u88 88),Z2245,Z2245⟩,⟨(R (R (R Z3235 u55 55) u61 61) u64 64),(R Z7042 u88 88),(R (R (R Z3235 u55 55) u61 61) u64 64),(R (R (R Z3235 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z660 30),(R (R Z4921 u26 26) u90 90),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1732,(R Z5441 u91 91),Z1732,Z1732⟩,⟨Z2429,Z6570,Z2429,Z2429⟩,⟨Z3515,Z7153,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3784,Z7302,(R u1 Z36 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5118 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1971,Z5746,Z1971,Z1971⟩,⟨Z2670,Z6793,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z315 7),(R Z4186 u84 84),(R Z7518 u88 88),(R u7 Z315 7)⟩,⟨Z1129,Z5258,Z1129,Z1129⟩,⟨Z2145,Z5966,Z2145,Z2145⟩,⟨(R u121 Z2953 121),Z6910,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u12 Z497 12),Z4427,(R Z7735 u28 28),(R u12 Z497 12)⟩,⟨Z1560,(R (R Z5374 u26 26) u90 90),Z1560,Z1560⟩,⟨Z2280,Z6354,Z2280,Z2280⟩,⟨Z3341,Z7068,Z3341,Z3341⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4951 u26 26) u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1791,(R (R Z5496 u91 91) u114 114),Z1791,Z1791⟩,⟨Z2450,Z6654,Z2450,Z2450⟩,⟨Z3579,(R Z7192 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3837,Z7403,(R u65 Z68 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5155 u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u119 (R u71 Z2013 71) 119),Z5781,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R (R Z2714 u84 84) u114 114),(R Z6818 u88 88),(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4263 u26 26) u90 90),(R Z7568 u28 28),(R u71 Z332 71)⟩,⟨Z1191,(R Z5301 u114 114),Z1191,Z1191⟩,⟨Z2189,Z6050,Z2189,Z2189⟩,⟨(R u57 Z3030 57),Z6934,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4568 u114 114),Z7778,(R u12 Z555 12)⟩,⟨(R Z1601 u91 91),(R (R Z5392 u26 26) u90 90),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2339,Z6422,Z2339,Z2339⟩,⟨Z3386,Z7087,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z740 71),(R Z5044 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1854 100),Z5549,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2485,(R Z6721 u28 28),Z2485,Z2485⟩,⟨Z3651,(R Z7216 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3883,(R Z7440 u88 88),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z994 u28 28),(R Z5185 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u100 Z2057 100),(R Z5805 u114 114),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u119 (R u117 Z2854 117) 119),Z6857,(R u119 (R u117 Z2854 117) 119),(R u119 (R u117 Z2854 117) 119)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4292 u26 26) u90 90) u114 114),Z7610,(R u71 Z365 71)⟩,⟨Z1358,(R (R (R Z5326 u26 26) u90 90) u91 91),Z1358,Z1358⟩,⟨Z2224,Z6142,Z2224,Z2224⟩,⟨Z3106,Z6980,Z3106,Z3106⟩⟩,⟨⟨Z631,Z4670,Z631,Z631⟩,⟨(R u1 Z1663 1),(R (R Z5415 u26 26) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2396,(R Z6498 u88 88),Z2396,Z2396⟩,⟨Z3447,Z7113,Z3447,Z3447⟩⟩,⟨⟨Z794,(R (R (R Z5074 u26 26) u84 84) u90 90),Z794,Z794⟩,⟨(R u100 Z1870 100),Z5605,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u57 Z2522 57),Z6745,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3708,(R Z7244 u88 88),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R Z7250 u28 28),(R u1 Z4 1)⟩,⟨(R Z805 u76 76),(R (R (R Z5080 u26 26) u84 84) u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u117 Z1900 117),Z5622,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6751,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3915 u91 91),(R Z7449 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1051,(R (R Z5194 u26 26) u90 90),Z1051,Z1051⟩,⟨(R u100 Z2067 100),Z5815,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u119 Z2860 119),Z6869,(R u119 Z2860 119),(R u119 Z2860 119)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4304 u26 26) u90 90),Z7630,(R u1 Z389 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5332 u26 26) u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2233,Z6182,Z2233,Z2233⟩,⟨(R Z3120 u128 128),(R Z6994 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z644,Z4698,Z644,Z644⟩,⟨(R u65 Z1694 65),(R Z5423 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2406,(R Z6518 u88 88),Z2406,Z2406⟩,⟨Z3472,(R Z7129 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3759,Z7280,(R u65 Z25 65)⟩,⟨(R u65 Z853 65),(R (R Z5101 u84 84) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1952,Z5708,Z1952,Z1952⟩,⟨(R u119 Z2646 119),Z6779,(R u119 Z2646 119),(R u119 Z2646 119)⟩⟩,⟨⟨Z290,(R Z4150 u84 84),Z7492,Z290⟩,⟨(R u30 Z1090 30),(R Z5220 u91 91),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u121 Z2112 121),(R Z5856 u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u119 Z2910 119),Z6894,(R u119 Z2910 119),(R u119 Z2910 119)⟩⟩,⟨⟨(R Z465 u26 26),(R Z4358 u91 91),(R (R Z7693 u28 28) u88 88),(R Z465 u26 26)⟩,⟨(R Z1499 u125 125),(R (R Z5351 u26 26) u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2254,Z6298,Z2254,Z2254⟩,⟨Z3317,Z7049,Z3317,Z3317⟩⟩,⟨⟨Z680,(R (R Z4938 u26 26) u90 90),Z680,Z680⟩,⟨(R u100 Z1740 100),(R Z5459 u91 91),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2434,Z6594,Z2434,Z2434⟩,⟨Z3530,Z7159,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,Z7316,(R u1 Z41 1)⟩,⟨Z917,(R Z5126 u84 84),Z917,Z917⟩,⟨Z1976,Z5760,Z1976,Z1976⟩,⟨Z2679,Z6799,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z320 71),Z4215,(R Z7527 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),Z5268,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5990 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),Z6915,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z519,Z4443,(R Z7743 u28 28),Z519⟩,⟨Z1577,(R (R Z5380 u26 26) u90 90),Z1577,Z1577⟩,⟨Z2310,Z6374,Z2310,Z2310⟩,⟨Z3357,Z7074,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z713 7),Z4982,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1799 100),(R Z5508 u91 91),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2459,Z6682,Z2459,Z2459⟩,⟨Z3613,Z7200,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3860,(R Z7412 u88 88),(R u7 (R u1 Z89 1) 7)⟩,⟨Z971,(R Z5162 u84 84),Z971,Z971⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z5790 u114 114),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u119 (R u117 Z2758 117) 119),(R Z6836 u88 88),(R u119 (R u117 Z2758 117) 119),(R u119 (R u117 Z2758 117) 119)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4276 u26 26) u90 90),(R Z7588 u28 28),(R u7 Z337 7)⟩,⟨Z1203,(R (R (R Z5313 u26 26) u90 90) u91 91),Z1203,Z1203⟩,⟨Z2204,Z6078,Z2204,Z2204⟩,⟨(R u121 Z3045 121),Z6941,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4590,Z7823,(R (R u12 Z569 12) u28 28)⟩,⟨Z1606,(R (R Z5398 u26 26) u90 90),Z1606,Z1606⟩,⟨(R Z2347 u125 125),Z6442,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3425,Z7092,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z749 71),(R Z5059 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1859 100),Z5570,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2498,Z6731,Z2498,Z2498⟩,⟨Z3671,Z7223,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3724,(R Z7255 u28 28),(R u1 Z13 1)⟩,⟨(R Z809 u76 76),(R (R (R Z5085 u26 26) u84 84) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u117 Z1911 117),Z5627,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6755,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4060 u26 26) u90 90),Z7464,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1058 117),(R (R Z5199 u26 26) u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2071,(R Z5827 u114 114),Z2071,Z2071⟩,⟨(R u119 (R u117 Z2865 117) 119),Z6879,(R u119 (R u117 Z2865 117) 119),(R u119 (R u117 Z2865 117) 119)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4308 u26 26) u90 90),(R Z7645 u28 28),(R u65 Z418 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5337 u26 26) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2237,Z6202,Z2237,Z2237⟩,⟨(R u126 Z3205 126),Z7016,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z650,Z4727,Z650,Z650⟩,⟨(R u65 Z1701 65),(R Z5429 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2411,(R Z6538 u28 28),Z2411,Z2411⟩,⟨Z3498,(R Z7134 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,Z7288,(R u65 Z29 65)⟩,⟨Z864,(R Z5106 u84 84),Z864,Z864⟩,⟨Z1959,Z5714,Z1959,Z1959⟩,⟨(R u119 Z2656 119),Z6785,(R u119 Z2656 119),(R u119 Z2656 119)⟩⟩,⟨⟨Z294,(R Z4162 u84 84),(R Z7502 u28 28),Z294⟩,⟨Z1112,(R Z5229 u114 114),Z1112,Z1112⟩,⟨(R u121 Z2121 121),Z5866,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2945 57),Z6898,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4367 u91 91),(R Z7714 u88 88),(R Z488 u76 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5366 u26 26) u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2269,Z6318,Z2269,Z2269⟩,⟨Z3322,Z7055,Z3322,Z3322⟩⟩,⟨⟨Z687,(R (R Z4943 u26 26) u90 90),Z687,Z687⟩,⟨(R Z1763 u114 114),(R (R Z5475 u91 91) u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2439,Z6618,Z2439,Z2439⟩,⟨Z3548,Z7168,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,Z7339,(R u1 Z45 1)⟩,⟨Z932,(R Z5146 u84 84),Z932,Z932⟩,⟨(R u7 Z1986 7),Z5771,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2690 u36 36),Z6804,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4254 u26 26) u90 90) u91 91),Z7548,(R u71 Z325 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5278,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2175,Z6006,Z2175,Z2175⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6924,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4466,(R Z7754 u28 28),(R (R Z544 u76 76) u91 91)⟩,⟨Z1582,(R (R (R Z5384 u26 26) u90 90) u114 114),Z1582,Z1582⟩,⟨(R (R Z2320 u46 46) u61 61),Z6390,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3375,Z7079,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z720 7),Z5012,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1847 100),Z5514,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6713,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3633,(R Z7205 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3864,Z7419,(R u71 (R u65 Z115 65) 71)⟩,⟨Z977,(R Z5175 u84 84),Z977,Z977⟩,⟨Z2044,(R Z5796 u114 114),Z2044,Z2044⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6841 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4282 u26 26) u90 90),(R Z7592 u28 28),(R u7 Z341 7)⟩,⟨Z1235,(R (R (R Z5318 u26 26) u90 90) u91 91),Z1235,Z1235⟩,⟨Z2216,Z6102,Z2216,Z2216⟩,⟨(R u121 Z3056 121),Z6957,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z606,Z4623,Z7844,Z606⟩,⟨Z1638,(R (R (R Z5403 u26 26) u90 90) u114 114),Z1638,Z1638⟩,⟨(R u126 Z2384 126),Z6466,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3434,Z7099,Z3434,Z3434⟩⟩,⟨⟨(R u12 Z770 12),(R Z5066 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u100 Z1863 100),(R Z5576 u114 114),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2505 u128 128),Z6735,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3689,Z7231,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3738,Z7268,(R u1 Z17 1)⟩,⟨(R u1 Z817 1),(R (R Z5089 u84 84) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1925,Z5636,Z1925,Z1925⟩,⟨Z2623,Z6761,Z2623,Z2623⟩⟩,⟨⟨Z269,(R Z4122 u84 84),Z7479,Z269⟩,⟨Z1070,(R (R Z5203 u26 26) u90 90),Z1070,Z1070⟩,⟨(R u100 Z2075 100),(R Z5841 u114 114),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u119 Z2876 119),Z6886,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4327 u91 91),Z7669,(R u65 Z427 65)⟩,⟨Z1461,(R (R Z5342 u26 26) u90 90),Z1461,Z1461⟩,⟨Z2241,Z6218,Z2241,Z2241⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),Z7038,(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩⟩,⟨⟨Z654,(R Z4914 u84 84),Z654,Z654⟩,⟨Z1720,(R Z5436 u91 91),Z1720,Z1720⟩,⟨Z2426,(R Z6554 u28 28),Z2426,Z2426⟩,⟨Z3505,Z7147,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,Z7295,(R u65 Z33 65)⟩,⟨Z887,(R Z5114 u84 84),Z887,Z887⟩,⟨Z1966,Z5730,Z1966,Z1966⟩,⟨Z2666,Z6789,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z304 7),(R Z4178 u84 84),(R (R Z7512 u28 28) u88 88),(R u7 Z304 7)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5239,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u121 Z2128 121),Z5954,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2949 121),Z6905,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4411,(R Z7727 u88 88),(R (R Z492 u76 76) u90 90)⟩,⟨Z1553,(R (R Z5371 u26 26) u90 90),Z1553,Z1553⟩,⟨Z2274,Z6338,Z2274,Z2274⟩,⟨Z3335,Z7061,Z3335,Z3335⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4947 u26 26) u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1788 u36 36),(R (R Z5488 u91 91) u114 114),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2446,Z6638,Z2446,Z2446⟩,⟨Z3574,Z7188,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3831,Z7365,(R u65 Z65 65)⟩,⟨Z941,(R (R Z5151 u84 84) u114 114),Z941,Z941⟩,⟨(R u71 Z2007 71),(R Z5776 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u100 Z2698 100),Z6814,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4259 u26 26) u90 90),Z7561,(R u71 Z329 71)⟩,⟨Z1183,Z5293,Z1183,Z1183⟩,⟨Z2186,Z6022,Z2186,Z2186⟩,⟨(R u57 Z3021 57),Z6928,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z550 12),Z4551,(R Z7763 u28 28),(R u12 Z550 12)⟩,⟨Z1594,(R (R Z5389 u26 26) u90 90),Z1594,Z1594⟩,⟨Z2332,(R Z6410 u28 28),Z2332,Z2332⟩,⟨Z3382,(R Z7084 u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z733 71),Z5037,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1851 100),Z5532,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6718,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3644,Z7211,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z141,Z3880,(R Z7436 u88 88),Z141⟩,⟨Z986,(R (R Z5181 u84 84) u114 114),Z986,Z986⟩,⟨(R Z2053 u36 36),Z5801,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 Z2818 126),(R Z6845 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4288 u26 26) u90 90),Z7601,(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5322 u26 26) u90 90) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2221,(R Z6126 u88 88),Z2221,Z2221⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6969,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z625,Z4654,Z625,Z625⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R Z5409 u26 26) u90 90),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨(R u126 Z2391 126),Z6482,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3443,Z7104,Z3443,Z3443⟩⟩,⟨⟨Z782,(R Z5071 u84 84),Z782,Z782⟩,⟨(R u100 Z1867 100),Z5600,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u57 Z2515 57),Z6740,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3694,(R Z7240 u88 88),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3754,Z7274,(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5096 u84 84) u91 91) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5644,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2638 u55 55),Z6766,(R Z2638 u55 55),(R Z2638 u55 55)⟩⟩,⟨⟨Z286,(R (R (R Z4128 u26 26) u84 84) u90 90),Z7486,Z286⟩,⟨(R u30 Z1081 30),(R Z5208 u91 91),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u57 Z2086 57),Z5851,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z2900 u54 54) u55 55) u64 64),(R Z6890 u88 88),(R (R (R Z2900 u54 54) u55 55) u64 64),(R (R (R Z2900 u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z436,(R Z4342 u91 91),(R (R Z7688 u28 28) u88 88),Z436⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5346 u26 26) u90 90) u114 114),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u12 Z2246 12),Z6274,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u119 Z3254 119),(R Z7043 u28 28),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z663,Z4926,Z663,Z663⟩,⟨(R Z1734 u36 36),(R Z5442 u91 91),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2430,Z6574,Z2430,Z2430⟩,⟨Z3517,Z7154,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3786,Z7303,(R u1 Z37 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5119 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1972,Z5754,Z1972,Z1972⟩,⟨Z2671,Z6794,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z316 7),(R Z4187 u84 84),(R Z7520 u88 88),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),Z5260,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,Z5970,Z2151,Z2151⟩,⟨(R u121 Z2955 121),Z6911,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z499 12),Z4431,(R Z7736 u28 28),(R u12 Z499 12)⟩,⟨Z1566,(R (R Z5375 u26 26) u90 90),Z1566,Z1566⟩,⟨(R u100 Z2282 100),(R Z6358 u88 88),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3351,Z7069,Z3351,Z3351⟩⟩,⟨⟨(R Z704 u94 94),(R Z4953 u91 91),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1792 100),(R (R Z5498 u91 91) u114 114),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2451,Z6658,Z2451,Z2451⟩,⟨Z3601,Z7194,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3839,Z7406,(R u65 Z69 65)⟩,⟨(R Z966 u84 84),(R Z5156 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2016 71),Z5782,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u119 (R u117 Z2748 117) 119),Z6825,(R u119 (R u117 Z2748 117) 119),(R u119 (R u117 Z2748 117) 119)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4271 u26 26) u90 90),(R (R Z7578 u28 28) u88 88),(R u71 Z333 71)⟩,⟨Z1193,(R Z5302 u114 114),Z1193,Z1193⟩,⟨Z2194,Z6054,Z2194,Z2194⟩,⟨(R u57 Z3031 57),(R Z6935 u88 88),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u12 Z557 12),Z4570,Z7792,(R u12 Z557 12)⟩,⟨(R Z1602 u91 91),(R (R Z5394 u26 26) u90 90),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2342 u125 125),Z6426,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3388,Z7088,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z742 71),(R Z5045 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1855 100),(R Z5553 u114 114),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2487,Z6723,Z2487,Z2487⟩,⟨Z3661,(R Z7217 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z194,Z3884,(R Z7442 u88 88),Z194⟩,⟨Z1023,(R Z5186 u84 84),Z1023,Z1023⟩,⟨Z2058,(R Z5806 u114 114),Z2058,Z2058⟩,⟨(R u119 (R u117 Z2855 117) 119),Z6858,(R u119 (R u117 Z2855 117) 119),(R u119 (R u117 Z2855 117) 119)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4294 u26 26) u90 90),Z7623,(R u71 Z367 71)⟩,⟨(R Z1363 u28 28),(R (R Z5327 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2225,Z6150,Z2225,Z2225⟩,⟨Z3107,(R (R Z6982 u28 28) u88 88),Z3107,Z3107⟩⟩,⟨⟨Z632,(R Z4674 u114 114),Z632,Z632⟩,⟨(R u1 Z1666 1),(R (R Z5416 u26 26) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2401,(R Z6502 u88 88),Z2401,Z2401⟩,⟨Z3449,Z7114,Z3449,Z3449⟩⟩,⟨⟨Z798,(R (R (R Z5075 u26 26) u84 84) u90 90),Z798,Z798⟩,⟨Z1871,Z5607,Z1871,Z1871⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6746,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3710,(R Z7245 u88 88),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3718,(R Z7252 u28 28),(R u1 Z6 1)⟩,⟨(R Z806 u76 76),(R (R (R Z5081 u26 26) u84 84) u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1902,Z5624,Z1902,Z1902⟩,⟨Z2563,Z6752,Z2563,Z2563⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4057 u26 26) u90 90),(R Z7450 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1053 117),(R (R Z5195 u26 26) u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u100 Z2068 100),(R Z5817 u114 114),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u119 (R u117 Z2862 117) 119),Z6874,(R u119 (R u117 Z2862 117) 119),(R u119 (R u117 Z2862 117) 119)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4305 u26 26) u90 90),(R (R Z7633 u28 28) u88 88),(R u1 Z392 1)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5333 u26 26) u90 90),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2234,(R Z6190 u88 88),Z2234,Z2234⟩,⟨Z3121,(R Z6996 u28 28),Z3121,Z3121⟩⟩,⟨⟨Z646,Z4702,Z646,Z646⟩,⟨(R u65 Z1695 65),(R Z5424 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2407,(R Z6522 u88 88),Z2407,Z2407⟩,⟨Z3489,(R Z7130 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3760,Z7283,(R u65 Z26 65)⟩,⟨(R u65 Z854 65),(R Z5102 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1954,Z5709,Z1954,Z1954⟩,⟨Z2649,Z6780,Z2649,Z2649⟩⟩,⟨⟨Z291,(R Z4152 u84 84),Z7494,Z291⟩,⟨(R Z1099 u54 54),(R Z5221 u91 91),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u121 Z2115 121),(R Z5860 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2930 u88 88) u128 128),Z6895,(R (R Z2930 u88 88) u128 128),(R (R Z2930 u88 88) u128 128)⟩⟩,⟨⟨Z473,(R Z4359 u91 91),(R (R Z7694 u28 28) u88 88),Z473⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5363 u26 26) u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u12 Z2255 12),(R Z6306 u88 88),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3318,Z7050,Z3318,Z3318⟩⟩,⟨⟨Z682,(R (R Z4939 u26 26) u90 90),Z682,Z682⟩,⟨(R u100 Z1749 100),(R Z5463 u91 91),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2435,Z6602,Z2435,Z2435⟩,⟨Z3545,Z7163,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,(R Z7322 u28 28),(R u1 Z42 1)⟩,⟨Z921,(R Z5139 u84 84),Z921,Z921⟩,⟨Z1977,Z5766,Z1977,Z1977⟩,⟨Z2681,Z6800,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z321 71),(R Z4232 u114 114),(R Z7529 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),Z5270,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2164,Z5994,Z2164,Z2164⟩,⟨(R u121 Z2963 121),Z6918,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4450,(R Z7748 u28 28),(R (R Z540 u76 76) u91 91)⟩,⟨Z1578,(R (R Z5381 u26 26) u90 90),Z1578,Z1578⟩,⟨(R (R Z2316 u46 46) u61 61),Z6378,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3359,Z7075,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z714 7),Z4986,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1817,Z5510,Z1817,Z1817⟩,⟨Z2461,Z6690,Z2461,Z2461⟩,⟨Z3617,Z7202,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3861,(R Z7413 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,(R Z5163 u84 84),Z973,Z973⟩,⟨(R u119 (R u71 Z2023 71) 119),Z5791,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u119 (R u117 Z2761 117) 119),(R Z6837 u88 88),(R u119 (R u117 Z2761 117) 119),(R u119 (R u117 Z2761 117) 119)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4278 u26 26) u90 90),(R Z7589 u28 28),(R u7 Z338 7)⟩,⟨Z1205,(R (R (R Z5314 u26 26) u90 90) u91 91),Z1205,Z1205⟩,⟨Z2207,Z6082,Z2207,Z2207⟩,⟨(R u121 Z3046 121),Z6942,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4602,Z7827,(R (R u12 Z571 12) u28 28)⟩,⟨Z1614,(R (R Z5400 u26 26) u90 90),Z1614,Z1614⟩,⟨(R u126 Z2377 126),(R Z6450 u88 88),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3427,Z7093,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z751 71),(R Z5062 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1860 100),Z5571,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2501 u128 128),Z6732,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3672,Z7224,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3733,Z7261,(R u1 Z14 1)⟩,⟨(R Z810 u76 76),(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u117 Z1914 117),Z5629,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6756,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z247,Z4083,Z7468,Z247⟩,⟨(R u117 Z1062 117),(R (R Z5200 u26 26) u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2072,Z5831,Z2072,Z2072⟩,⟨(R u119 (R u117 Z2866 117) 119),Z6881,(R u119 (R u117 Z2866 117) 119),(R u119 (R u117 Z2866 117) 119)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4310 u26 26) u90 90),(R Z7648 u28 28),(R u65 Z421 65)⟩,⟨Z1447,(R (R Z5338 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2238,Z6206,Z2238,Z2238⟩,⟨(R u126 Z3207 126),Z7018,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z651,Z4730,Z651,Z651⟩,⟨(R u65 Z1703 65),(R Z5432 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2413,(R Z6542 u28 28),Z2413,Z2413⟩,⟨Z3500,(R Z7135 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3775,Z7290,(R u65 Z30 65)⟩,⟨Z871,(R Z5107 u84 84),Z871,Z871⟩,⟨Z1960,Z5715,Z1960,Z1960⟩,⟨(R u119 Z2657 119),Z6786,(R u119 Z2657 119),(R u119 Z2657 119)⟩⟩,⟨⟨Z295,(R (R Z4166 u84 84) u114 114),Z7503,Z295⟩,⟨Z1121,Z5234,Z1121,Z1121⟩,⟨(R u121 Z2123 121),Z5867,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2946 57),Z6899,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4379,(R Z7715 u88 88),(R (R Z489 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R (R Z5367 u26 26) u90 90) u114 114),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u100 Z2270 100),Z6322,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3325,Z7056,Z3325,Z3325⟩⟩,⟨⟨Z689,(R (R Z4944 u26 26) u90 90),Z689,Z689⟩,⟨Z1765,(R Z5480 u91 91),Z1765,Z1765⟩,⟨Z2440,Z6622,Z2440,Z2440⟩,⟨Z3550,Z7170,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3828,Z7340,(R u65 Z62 65)⟩,⟨Z935,(R Z5147 u84 84),Z935,Z935⟩,⟨(R u7 Z1990 7),Z5772,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2691 u36 36),(R Z6807 u88 88),(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4255 u26 26) u90 90) u91 91),Z7553,(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R Z5279 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2177,Z6010,Z2177,Z2177⟩,⟨Z3018,Z6925,Z3018,Z3018⟩⟩,⟨⟨(R Z545 u91 91),Z4523,(R Z7759 u28 28),(R Z545 u91 91)⟩,⟨Z1583,(R (R Z5385 u26 26) u90 90),Z1583,Z1583⟩,⟨Z2323,Z6394,Z2323,Z2323⟩,⟨Z3376,Z7080,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z722 7),Z5013,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1848 100),(R Z5515 u114 114),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2476 u46 46),Z6715,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3635,Z7207,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,Z7420,(R u71 (R u65 Z125 65) 71)⟩,⟨Z980,(R Z5176 u84 84),Z980,Z980⟩,⟨Z2045,Z5797,Z2045,Z2045⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6842 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4283 u26 26) u90 90),(R Z7593 u28 28),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5319 u26 26) u90 90) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2217,Z6110,Z2217,Z2217⟩,⟨(R u121 Z3058 121),(R Z6960 u88 88),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z609,Z4639,Z7846,Z609⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R (R Z5405 u26 26) u90 90) u114 114),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u126 Z2386 126),Z6470,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3437,Z7100,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5067 u84 84) u114 114),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u100 Z1864 100),Z5580,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2506 u128 128),(R Z6737 u88 88),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3690,Z7233,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,Z7270,(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R (R Z5092 u84 84) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1928,Z5637,Z1928,Z1928⟩,⟨Z2629,Z6762,Z2629,Z2629⟩⟩,⟨⟨Z270,(R Z4124 u84 84),Z7481,Z270⟩,⟨Z1076,(R (R Z5205 u26 26) u90 90),Z1076,Z1076⟩,⟨Z2076,(R Z5842 u114 114),Z2076,Z2076⟩,⟨Z2878,Z6887,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z428 65),(R Z4330 u91 91),Z7674,(R u65 Z428 65)⟩,⟨Z1485,(R (R Z5343 u26 26) u90 90),Z1485,Z1485⟩,⟨Z2242,Z6222,Z2242,Z2242⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),Z7039,(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩⟩,⟨⟨Z657,(R (R Z4915 u84 84) u114 114),Z657,Z657⟩,⟨Z1729,(R (R Z5437 u91 91) u114 114),Z1729,Z1729⟩,⟨Z2427,(R Z6558 u28 28),Z2427,Z2427⟩,⟨Z3506,Z7148,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3782,Z7299,(R u65 Z34 65)⟩,⟨(R Z888 u26 26),(R Z5116 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1968,Z5736,Z1968,Z1968⟩,⟨Z2667,Z6790,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z306 7),(R Z4182 u84 84),(R Z7513 u88 88),(R u7 Z306 7)⟩,⟨(R Z1127 u94 94),Z5242,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2131,Z5958,Z2131,Z2131⟩,⟨(R u121 Z2951 121),(R Z6906 u88 88),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z493,Z4418,(R Z7733 u28 28),Z493⟩,⟨Z1554,(R (R Z5372 u26 26) u90 90),Z1554,Z1554⟩,⟨(R u100 Z2276 100),Z6342,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3337,Z7063,Z3337,Z3337⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4949 u26 26) u90 90),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1789 u36 36),(R Z5493 u91 91),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2448,Z6642,Z2448,Z2448⟩,⟨Z3575,Z7189,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,Z7398,(R u65 Z66 65)⟩,⟨Z942,(R Z5152 u84 84),Z942,Z942⟩,⟨(R u71 Z2010 71),(R Z5777 u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u100 Z2700 100),Z6815,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4260 u26 26) u90 90),Z7562,(R u71 Z330 71)⟩,⟨Z1184,Z5296,Z1184,Z1184⟩,⟨Z2187,Z6030,Z2187,Z2187⟩,⟨(R u57 Z3022 57),Z6932,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z551 12),Z4554,(R Z7764 u28 28),(R u12 Z551 12)⟩,⟨Z1595,(R (R Z5390 u26 26) u90 90),Z1595,Z1595⟩,⟨Z2334,Z6414,Z2334,Z2334⟩,⟨Z3384,(R Z7085 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z736 71),Z5041,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1852 100),(R Z5536 u114 114),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2482,Z6719,Z2482,Z2482⟩,⟨Z3645,Z7212,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3881,(R Z7437 u88 88),(R u12 Z155 12)⟩,⟨Z989,(R (R Z5182 u84 84) u114 114),Z989,Z989⟩,⟨(R Z2055 u36 36),(R Z5802 u114 114),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u119 (R u117 Z2852 117) 119),(R Z6846 u28 28),(R u119 (R u117 Z2852 117) 119),(R u119 (R u117 Z2852 117) 119)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4290 u26 26) u90 90) u114 114),Z7603,(R u71 Z362 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5324 u26 26) u90 90) u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2222,(R Z6130 u28 28),Z2222,Z2222⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6972 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z628,Z4663,Z628,Z628⟩,⟨(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R Z5410 u26 26) u90 90),(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R (R Z1658 u88 88) u94 94) u128 128)⟩,⟨(R u126 Z2393 126),Z6486,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3445,Z7105,Z3445,Z3445⟩⟩,⟨⟨Z787,(R Z5072 u84 84),Z787,Z787⟩,⟨(R u100 Z1868 100),Z5601,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u57 Z2516 57),Z6743,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3696,(R Z7241 u88 88),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,Z7275,(R u65 Z22 65)⟩,⟨(R u65 Z847 65),(R (R Z5097 u84 84) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5646,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u119 Z2640 119),(R Z6768 u88 88),(R u119 Z2640 119),(R u119 Z2640 119)⟩⟩,⟨⟨Z287,(R (R Z4130 u84 84) u91 91),Z7489,Z287⟩,⟨Z1082,(R Z5209 u91 91),Z1082,Z1082⟩,⟨(R u57 Z2089 57),Z5852,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6891 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4346 u91 91) u114 114),(R (R Z7690 u28 28) u88 88),Z440⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5347 u26 26) u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2248,Z6278,Z2248,Z2248⟩,⟨(R u119 Z3255 119),Z7044,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u30 Z666 30),Z4927,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R Z1735 u36 36),(R Z5454 u91 91),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2431,Z6582,Z2431,Z2431⟩,⟨Z3519,Z7155,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3787,Z7307,(R u1 Z38 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5120 u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1973,(R Z5755 u114 114),Z1973,Z1973⟩,⟨Z2673,(R Z6795 u88 88),Z2673,Z2673⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4190 u26 26) u90 90),(R Z7522 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),Z5261,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5974,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2956 121),Z6912,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z500 12),Z4434,(R Z7737 u28 28),(R u12 Z500 12)⟩,⟨Z1571,(R (R (R Z5376 u26 26) u90 90) u114 114),Z1571,Z1571⟩,⟨(R u100 Z2285 100),(R Z6362 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3352,Z7070,Z3352,Z3352⟩⟩,⟨⟨Z705,(R (R Z4960 u91 91) u114 114),Z705,Z705⟩,⟨(R u100 Z1793 100),(R Z5500 u91 91),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2452,Z6666,Z2452,Z2452⟩,⟨Z3608,Z7197,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,Z7407,(R u65 Z70 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5158 u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u71 Z2018 71),Z5786,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u119 (R u117 Z2749 117) 119),(R (R Z6829 u28 28) u88 88),(R u119 (R u117 Z2749 117) 119),(R u119 (R u117 Z2749 117) 119)⟩⟩,⟨⟨Z334,(R (R Z4272 u26 26) u90 90),(R Z7581 u88 88),Z334⟩,⟨Z1195,Z5304,Z1195,Z1195⟩,⟨Z2196,(R Z6058 u88 88),Z2196,Z2196⟩,⟨(R u57 Z3032 57),Z6938,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z559 12),Z4582,Z7808,(R u12 Z559 12)⟩,⟨Z1603,(R (R Z5395 u26 26) u90 90),Z1603,Z1603⟩,⟨(R Z2344 u125 125),Z6430,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3390,Z7089,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z745 71),(R Z5046 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1856 100),Z5558,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2489,Z6725,Z2489,Z2489⟩,⟨Z3663,Z7219,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3885,(R Z7444 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R Z5190 u84 84),Z1044,Z1044⟩,⟨Z2059,Z5808,Z2059,Z2059⟩,⟨(R u119 Z2856 119),Z6861,(R u119 Z2856 119),(R u119 Z2856 119)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4295 u26 26) u90 90),Z7625,(R u71 Z369 71)⟩,⟨(R Z1364 u28 28),(R (R Z5329 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2226,Z6154,Z2226,Z2226⟩,⟨Z3117,(R Z6987 u88 88),Z3117,Z3117⟩⟩,⟨⟨Z635,(R Z4686 u114 114),Z635,Z635⟩,⟨(R u1 Z1672 1),(R (R Z5417 u26 26) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2402,(R Z6506 u88 88),Z2402,Z2402⟩,⟨Z3454,(R (R Z7118 u28 28) u88 88),Z3454,Z3454⟩⟩,⟨⟨Z799,(R (R (R Z5077 u26 26) u84 84) u90 90),Z799,Z799⟩,⟨Z1893,Z5612,Z1893,Z1893⟩,⟨(R u121 Z2547 121),Z6748,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3712,(R Z7246 u88 88),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3719,(R Z7253 u28 28),(R u1 Z7 1)⟩,⟨(R Z807 u76 76),(R (R (R (R Z5082 u26 26) u84 84) u90 90) u114 114),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u117 Z1903 117),Z5625,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2576,(R Z6753 u88 88),Z2576,Z2576⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4058 u26 26) u90 90),(R Z7451 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1054,(R (R Z5197 u26 26) u90 90),Z1054,Z1054⟩,⟨(R u100 Z2069 100),Z5818,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u119 (R u117 Z2863 117) 119),Z6876,(R u119 (R u117 Z2863 117) 119),(R u119 (R u117 Z2863 117) 119)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4306 u26 26) u90 90),(R Z7639 u88 88),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5334 u26 26) u90 90) u114 114),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2235,(R Z6194 u28 28),Z2235,Z2235⟩,⟨(R Z3123 u128 128),Z7005,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z647,Z4704,Z647,Z647⟩,⟨(R u65 Z1698 65),(R (R Z5425 u91 91) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2408,(R Z6526 u88 88),Z2408,Z2408⟩,⟨Z3491,(R Z7132 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3761,Z7285,(R u65 Z27 65)⟩,⟨(R u65 Z856 65),(R Z5104 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1955,Z5710,Z1955,Z1955⟩,⟨(R u119 Z2651 119),(R Z6782 u88 88),(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨Z292,(R Z4154 u84 84),Z7497,Z292⟩,⟨Z1108,Z5222,Z1108,Z1108⟩,⟨(R u121 Z2117 121),(R Z5861 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2939 57),Z6896,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z484,(R Z4362 u91 91),(R (R Z7695 u28 28) u88 88),Z484⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5364 u26 26) u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u12 Z2258 12),(R Z6310 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3319,Z7051,Z3319,Z3319⟩⟩,⟨⟨Z683,(R (R Z4941 u26 26) u90 90),Z683,Z683⟩,⟨(R u100 Z1751 100),(R Z5468 u91 91),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2437,Z6610,Z2437,Z2437⟩,⟨Z3546,Z7165,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,Z7328,(R u1 Z43 1)⟩,⟨Z924,(R Z5141 u84 84),Z924,Z924⟩,⟨(R u7 Z1981 7),(R Z5768 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2684,Z6801,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z322 71),Z4246,Z7542,(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),Z5274,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2167,Z5998,Z2167,Z2167⟩,⟨(R (R u121 Z2964 121) u125 125),Z6919,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z541 u76 76),Z4459,(R Z7749 u28 28),(R Z541 u76 76)⟩,⟨Z1579,(R (R Z5382 u26 26) u90 90),Z1579,Z1579⟩,⟨(R (R Z2318 u46 46) u61 61),Z6382,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3372,Z7077,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z716 7),Z4990,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1845 100),Z5512,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2463,Z6694,Z2463,Z2463⟩,⟨Z3620,Z7203,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3862,Z7415,(R u7 (R u1 Z100 1) 7)⟩,⟨Z974,(R Z5169 u84 84),Z974,Z974⟩,⟨Z2030,Z5793,Z2030,Z2030⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6839 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4279 u26 26) u90 90),(R Z7590 u28 28),(R u7 Z339 7)⟩,⟨Z1206,(R (R (R Z5316 u26 26) u90 90) u91 91),Z1206,Z1206⟩,⟨Z2212,Z6086,Z2212,Z2212⟩,⟨(R u121 Z3047 121),(R Z6949 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4614,Z7828,(R (R u12 Z572 12) u28 28)⟩,⟨(R u30 Z1620 30),(R (R Z5401 u26 26) u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u126 Z2380 126),(R Z6454 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3428,(R Z7096 u88 88),Z3428,Z3428⟩⟩,⟨⟨Z758,(R Z5063 u84 84),Z758,Z758⟩,⟨(R u100 Z1861 100),(R Z5574 u114 114),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R Z2503 u128 128),Z6733,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3675,Z7225,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,Z7266,(R u1 Z15 1)⟩,⟨Z811,(R (R (R Z5087 u26 26) u84 84) u90 90),Z811,Z811⟩,⟨Z1919,Z5633,Z1919,Z1919⟩,⟨(R (R Z2586 u54 54) u58 58),Z6759,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z267,(R Z4100 u114 114),Z7469,Z267⟩,⟨(R u117 Z1064 117),(R (R Z5201 u26 26) u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u100 Z2073 100),Z5836,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u119 Z2868 119),Z6884,(R u119 Z2868 119),(R u119 Z2868 119)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4311 u26 26) u90 90),Z7663,(R u65 Z422 65)⟩,⟨(R u30 Z1450 30),(R (R Z5339 u26 26) u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2239,Z6210,Z2239,Z2239⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7023,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z652,(R (R (R Z4905 u26 26) u84 84) u90 90),Z652,Z652⟩,⟨Z1706,(R Z5434 u91 91),Z1706,Z1706⟩,⟨Z2423,(R Z6546 u28 28),Z2423,Z2423⟩,⟨Z3501,Z7141,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,Z7293,(R u65 Z31 65)⟩,⟨Z877,(R (R Z5109 u84 84) u114 114),Z877,Z877⟩,⟨Z1963,Z5718,Z1963,Z1963⟩,⟨(R u119 Z2658 119),Z6787,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨Z296,(R (R Z4167 u84 84) u114 114),Z7508,Z296⟩,⟨(R (R Z1123 u88 88) u94 94),Z5236,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u121 Z2125 121),Z5868,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2947 57),Z6903,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4383,(R Z7719 u88 88),(R (R Z490 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5368 u26 26) u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2271,Z6326,Z2271,Z2271⟩,⟨Z3326,(R Z7057 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z693,(R (R Z4945 u26 26) u90 90),Z693,Z693⟩,⟨Z1779,(R Z5483 u91 91),Z1779,Z1779⟩,⟨Z2441,Z6630,Z2441,Z2441⟩,⟨Z3551,Z7184,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R (R Z7343 u28 28) u88 88),(R u65 Z63 65)⟩,⟨Z938,(R Z5148 u84 84),Z938,Z938⟩,⟨(R u7 Z1992 7),Z5773,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2692 u36 36),(R Z6808 u28 28),(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4256 u26 26) u90 90) u91 91),Z7557,(R u71 Z327 71)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5282,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2183,Z6014,Z2183,Z2183⟩,⟨(R u57 Z3019 57),Z6926,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u12 Z547 12),Z4527,(R Z7760 u28 28),(R u12 Z547 12)⟩,⟨Z1588,(R (R Z5387 u26 26) u90 90),Z1588,Z1588⟩,⟨Z2325,Z6402,Z2325,Z2325⟩,⟨Z3378,Z7082,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z723 7),Z5021,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1849 100),Z5516,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6716,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3641,Z7208,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,Z7421,(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,(R (R Z5178 u84 84) u114 114),Z982,Z982⟩,⟨Z2050,Z5799,Z2050,Z2050⟩,⟨(R u126 Z2812 126),(R Z6843 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4284 u26 26) u90 90),(R Z7594 u28 28),(R u7 Z343 7)⟩,⟨(R u57 Z1251 57),(R (R (R Z5320 u26 26) u90 90) u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2219,Z6114,Z2219,Z2219⟩,⟨Z3071,(R Z6961 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z620,Z4642,Z7849,Z620⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z5406 u26 26) u90 90) u114 114),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R u126 Z2388 126),Z6474,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3439,Z7102,Z3439,Z3439⟩⟩,⟨⟨Z774,(R Z5068 u84 84),Z774,Z774⟩,⟨(R u100 Z1865 100),Z5586,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2507,(R Z6738 u28 28),Z2507,Z2507⟩,⟨Z3691,Z7234,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3752,Z7272,(R u65 Z19 65)⟩,⟨(R u65 Z840 65),(R (R Z5093 u84 84) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1931,(R Z5638 u114 114),Z1931,Z1931⟩,⟨(R Z2634 u55 55),Z6764,(R Z2634 u55 55),(R Z2634 u55 55)⟩⟩,⟨⟨Z271,(R (R (R Z4126 u26 26) u84 84) u90 90),Z7483,Z271⟩,⟨Z1077,(R (R Z5206 u26 26) u90 90),Z1077,Z1077⟩,⟨Z2080,Z5846,Z2080,Z2080⟩,⟨Z2897,Z6888,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z430 65),(R Z4331 u91 91),Z7678,(R u65 Z430 65)⟩,⟨Z1487,(R (R Z5344 u26 26) u90 90),Z1487,Z1487⟩,⟨Z2243,Z6226,Z2243,Z2243⟩,⟨(R (R Z3234 u61 61) u64 64),Z7040,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z658 30),(R Z4919 u84 84),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1731,(R Z5438 u91 91),Z1731,Z1731⟩,⟨Z2428,(R Z6562 u28 28),Z2428,Z2428⟩,⟨Z3509,Z7152,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z35,Z3783,Z7300,Z35⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5117 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1969,(R Z5742 u114 114),Z1969,Z1969⟩,⟨Z2668,Z6791,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z314 7),(R Z4184 u84 84),(R Z7515 u88 88),(R u7 Z314 7)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5246,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2136,Z5962,Z2136,Z2136⟩,⟨(R u121 Z2952 121),Z6909,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u12 Z496 12),Z4425,(R Z7734 u28 28),(R u12 Z496 12)⟩,⟨Z1557,(R (R Z5373 u26 26) u90 90),Z1557,Z1557⟩,⟨(R u100 Z2279 100),Z6350,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3339,Z7064,Z3339,Z3339⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4950 u26 26) u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1790 u36 36),(R (R Z5494 u91 91) u114 114),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2449,Z6646,Z2449,Z2449⟩,⟨Z3577,(R Z7191 u88 88),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,(R Z7400 u88 88),(R u65 Z67 65)⟩,⟨Z943,(R Z5154 u84 84),Z943,Z943⟩,⟨(R u71 Z2012 71),(R Z5778 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u100 Z2709 100),Z6816,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4262 u26 26) u90 90),Z7564,(R u71 Z331 71)⟩,⟨Z1189,(R Z5300 u114 114),Z1189,Z1189⟩,⟨Z2188,Z6046,Z2188,Z2188⟩,⟨(R u57 Z3029 57),Z6933,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4566 u114 114),(R Z7766 u28 28),(R u12 Z553 12)⟩,⟨(R Z1600 u91 91),(R (R (R Z5391 u26 26) u90 90) u114 114),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2336,Z6418,Z2336,Z2336⟩,⟨Z3385,Z7086,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z739 71),(R Z5042 u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1853 100),Z5544,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2484,(R Z6720 u88 88),Z2484,Z2484⟩,⟨Z3649,Z7213,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3882,(R Z7439 u88 88),(R Z164 u36 36)⟩,⟨(R Z992 u28 28),(R Z5184 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z2056 u36 36),(R Z5804 u114 114),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u119 (R u117 Z2853 117) 119),Z6852,(R u119 (R u117 Z2853 117) 119),(R u119 (R u117 Z2853 117) 119)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4291 u26 26) u90 90) u114 114),Z7608,(R u71 Z364 71)⟩,⟨Z1352,(R (R (R Z5325 u26 26) u90 90) u91 91),Z1352,Z1352⟩,⟨Z2223,Z6134,Z2223,Z2223⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6978,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z629,Z4667,Z629,Z629⟩,⟨Z1659,(R (R Z5411 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u126 Z2394 126),(R (R Z6494 u28 28) u88 88),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3446,(R Z7107 u88 88),Z3446,Z3446⟩⟩,⟨⟨Z788,(R (R (R (R Z5073 u26 26) u84 84) u90 90) u91 91),Z788,Z788⟩,⟨(R u100 Z1869 100),Z5603,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u57 Z2521 57),Z6744,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3707,(R Z7243 u88 88),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3757,Z7278,(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R (R Z5099 u84 84) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5651,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u119 Z2644 119),(R Z6769 u28 28),(R u119 Z2644 119),(R u119 Z2644 119)⟩⟩,⟨⟨Z288,(R (R Z4131 u84 84) u91 91),(R Z7490 u88 88),Z288⟩,⟨(R u30 Z1087 30),(R Z5211 u91 91),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u57 Z2091 57),(R Z5854 u114 114),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u119 Z2905 119),Z6892,(R u119 Z2905 119),(R u119 Z2905 119)⟩⟩,⟨⟨(R u12 Z444 12),(R Z4350 u91 91),(R (R Z7691 u28 28) u88 88),(R u12 Z444 12)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5349 u26 26) u90 90),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u12 Z2249 12),Z6286,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u119 Z3257 119),Z7046,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R Z674 u46 46),(R Z4931 u114 114),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R Z1736 u36 36),(R Z5456 u91 91),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2432,Z6586,Z2432,Z2432⟩,⟨Z3524,Z7156,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3789,Z7308,(R u1 Z39 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z5121 u84 84) u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1974,Z5758,Z1974,Z1974⟩,⟨Z2675,(R Z6796 u28 28),Z2675,Z2675⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4191 u26 26) u90 90),(R Z7524 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),Z5266,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5978,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2957 121),Z6913,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z503 12),Z4437,(R Z7738 u28 28),(R u12 Z503 12)⟩,⟨Z1572,(R (R Z5377 u26 26) u90 90),Z1572,Z1572⟩,⟨(R Z2291 u76 76),Z6366,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3353,(R Z7071 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z707 7),(R Z4961 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1794 100),(R Z5502 u91 91),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2453,Z6674,Z2453,Z2453⟩,⟨Z3610,Z7198,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,Z7408,(R u65 Z71 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5159 u84 84) u114 114),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u119 (R u71 Z2019 71) 119),Z5788,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u117 Z2755 117),(R Z6832 u88 88),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4274 u26 26) u90 90),(R Z7584 u88 88),(R u7 Z335 7)⟩,⟨Z1197,Z5310,Z1197,Z1197⟩,⟨Z2197,(R Z6062 u28 28),Z2197,Z2197⟩,⟨(R u57 Z3033 57),Z6939,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z561 12),Z4584,Z7810,(R u12 Z561 12)⟩,⟨(R Z1604 u91 91),(R (R Z5396 u26 26) u90 90),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2345 u125 125),Z6434,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3415,Z7090,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z746 71),Z5050,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1857 100),Z5561,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2493,Z6726,Z2493,Z2493⟩,⟨Z3665,Z7220,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3903 u84 84),(R Z7446 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1046 u53 53),(R Z5191 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u100 Z2061 100),Z5810,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u119 Z2858 119),Z6865,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨(R Z386 u88 88),(R (R Z4296 u26 26) u90 90),Z7627,(R Z386 u88 88)⟩,⟨(R Z1365 u28 28),(R (R Z5330 u26 26) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2230,Z6162,Z2230,Z2230⟩,⟨(R Z3118 u128 128),(R Z6988 u88 88),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z638,(R Z4688 u114 114),Z638,Z638⟩,⟨(R u65 Z1689 65),(R Z5420 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2403,(R Z6510 u88 88),Z2403,Z2403⟩,⟨Z3469,(R Z7124 u88 88),Z3469,Z3469⟩⟩,⟨⟨Z800,(R (R (R Z5078 u26 26) u84 84) u90 90),Z800,Z800⟩,⟨(R Z1894 u53 53),Z5614,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2548 121),Z6749,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3713,(R Z7248 u28 28),Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37936 ok37936)
