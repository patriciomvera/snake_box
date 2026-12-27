import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s32156 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 1044949475913236548) (lf 57349)) (node (lf 58827831877675) (lf 1117010363385823272) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535120453641) (lf 8265060189303468556360) (lf 44535120453641) (lf 44535120453641)) (node (lf 127558718603460) (lf 909804095509135372) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 1155085) (lf 837769595309211702) (lf 1155085) (lf 1155085)) (node (lf 91882494649641645491159056) (lf 9150566939844758159404) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1695823) (lf 9150593979034708475980) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 909809593067274262) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 1080973870792310856) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 8412697182392592056374) (lf 34638576050203) (lf 34638576050203)) (node (lf 8043744303020015894674) (lf 9150639029324633423974) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1941725) (lf 855785095008075808) (lf 1941725) (lf 1941725))) (node (node (lf 2214846487) (lf 954857684640038952) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 8634085135074296856634) (lf 13624729795) (lf 13624729795)) (node (lf 6241820749) (lf 7231844327605877866504) (lf 6241820749) (lf 6241820749)) (node (lf 3457325) (lf 1044949473899970598) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 8633913991695816810634) (lf 7084369473998944649260) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 936859236700815496) (lf 8412679177889687191624) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1108012517094375590) (lf 909828289194442764) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 81605370723245044590002182) (lf 1026920779659116598) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691405331) (lf 8264979114614571089974) (lf 3691405331) (lf 3691405331)) (node (lf 999913480378728646) (lf 8412724220483030745172) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 974947) (lf 7305793441184017317910) (lf 974947) (lf 974947))) (node (node (lf 118209782145171) (lf 981901276328181844) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575917) (lf 8855491097756464660534) (lf 4362575917) (lf 4362575917)) (node (lf 5839052823) (lf 87968782860320) (lf 5839052823) (lf 5839052823)) (node (lf 3482023) (lf 891803990382395428) (lf 3482023) (lf 3482023))) (node (node (lf 14966841503) (lf 1116992771199516712) (lf 14966841503) (lf 14966841503)) (node (lf 125907571876035) (lf 8486403099391829803072) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101321435) (lf 1044926382142177288) (lf 15101321435) (lf 15101321435)) (node (lf 3277119) (lf 1044946175633473578) (lf 3277119) (lf 3277119)))) (node (node (node (lf 10000343173) (lf 116557292929035) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292621) (lf 8855274919476792344620) (lf 97318390292621) (lf 97318390292621)) (node (lf 129206509461699) (lf 8486529204579442917448) (lf 129206509461699) (lf 129206509461699)) (node (lf 1925227) (lf 7010456383720266088468) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 981886982677020730) (lf 1187857) (lf 1187857)) (node (lf 1507476) (lf 7822320307239519846454) (lf 1507476) (lf 1507476)) (node (lf 123709085573321) (lf 9150566962934502342742) (lf 123709085573321) (lf 123709085573321)) (node (lf 135255098540210) (lf 909811792090529818) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 101165808386184) (lf 1035945571099918422) (lf 101165808386184) (lf 101165808386184)) (node (lf 12953575607) (lf 7896107285733515526202) (lf 12953575607) (lf 12953575607)) (node (lf 8120885321) (lf 111063023394890) (lf 8120885321) (lf 8120885321)) (node (lf 3260687) (lf 909834881834975268) (lf 3260687) (lf 3260687))) (node (node (lf 11476983971) (lf 1026926274868150312) (lf 11476983971) (lf 11476983971)) (node (lf 8412670170696942895236) (lf 8634031095177303195712) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123710025212113) (lf 7674728314962298044424) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375445) (lf 127555160883248) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9740205138888510980100) (lf 136348770959400) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879702699) (lf 8265042159511796252716) (lf 11879702699) (lf 11879702699)) (node (lf 130305886871749) (lf 8855392030659290234956) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177957) (lf 7674737328758622568468) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026940553) (lf 1008911878707740736) (lf 14026940553) (lf 14026940553)) (node (lf 9076653868811560468630) (lf 7896161326730020814902) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8855446076609906966672) (lf 9150612001129799385178) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023639) (lf 8191264180520473935898) (lf 2023639) (lf 2023639))) (node (node (lf 2214813709) (lf 1080987064931844192) (lf 2214813709) (lf 2214813709)) (node (lf 106115691389105) (lf 8855392020763685584954) (lf 106115691389105) (lf 106115691389105)) (node (lf 122610245066907) (lf 8191020976244990836744) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277089) (lf 792724801264680998) (lf 3277089) (lf 3277089))) (node (node (lf 88858040197222780681601030) (lf 1008918473160097832) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127007083520195) (lf 8412724209487914467392) (lf 127007083520195) (lf 127007083520195)) (node (lf 15369789603) (lf 7010429357724455305228) (lf 15369789603) (lf 15369789603)) (node (lf 3514795) (lf 7305793463174249873470) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548869) (lf 3441009) (lf 1044946177512521798) (lf 548869)) (node (lf 90068884532267569981440010) (lf 1026943867054456872) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 4899512329) (lf 8855355999663247949896) (lf 4899512329) (lf 4899512329)) (node (lf 61029808365639) (lf 828753600296828940) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 81000834017446539126980612) (lf 900819990360948790) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751766673) (lf 8634103141776224976940) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449747535) (lf 9150666036628746534988) (lf 7449747535) (lf 7449747535)) (node (lf 1657386792661942320) (lf 828755799991205910) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14295408787) (lf 954875280517398604) (lf 14295408787) (lf 14295408787)) (node (lf 94905178124558541550600218) (lf 8412724203990356328502) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 102762974726246480931749908) (lf 720652914045222924) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2015422) (lf 7453340377673756033056) (lf 2015422) (lf 2015422))) (node (node (lf 4228112411) (lf 1116987273641295912) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 9150611983537613340730) (lf 15235375299) (lf 15235375299)) (node (lf 14832853205) (lf 1044923083607244808) (lf 14832853205) (lf 14832853205)) (node (lf 3309873) (lf 7231916403891613597738) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 8264961094718503436332) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044949476249731208) (lf 9150548940839411433544) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136905372803303) (lf 7453367388276404027404) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1433745) (lf 1053942377691824182) (lf 1433745) (lf 1433745)) (node (lf 1532083) (lf 7379562420672666271798) (lf 1532083) (lf 1532083)) (node (lf 62128917192783) (lf 9150593983432754987092) (lf 62128917192783) (lf 62128917192783)) (node (lf 1007699) (lf 7674737329858134196246) (lf 1007699) (lf 1007699))) (node (node (lf 12416376981) (lf 1035944471588290644) (lf 12416376981) (lf 12416376981)) (node (lf 35738356244535) (lf 7527136375461634375738) (lf 35738356244535) (lf 35738356244535)) (node (lf 122609976533143) (lf 891803993939427366) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211529) (lf 909820588183601188) (lf 3211529) (lf 3211529))) (node (node (lf 6510092321) (lf 963872580610506792) (lf 6510092321) (lf 6510092321)) (node (lf 125907840344261) (lf 7822338327135587500096) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967070935) (lf 7305703361494888349704) (lf 14967070935) (lf 14967070935)) (node (lf 3440961) (lf 909828291610361904) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221666949) (lf 109960223064104) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693907596) (lf 7822284272944942678060) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8634004080183119200394) (lf 8634112164368642523208) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13355992207350703931434) (lf 7010483405318030360596) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 5435957261) (lf 1035930178205564986) (lf 5435957261) (lf 5435957261)) (node (lf 11437260579116744491030) (lf 8412616117599299239990) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 132505178579145) (lf 8855446079352376918102) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023543) (lf 1044926383350136858) (lf 2023543) (lf 2023543))) (node (node (lf 3959644179) (lf 1117010364392734806) (lf 3959644179) (lf 3959644179)) (node (lf 12819325103) (lf 8486403096093294919738) (lf 12819325103) (lf 12819325103)) (node (lf 8120967241) (lf 15570264174) (lf 8120967241) (lf 8120967241)) (node (lf 3227927) (lf 127556905418788) (lf 3227927) (lf 3227927))) (node (node (lf 15235113123) (lf 1116998268757737512) (lf 15235113123) (lf 15235113123)) (node (lf 43435608825923) (lf 8265105220901695832128) (lf 43435608825923) (lf 43435608825923)) (node (lf 123709958095056) (lf 7674737322161552801800) (lf 123709958095056) (lf 123709958095056)) (node (lf 3490133) (lf 909834889216999492) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13490004101) (lf 864785695783780396) (lf 13490004101) (lf 13490004101)) (node (lf 12819226795) (lf 7822338316140471222316) (lf 12819226795) (lf 12819226795)) (node (lf 130306155323589) (lf 8412679180088710447180) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676909) (lf 8191264177221939052564) (lf 15906676909) (lf 15906676909))) (node (node (lf 1543675923) (lf 1116998269764829248) (lf 1543675923) (lf 1543675923)) (node (lf 12953526455) (lf 8486457137089800208438) (lf 12953526455) (lf 12953526455)) (node (lf 5839167571) (lf 9150639022727563657306) (lf 5839167571) (lf 5839167571)) (node (lf 16577650871) (lf 747685501624156192) (lf 16577650871) (lf 16577650871))) (node (node (lf 6241345557) (lf 1117018061242564708) (lf 6241345557) (lf 6241345557)) (node (lf 869299194036617376) (lf 8412679170193105797178) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 999920078253867162) (lf 7231799291609604079624) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211559) (lf 7453340380972290916390) (lf 3211559) (lf 3211559))) (node (node (lf 1035927981061849222) (lf 1117004865827602472) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127008023044291) (lf 9150593972437638709312) (lf 127008023044291) (lf 127008023044291)) (node (lf 15772442819) (lf 7453160222693544607756) (lf 15772442819) (lf 15772442819)) (node (lf 3457381) (lf 1044943977952362558) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 1044957172628963398) (lf 1106053)) (node (lf 129204227498147) (lf 1117015860944044072) (lf 129204227498147) (lf 129204227498147)) (node (lf 110514274869385) (lf 8265096218100487585864) (lf 110514274869385) (lf 110514274869385)) (node (lf 13208400238163494748198) (lf 7231889365801174908940) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 918813498284261508) (lf 954863185889493046) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 864788446912544912) (lf 8855491092258906521644) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7449731143) (lf 8486466160781729382484) (lf 7449731143) (lf 7449731143)) (node (lf 132507057660081) (lf 7453277321781414592534) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1745045) (lf 1008918476045942860) (lf 1745045) (lf 1745045)) (node (lf 105015911211163) (lf 9150593966940080570422) (lf 105015911211163) (lf 105015911211163)) (node (lf 120960574963860) (lf 101165137092630) (lf 120960574963860) (lf 120960574963860)) (node (lf 3162371) (lf 1044943975939096608) (lf 3162371) (lf 3162371))) (node (node (lf 10805829783) (lf 954863182198259752) (lf 10805829783) (lf 10805829783)) (node (lf 55531042021443) (lf 9150639005135377612858) (lf 55531042021443) (lf 55531042021443)) (node (lf 14832804045) (lf 891787497707962376) (lf 14832804045) (lf 14832804045)) (node (lf 3522871) (lf 936849888971980842) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 9150404810258172526636) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829979623499) (lf 8634058121173113978952) (lf 58829979623499) (lf 58829979623499)) (node (lf 132506789388489) (lf 7674755338759085572108) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1695883) (lf 1116992772206690358) (lf 1695883) (lf 1695883)) (node (lf 12282388643) (lf 8043645207327418089526) (lf 12282388643) (lf 12282388643)) (node (lf 62128917192777) (lf 8855491114249139077204) (lf 62128917192777) (lf 62128917192777)) (node (lf 679987) (lf 909809595483504662) (lf 679987) (lf 679987))) (node (node (lf 10805747849) (lf 1080980468130512980) (lf 10805747849) (lf 10805747849)) (node (lf 35738356211743) (lf 8265006138411358617658) (lf 35738356211743) (lf 35738356211743)) (node (lf 1108003719927611542) (lf 91267720396838) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326217) (lf 909823886718533668) (lf 3326217) (lf 3326217))) (node (node (lf 12953329809) (lf 1080966172666970152) (lf 12953329809) (lf 12953329809)) (node (lf 125907571875973) (lf 8412634137495366893632) (lf 125907571875973) (lf 125907571875973)) (node (lf 14967038111) (lf 882806691161735176) (lf 14967038111) (lf 14967038111)) (node (lf 3162439) (lf 7453367408067613327408) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 119855827861544) (lf 319495) (lf 319495)) (node (lf 3288719399) (lf 8486367059599694495788) (lf 3288719399) (lf 3288719399)) (node (lf 1679437) (lf 9150639012831959007304) (lf 1679437) (lf 1679437)) (node (lf 129758144512170) (lf 7453232284685629177876) (lf 129758144512170) (lf 129758144512170))) (node (node (lf 3288604689) (lf 1116994971229945914) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503480342) (lf 7822338321638029361206) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 132505178579089) (lf 9150621006130030886998) (lf 132505178579089) (lf 132505178579089)) (node (lf 7986798679) (lf 7453277323980437848090) (lf 7986798679) (lf 7986798679))) (node (node (lf 120409073901723) (lf 1053962168901124186) (lf 120409073901723) (lf 120409073901723)) (node (lf 7084410014100092207262) (lf 8043699252721969889338) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 50033349713947) (lf 7674476113383164837896) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277083) (lf 828755801064947750) (lf 3277083) (lf 3277083))) (node (node (lf 55528357437477) (lf 981894675969933352) (lf 55528357437477) (lf 55528357437477)) (node (lf 47834057990211) (lf 8855401031261475225664) (lf 47834057990211) (lf 47834057990211)) (node (lf 123709823778976) (lf 8191264170624869285896) (lf 123709823778976) (lf 123709823778976)) (node (lf 3440987) (lf 936857586492899398) (lf 3440987) (lf 3440987)))) (node (node (node (lf 106507) (lf 963864887317676076) (lf 106507) (lf 106507)) (node (lf 35737416605737) (lf 8265096202707324796972) (lf 35737416605737) (lf 35737416605737)) (node (lf 121509793800333) (lf 8486484170782192386124) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856929839) (lf 6272586621870053474326) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10403094675) (lf 963880280480464968) (lf 10403094675) (lf 10403094675)) (node (lf 16711688377) (lf 8043744286519220420662) (lf 16711688377) (lf 16711688377)) (node (lf 14698586323) (lf 9150612004428334268512) (lf 14698586323) (lf 14698586323)) (node (lf 136905708339384) (lf 6494001599448057430048) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 6241394701) (lf 1117019160754192486) (lf 6241394701) (lf 6241394701)) (node (lf 106115221553312) (lf 8265123232001670463546) (lf 106115221553312) (lf 106115221553312)) (node (lf 1810525) (lf 1044917586049024008) (lf 1810525) (lf 1810525)) (node (lf 3457321) (lf 1044942876830105638) (lf 3457321) (lf 3457321))) (node (node (lf 22542605918217) (lf 1026937269984591912) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466154191170060422) (lf 8855473088855513284672) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1603345245797105732) (lf 7010456379322219577356) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3408231) (lf 909831585716060222) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1204359) (lf 3539315) (lf 1204359) (lf 1204359)) (node (lf 129205167055019) (lf 1080992560946429992) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912455598217) (lf 8855392028460266979400) (lf 114912455598217) (lf 114912455598217)) (node (lf 1108013067185963174) (lf 7453277316283856453644) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 139275) (lf 981884783653765174) (lf 139275) (lf 139275)) (node (lf 1080969475564863632) (lf 7379535399074901999670) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14966989007) (lf 8265123246295321624660) (lf 14966989007) (lf 14966989007)) (node (lf 132506990543024) (lf 909828289865531414) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 10256632915856606773254) (lf 1117004867103031372) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 102816283967642) (lf 9150611981338590085174) (lf 102816283967642) (lf 102816283967642)) (node (lf 1761367) (lf 747685507328426016) (lf 1761367) (lf 1761367)) (node (lf 3293443) (lf 909815093041643552) (lf 3293443) (lf 3293443))) (node (node (lf 12819095707) (lf 1026920777309929512) (lf 12819095707) (lf 12819095707)) (node (lf 55531042086981) (lf 7896107289032050409536) (lf 55531042086981) (lf 55531042086981)) (node (lf 52232909938767) (lf 7231871349203642138632) (lf 52232909938767) (lf 52232909938767)) (node (lf 3473723) (lf 1044942877098541098) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 11068316686594672508964) (lf 8043618180232095678508) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 120410282221763) (lf 8486511190180933402696) (lf 120410282221763) (lf 120410282221763)) (node (lf 1080992019110461640) (lf 7453160227091591118868) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1433759) (lf 918836587893719098) (lf 1433759) (lf 1433759)) (node (lf 12416606357) (lf 8633941017687197483062) (lf 12416606357) (lf 12416606357)) (node (lf 101553901350691461298487312) (lf 8412697199984778100822) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023603) (lf 7010483408616565243930) (lf 2023603) (lf 2023603))) (node (node (lf 87970997764232) (lf 981902375839809622) (lf 87970997764232) (lf 87970997764232)) (node (lf 11732417495893935505438) (lf 8855301948771138011194) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 5839167561) (lf 882802292242808880) (lf 5839167561) (lf 5839167561)) (node (lf 3293453) (lf 15570763812) (lf 3293453) (lf 3293453))) (node (node (lf 1008911880453079184) (lf 954868679756480552) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377182341) (lf 8043735284817523802176) (lf 125908377182341) (lf 125908377182341)) (node (lf 6510338081) (lf 127555697967112) (lf 6510338081) (lf 6510338081)) (node (lf 3342663) (lf 8191246178216592326704) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1368199) (lf 128652189450280) (lf 1368199) (lf 1368199)) (node (lf 7449468971) (lf 7527172396562072010796) (lf 7449468971) (lf 7449468971)) (node (lf 114912724082885) (lf 8265096220299510841420) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177963) (lf 891813891221798932) (lf 16175177963) (lf 16175177963))) (node (node (lf 10805715085) (lf 954868683179196480) (lf 10805715085) (lf 10805715085)) (node (lf 7010591510958326464662) (lf 8412634131997808754742) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132506252353681) (lf 8634085152666482901082) (lf 132506252353681) (lf 132506252353681)) (node (lf 16712130791) (lf 7453340374375221149722) (lf 16712130791) (lf 16712130791))) (node (node (lf 981886983952621706) (lf 1026943869671735392) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1441187619047702576) (lf 8043735281518988918842) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 104576584816600607743361050) (lf 7231790284410349322248) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3490077) (lf 828759099599880230) (lf 3490077) (lf 3490077))) (node (node (lf 10773348921001831055364) (lf 1053952271081603112) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 98530627489893313900199942) (lf 8486484164185122619456) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181492323) (lf 1044949471886704648) (lf 7181492323) (lf 7181492323)) (node (lf 3342687) (lf 127556906319946) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1155211) (lf 1008900883859898412) (lf 1155211) (lf 1155211)) (node (lf 62126769446953) (lf 8043744281021662281772) (lf 62126769446953) (lf 62126769446953)) (node (lf 8707800064226900869260) (lf 8412724216084984234060) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110620845065368920025317422) (lf 7453205264187376533526) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161207443) (lf 1008916276754251848) (lf 14161207443) (lf 14161207443)) (node (lf 34638710399003) (lf 8634040096878999814198) (lf 34638710399003) (lf 34638710399003)) (node (lf 14430134467) (lf 9150666047623862812768) (lf 14430134467) (lf 14430134467)) (node (lf 1007675) (lf 828755800662294560) (lf 1007675) (lf 1007675))) (node (node (lf 10478164998019837231116) (lf 819749693805658152) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 13356277955) (lf 8855419042361449857082) (lf 13356277955) (lf 13356277955)) (node (lf 761947) (lf 720650709586149384) (lf 761947) (lf 761947)) (node (lf 3260715) (lf 7674755353052736733222) (lf 3260715) (lf 3260715))) (node (node (lf 1333088032240467976) (lf 981902372551442472) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 44535120453701) (lf 9150666030031676768320) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108474425541) (lf 828750301761896460) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359083) (lf 1044943978355015748) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 90117) (lf 3309935) (lf 1044957172494745668) (lf 90117)) (node (lf 90067113590792198824411146) (lf 1008926169741606952) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 4899528713) (lf 8412634141893413404744) (lf 4899528713) (lf 4899528713)) (node (lf 129757741859012) (lf 127552744357900) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 3020038157) (lf 837769595577647158) (lf 3020038157) (lf 3020038157)) (node (lf 106114751783085) (lf 8634085127377715462188) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465227) (lf 9150611993433217990732) (lf 5436465227) (lf 5436465227)) (node (lf 62129856716849) (lf 6494001593950499291158) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5704425491) (lf 1117002667811340360) (lf 5704425491) (lf 5704425491)) (node (lf 32439015923739) (lf 8634058111277509328950) (lf 32439015923739) (lf 32439015923739)) (node (lf 1744981) (lf 9150666050922397696102) (lf 1744981) (lf 1744981)) (node (lf 1933532) (lf 891813892027105312) (lf 1933532) (lf 1933532))) (node (node (lf 4228128799) (lf 963864884028997672) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 8855446063959214129210) (lf 14161600707) (lf 14161600707)) (node (lf 761941) (lf 7305631303900850290696) (lf 761941) (lf 761941)) (node (lf 3522861) (lf 1044957170481479718) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 8633913990596238000266) (lf 7379517379178834346028) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560226109437932765320) (lf 8486466154184659615816) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789404901) (lf 127555697999884) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1187979) (lf 1026920779927552054) (lf 1187979) (lf 1187979)) (node (lf 3959840803) (lf 8486340043499488362550) (lf 3959840803) (lf 3959840803)) (node (lf 1712209) (lf 8486511196778003169364) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 7453367393773962166294) (lf 974931) (lf 974931))) (node (node (lf 7896026205551422750854) (lf 1008922873824018516) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 532541) (lf 9150639002936354357302) (lf 532541) (lf 532541)) (node (lf 47834326425623) (lf 792724801734443046) (lf 47834326425623) (lf 47834326425623)) (node (lf 3547567) (lf 909818389160312868) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 864793387331960872) (lf 1318945) (lf 1318945)) (node (lf 125907840311491) (lf 8633977051981774651456) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101321431) (lf 7305676339897124077576) (lf 15101321431) (lf 15101321431)) (node (lf 3350935) (lf 909820590599782442) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 123154362793995) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577741) (lf 9150422824656682041388) (lf 130304007577741) (lf 130304007577741)) (node (lf 129207314800843) (lf 8634103157169387765832) (lf 129207314800843) (lf 129207314800843)) (node (lf 61030076604459) (lf 7453178241490100633620) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1140957193) (lf 1008908580172857402) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 7896107283534492270646) (lf 1499191) (lf 1499191)) (node (lf 132505178595529) (lf 8412724221582542372950) (lf 132505178595529) (lf 132505178595529)) (node (lf 991349) (lf 6272640667264605274138) (lf 991349) (lf 991349))) (node (node (lf 1269787) (lf 1053959969877868630) (lf 1269787) (lf 1269787)) (node (lf 12953575599) (lf 8043681238323460374586) (lf 12953575599) (lf 12953575599)) (node (lf 6510256201) (lf 111063023444042) (lf 6510256201) (lf 6510256201)) (node (lf 3293455) (lf 909835981346619428) (lf 3293455) (lf 3293455))) (node (node (lf 12013854883) (lf 1035933474257109032) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172895966150788) (lf 8855392024062220468288) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025212065) (lf 8191237149027105013768) (lf 123710025212065) (lf 123710025212065)) (node (lf 3391829) (lf 891817192172601406) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79791760605864921497911300) (lf 819749699241558060) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879702695) (lf 8412616112101741101100) (lf 11879702695) (lf 11879702695)) (node (lf 112713566560397) (lf 9150539935839179931724) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177933) (lf 8191246162823429537812) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879587985) (lf 1008911878976176192) (lf 11879587985) (lf 11879587985)) (node (lf 12953526455) (lf 8043735279319965663286) (lf 12953526455) (lf 12953526455)) (node (lf 8855446076609906933904) (lf 8855473103149164445786) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2023607) (lf 1044946174559731738) (lf 2023607) (lf 2023607))) (node (node (lf 6241394715) (lf 1117015861950873696) (lf 6241394715) (lf 6241394715)) (node (lf 106115691389089) (lf 9150539925943575281722) (lf 106115691389089) (lf 106115691389089)) (node (lf 122610245001371) (lf 666607519023661064) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195173) (lf 891813892429758502) (lf 3195173) (lf 3195173))) (node (node (lf 88859811084653856798556166) (lf 1026932871938015272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127007486189767) (lf 8486511185782886891584) (lf 127007486189767) (lf 127007486189767)) (node (lf 15772475619) (lf 7453151215494289850380) (lf 15772475619) (lf 15772475619)) (node (lf 3375461) (lf 7453367415764194721854) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548875) (lf 3457393) (lf 909835983762571334) (lf 548875)) (node (lf 102816082665643) (lf 1035951066443415592) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436416009) (lf 9150503904843137646664) (lf 5436416009) (lf 5436416009)) (node (lf 65428391780423) (lf 7453232280287582666764) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 95117487743109) (lf 918834388602028086) (lf 95117487743109) (lf 95117487743109)) (node (lf 132504104607917) (lf 9150611975841031946284) (lf 132504104607917) (lf 132504104607917)) (node (lf 5302214727) (lf 8043744303011894837332) (lf 5302214727) (lf 5302214727)) (node (lf 202317723467824) (lf 7453250300183650320406) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14295408787) (lf 963882479772155980) (lf 14295408787) (lf 14295408787)) (node (lf 94905178115550791936065562) (lf 8486511180285328752694) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 117112149942421) (lf 720652914447876108) (lf 117112149942421) (lf 117112149942421)) (node (lf 16510599358) (lf 7305793446681575456800) (lf 16510599358) (lf 16510599358))) (node (node (lf 4228112407) (lf 864791188308672552) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 8855473085556978401338) (lf 1613893) (lf 1613893)) (node (lf 14832853197) (lf 765686706262540296) (lf 14832853197) (lf 14832853197)) (node (lf 3359031) (lf 7453277332776530870314) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350187) (lf 8486322023603420708908) (lf 33538393350187) (lf 33538393350187)) (node (lf 1663051) (lf 8265123239698251857992) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 1044942875085275148) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1695889) (lf 1080963975187660854) (lf 1695889) (lf 1695889)) (node (lf 1466531) (lf 7527136373262611120182) (lf 1466531) (lf 1466531)) (node (lf 53331750395977) (lf 8634103163766457532500) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007667) (lf 1044943975268007958) (lf 1007667) (lf 1007667))) (node (node (lf 10805764233) (lf 1053958870097805396) (lf 10805764233) (lf 10805764233)) (node (lf 35738356244527) (lf 7822284280641524072506) (lf 35738356244527) (lf 35738356244527)) (node (lf 1108007568553951430) (lf 909818392448942118) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3227913) (lf 127554757672996) (lf 3227913) (lf 3227913))) (node (node (lf 53330676293649) (lf 981886979388424232) (lf 53330676293649) (lf 53330676293649)) (node (lf 112713432342661) (lf 7896125303430559924288) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967070927) (lf 7453277314084833198088) (lf 14967070927) (lf 14967070927)) (node (lf 3473729) (lf 127555698294832) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1105927) (lf 112159246352424) (lf 1105927) (lf 1105927)) (node (lf 129753983303820) (lf 7896071249239915102252) (lf 129753983303820) (lf 129753983303820)) (node (lf 8634058124478226456714) (lf 8855473093253559795784) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 130307900137643) (lf 7453205263087864905748) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 2214731785) (lf 1053944576715079738) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503578662) (lf 8486403093894271664182) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 114912724066449) (lf 9150593984532266614870) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121147495) (lf 6494019610548032061466) (lf 8121147495) (lf 8121147495))) (node (node (lf 6107127827) (lf 1117010364661170262) (lf 6107127827) (lf 6107127827)) (node (lf 12819325087) (lf 8633977048683239768122) (lf 12819325087) (lf 12819325087)) (node (lf 1549304248956272712) (lf 7231754255613330292744) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 3277079) (lf 111058056986660) (lf 3277079) (lf 3277079))) (node (node (lf 1017911383730471075) (lf 918844280247222312) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 56629748359235) (lf 8412679173491640680512) (lf 56629748359235) (lf 56629748359235)) (node (lf 123709958095008) (lf 8191246156226359771144) (lf 123709958095008) (lf 123709958095008)) (node (lf 3342681) (lf 936856486981271620) (lf 3342681) (lf 3342681)))) (node (node (node (lf 13490069641) (lf 900814492534374444) (lf 13490069641) (lf 13490069641)) (node (lf 12819226791) (lf 8043699245025388494892) (lf 12819226791) (lf 12819226791)) (node (lf 114912724033677) (lf 8634040108973627719756) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906480301) (lf 1044946174157078548) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812111379) (lf 1116998270033264704) (lf 1812111379) (lf 1812111379)) (node (lf 136902151184567) (lf 8634031089679745056822) (lf 136902151184567) (lf 136902151184567)) (node (lf 6107603027) (lf 9150666044325327929434) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 792721498568949792) (lf 2039929) (lf 2039929))) (node (node (lf 4093861901) (lf 1053968765970890854) (lf 4093861901) (lf 4093861901)) (node (lf 106115624272048) (lf 8486466146488078221370) (lf 106115624272048) (lf 106115624272048)) (node (lf 999920078253801626) (lf 7305586267904576503816) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227943) (lf 1044939578295173158) (lf 3227943) (lf 3227943))) (node (node (lf 1035927981531652230) (lf 963886874261880872) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127008023109831) (lf 8634103152771341254720) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772442787) (lf 6125012663782550487052) (lf 15772442787) (lf 15772442787)) (node (lf 3506533) (lf 7674755366246876266558) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 1044949476315889738) (lf 1138821)) (node (lf 129205167038635) (lf 1053967664244621352) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455614601) (lf 8412670170690432434248) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108608643271) (lf 7453250294686092181516) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 7527046280383705464964) (lf 963870384875814966) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080969475564880044) (lf 9150638997438796218412) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7449862223) (lf 8634040113371674230868) (lf 7449862223) (lf 7449862223)) (node (lf 132506789224625) (lf 1044931880639922198) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14295408773) (lf 1026932874555457612) (lf 14295408773) (lf 14295408773)) (node (lf 104466155454634) (lf 8486529194683838267446) (lf 104466155454634) (lf 104466155454634)) (node (lf 117112082825364) (lf 765696606900404250) (lf 117112082825364) (lf 117112082825364)) (node (lf 3195139) (lf 7674755349754201849888) (lf 3195139) (lf 3195139))) (node (node (lf 12819112095) (lf 963870381587218472) (lf 12819112095) (lf 12819112095)) (node (lf 46734412161093) (lf 9150666026733141884986) (lf 46734412161093) (lf 46734412161093)) (node (lf 1008927827197329612) (lf 909801896485879816) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3359035) (lf 127555698245674) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 3441021) (lf 2483101701) (lf 2483101701)) (node (lf 33538124898317) (lf 7084387488397454164012) (lf 33538124898317) (lf 33538124898317)) (node (lf 58829979607107) (lf 8855419050058031251528) (lf 58829979607107) (lf 58829979607107)) (node (lf 136905372803273) (lf 1044946173620207628) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1302663) (lf 1116992772475125814) (lf 1302663) (lf 1302663)) (node (lf 12282388627) (lf 8265006136212335362102) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192721) (lf 9150639019429028773972) (lf 62128917192721) (lf 62128917192721)) (node (lf 111830139851395718072385586) (lf 6125039693076896153626) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416458901) (lf 1117009264881107028) (lf 12416458901) (lf 12416458901)) (node (lf 34638576148527) (lf 8412580091001303466042) (lf 34638576148527) (lf 34638576148527)) (node (lf 1108007568553853078) (lf 101166479269930) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3178765) (lf 127555160375332) (lf 3178765) (lf 3178765))) (node (node (lf 15100813457) (lf 1116994970222805032) (lf 15100813457) (lf 15100813457)) (node (lf 125908377247941) (lf 8633995066380284166208) (lf 125908377247941) (lf 125908377247941)) (node (lf 8265145767599913156766) (lf 891813890416492552) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3227975) (lf 1044942877501194288) (lf 3227975) (lf 3227975)))) (node (node (node (lf 581639) (lf 123154362794024) (lf 581639) (lf 581639)) (node (lf 4228259887) (lf 8633941012189639344172) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921925) (lf 9150666034429723279432) (lf 44535388921925) (lf 44535388921925)) (node (lf 129758144315562) (lf 7453250299084138692628) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 5436088337) (lf 1116994970222805003) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091751) (lf 7896125297933001785398) (lf 105015777091751) (lf 105015777091751)) (node (lf 132506252353737) (lf 9150639020528540401750) (lf 132506252353737) (lf 132506252353737)) (node (lf 7986798647) (lf 1044931880908357658) (lf 7986798647) (lf 7986798647))) (node (node (lf 120409073868947) (lf 1117012563415990362) (lf 120409073868947) (lf 120409073868947)) (node (lf 1581121) (lf 8633995063081749282874) (lf 1581121) (lf 1581121)) (node (lf 104576584825608357357961290) (lf 5534689829625983565832) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3375389) (lf 7231889380094826070054) (lf 3375389) (lf 3375389))) (node (node (lf 55528088969221) (lf 1008916274136809512) (lf 55528088969221) (lf 55528088969221)) (node (lf 56630151012419) (lf 9150548936441364922432) (lf 56630151012419) (lf 56630151012419)) (node (lf 1859683) (lf 1044946173351772168) (lf 1859683) (lf 1859683)) (node (lf 3473755) (lf 127556637884486) (lf 3473755) (lf 3473755)))) (node (node (node (lf 221195) (lf 963864887586111532) (lf 221195) (lf 221195)) (node (lf 62125695672361) (lf 8634031084182186917932) (lf 62125695672361) (lf 62125695672361)) (node (lf 130305886822541) (lf 8634058123372137234508) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856897103) (lf 828747003898052630) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12013707411) (lf 981894675969933319) (lf 12013707411) (lf 12013707411)) (node (lf 2039993) (lf 8265105215404137693238) (lf 2039993) (lf 2039993)) (node (lf 14295916739) (lf 8855473106447699329120) (lf 14295916739) (lf 14295916739)) (node (lf 16712122552) (lf 7305658338692754096160) (lf 16712122552) (lf 16712122552))) (node (node (lf 4093812749) (lf 1117021359777448042) (lf 4093812749) (lf 4093812749)) (node (lf 1597507) (lf 8412697184591615311930) (lf 1597507) (lf 1597507)) (node (lf 6510321755) (lf 7305604282303086018568) (lf 6510321755) (lf 6510321755)) (node (lf 3162411) (lf 7453376409769309945894) (lf 3162411) (lf 3162411))) (node (node (lf 26940786663433) (lf 1053958868151468072) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486466157489772093574) (lf 9150620994035402981440) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1603345245797105700) (lf 7453178237092054122508) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3424615) (lf 7453376426261984362564) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 129205167022243) (lf 1117021358502264872) (lf 129205167022243) (lf 129205167022243)) (node (lf 128106595131529) (lf 9150539933640156676168) (lf 128106595131529) (lf 128106595131529)) (node (lf 1044962122311188646) (lf 1044931879968833548) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 253969) (lf 1008906378532012039) (lf 253969) (lf 253969)) (node (lf 1466419) (lf 7822257256844736544822) (lf 1466419) (lf 1466419)) (node (lf 13893198023) (lf 8412697198885266473044) (lf 13893198023) (lf 13893198023)) (node (lf 132506722107568) (lf 999900282413105174) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 10256777031044682629126) (lf 963886877550231636) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362575931) (lf 8634112154473037873206) (lf 4362575931) (lf 4362575931)) (node (lf 5839151127) (lf 792721503199559712) (lf 5839151127) (lf 5839151127)) (node (lf 3318163) (lf 792724797103849508) (lf 3318163) (lf 3318163))) (node (node (lf 14966579355) (lf 1035927976698888232) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021381) (lf 8043681241621995257920) (lf 55531042021381) (lf 55531042021381)) (node (lf 12913153249393488019486) (lf 7305658325498614562824) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3506491) (lf 7453376411968333201450) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 11068316686594672508940) (lf 8412553061706957799468) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 129206375243971) (lf 8634085142770878251080) (lf 129206375243971) (lf 129206375243971)) (node (lf 1117020816129425608) (lf 6125012668180596998164) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695903) (lf 954865384644313146) (lf 1695903) (lf 1695903)) (node (lf 1507506) (lf 8855301946572114755638) (lf 1507506) (lf 1507506)) (node (lf 114912858317001) (lf 8486484176279750525014) (lf 114912858317001) (lf 114912858317001)) (node (lf 1859795) (lf 7453205266386399789082) (lf 1859795) (lf 1859795))) (node (node (lf 101165808402580) (lf 1008923973335646294) (lf 101165808402580) (lf 101165808402580)) (node (lf 11732417495893667069982) (lf 9150449853951027707962) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 8120885333) (lf 936845487368699952) (lf 8120885333) (lf 8120885333)) (node (lf 3162383) (lf 12348932132) (lf 3162383) (lf 3162383))) (node (node (lf 2617548835) (lf 963875879145439272) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167502018) (lf 8265096213702441074752) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 53332689952801) (lf 7453340364479616499720) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391821) (lf 1044943977012838448) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1630343) (lf 131950455947304) (lf 1630343) (lf 1630343)) (node (lf 4228243495) (lf 7822320301741961707564) (lf 4228243495) (lf 4228243495)) (node (lf 121510062301387) (lf 8412670172889455689804) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906726117) (lf 909828289731313684) (lf 15906726117) (lf 15906726117))) (node (node (lf 11879456909) (lf 954868683447631936) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 8486421108292781178934) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8855446076609906966728) (lf 8855446081551400173658) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16712130775) (lf 1044942876024799258) (lf 16712130775) (lf 16712130775))) (node (node (lf 981886983751221386) (lf 1035951068658057312) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1441187619047702560) (lf 8265096210403906191418) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 122610379350219) (lf 7305577260705321746440) (lf 122610379350219) (lf 122610379350219)) (node (lf 3522845) (lf 7305703377987562766374) (lf 3522845) (lf 3522845))) (node (node (lf 1368103) (lf 1080973869248479272) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 8634058116775067467840) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504023779) (lf 1044957168468213768) (lf 15504023779) (lf 15504023779)) (node (lf 3408225) (lf 111063023337546) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1269899) (lf 1116987273641295879) (lf 1269899) (lf 1269899)) (node (lf 91880723694654925561987088) (lf 8265105209906579554348) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8707854109071898132620) (lf 8486511192379956658252) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503521126143666798638) (lf 792716001010810902) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 12013756563) (lf 1008916277022687304) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487963) (lf 8855401025763917086774) (lf 33539064487963) (lf 33539064487963)) (node (lf 14430134419) (lf 9150621013826612281444) (lf 14430134419) (lf 14430134419)) (node (lf 1007709) (lf 7453250305681208459296) (lf 1007709) (lf 1007709))) (node (node (lf 10478164998020239884300) (lf 837764092583575592) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 13624713411) (lf 9150566947541339553850) (lf 13624713411) (lf 13624713411)) (node (lf 6510321749) (lf 6125039683181291503624) (lf 6510321749) (lf 6510321749)) (node (lf 3309867) (lf 8191264187117543702566) (lf 3309867) (lf 3309867))) (node (node (lf 1333091880732491784) (lf 1008923970718318632) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 4899528773) (lf 7822338331533634011208) (lf 4899528773) (lf 4899528773)) (node (lf 130307766132933) (lf 7010483400919983849484) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391851) (lf 891820485741428804) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 155653) (lf 3342703) (lf 127556503060548) (lf 155653)) (node (lf 90068884478223274941366282) (lf 1053962166686400552) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436416069) (lf 8486421118188385828936) (lf 5436416069) (lf 5436416069)) (node (lf 129757943210180) (lf 6272640659568023879692) (lf 129757943210180) (lf 129757943210180))) (node (node (lf 3020005381) (lf 864791193341919286) (lf 3020005381) (lf 3020005381)) (node (lf 132503030849709) (lf 8855446056262632734764) (lf 132503030849709) (lf 132503030849709)) (node (lf 5436465223) (lf 9150621000632472748108) (lf 5436465223) (lf 5436465223)) (node (lf 202317723713616) (lf 7305658333195195957270) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 5704425477) (lf 1117002668079775816) (lf 5704425477) (lf 5704425477)) (node (lf 94905178124558541550665770) (lf 8855419040162426601526) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5704933445) (lf 9150666053121420951658) (lf 5704933445) (lf 5704933445)) (node (lf 16577716415) (lf 909828290536620064) (lf 16577716415) (lf 16577716415))) (node (node (lf 6375612447) (lf 1008900880973791272) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 9150593969139103825978) (lf 15235342531) (lf 15235342531)) (node (lf 761933) (lf 7453205256490795139080) (lf 761933) (lf 761933)) (node (lf 3178801) (lf 127554489794598) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 8633913991695749628042) (lf 7822239236948668891180) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1044945627757707400) (lf 8634040106774604464200) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835916005) (lf 7453340366678639755276) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1187975) (lf 1035927978913873974) (lf 1187975) (lf 1187975)) (node (lf 3959840787) (lf 8633913996089433210934) (lf 3959840787) (lf 3959840787)) (node (lf 44535523156041) (lf 8634085149367948017748) (lf 44535523156041) (lf 44535523156041)) (node (lf 974899) (lf 1044942875756363798) (lf 974899) (lf 974899))) (node (node (lf 10805764245) (lf 1008922874092453972) (lf 10805764245) (lf 10805764245)) (node (lf 499757) (lf 9150666024534118629430) (lf 499757) (lf 499757)) (node (lf 122609976631495) (lf 792724802137096230) (lf 122609976631495) (lf 122609976631495)) (node (lf 3383707) (lf 127554489204772) (lf 3383707) (lf 3383707))) (node (node (lf 4362346527) (lf 900822184887795752) (lf 4362346527) (lf 4362346527)) (node (lf 125908377182403) (lf 8855337980866691924032) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101321423) (lf 7453250292487068925960) (lf 15101321423) (lf 15101321423)) (node (lf 3375425) (lf 855785096081817648) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000375941) (lf 94567060045864) (lf 10000375941) (lf 10000375941)) (node (lf 96768634470540) (lf 7379562415175108132908) (lf 96768634470540) (lf 96768634470540)) (node (lf 129207314768067) (lf 8855464086054305038408) (lf 129207314768067) (lf 129207314768067)) (node (lf 13355992209000575549514) (lf 6272613642368306118676) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 2214731789) (lf 1008908580441292858) (lf 2214731789) (lf 2214731789)) (node (lf 34638307680279) (lf 8043681236124437119030) (lf 34638307680279) (lf 34638307680279)) (node (lf 132506252353743) (lf 8486511197877514797142) (lf 132506252353743) (lf 132506252353743)) (node (lf 958565) (lf 828753601236353050) (lf 958565) (lf 958565))) (node (node (lf 3959676955) (lf 1080981567373705302) (lf 3959676955) (lf 3959676955)) (node (lf 12953575583) (lf 8265042167208377647162) (lf 12953575583) (lf 12953575583)) (node (lf 8120967253) (lf 15570763899) (lf 8120967253) (lf 8120967253)) (node (lf 3326223) (lf 936857579513495588) (lf 3326223) (lf 3326223))) (node (node (lf 15235080355) (lf 1053947873035026472) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172896167501956) (lf 9150539929242110165056) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 123710025113761) (lf 1044942874816839688) (lf 123710025113761) (lf 123710025113761)) (node (lf 3424597) (lf 909831590682116158) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9740205152082650513412) (lf 819749699509993516) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12819243183) (lf 8486403088396713525292) (lf 12819243183) (lf 12819243183)) (node (lf 121509793849485) (lf 8043744298613848326220) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177901) (lf 1044943975133790228) (lf 16175177901) (lf 16175177901))) (node (node (lf 14027071633) (lf 1026926277485690944) (lf 14027071633) (lf 14027071633)) (node (lf 1515703) (lf 8265096208204882935862) (lf 1515703) (lf 1515703)) (node (lf 8855446076609772716176) (lf 9150621008329054142554) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16577781975) (lf 909811794506760218) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111373) (lf 1117015862219309152) (lf 1812111373) (lf 1812111373)) (node (lf 106115691323553) (lf 8043744288718243676218) (lf 106115691323553) (lf 106115691323553)) (node (lf 120410684874907) (lf 6124994647185017716744) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227941) (lf 909828290939273254) (lf 3227941) (lf 3227941))) (node (node (lf 88859811120685952352403462) (lf 1053954470104891432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023060679) (lf 8634085138372831739968) (lf 127008023060679) (lf 127008023060679)) (node (lf 15504007363) (lf 5682272791614206427148) (lf 15504007363) (lf 15504007363)) (node (lf 3391845) (lf 1044942878440718398) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286739) (lf 3482023) (lf 8191291226307494019142) (lf 286739)) (node (lf 129204361732267) (lf 1053965465221333032) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912455614661) (lf 7896161336625625464904) (lf 114912455614661) (lf 114912455614661)) (node (lf 61029808136231) (lf 1044926382410612748) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552868493) (lf 918834388870463542) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030833297) (lf 8855473077860397006892) (lf 132503030833297) (lf 132503030833297)) (node (lf 6375989323) (lf 8265105231896812109908) (lf 6375989323) (lf 6375989323)) (node (lf 132507057856721) (lf 828759098526138390) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1220741) (lf 981896878281670732) (lf 1220741) (lf 1220741)) (node (lf 105015911276715) (lf 8634085132875273601078) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510330671253) (lf 747674512212148236) (lf 121510330671253) (lf 121510330671253)) (node (lf 1818814) (lf 1044942876427452448) (lf 1818814) (lf 1818814))) (node (node (lf 6375596055) (lf 900819985864507432) (lf 6375596055) (lf 6375596055)) (node (lf 42336097181763) (lf 9150620990736868098106) (lf 42336097181763) (lf 42336097181763)) (node (lf 15101305045) (lf 101164196855816) (lf 15101305045) (lf 15101305045)) (node (lf 3408183) (lf 1044931881982099498) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 8633895976193365557292) (lf 26941055131661) (lf 26941055131661)) (node (lf 50033081294923) (lf 8412697192288196706376) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835915977) (lf 7453376395475658784780) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1302667) (lf 1080963975456096310) (lf 1302667) (lf 1302667)) (node (lf 1466515) (lf 7822284278442500816950) (lf 1466515) (lf 1466515)) (node (lf 62127843418185) (lf 9150611997831264501844) (lf 62127843418185) (lf 62127843418185)) (node (lf 811091) (lf 7674755344256643710998) (lf 811091) (lf 811091))) (node (node (lf 12416458903) (lf 1053958870366240852) (lf 12416458903) (lf 12416458903)) (node (lf 35738356244511) (lf 7896071256936496496698) (lf 35738356244511) (lf 35738356244511)) (node (lf 999917328870719638) (lf 936839990213214246) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3260681) (lf 882802288551657508) (lf 3260681) (lf 3260681))) (node (node (lf 10625756967207516225552) (lf 1008908577555300392) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125908377215173) (lf 8043699256020504772672) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967070879) (lf 7674638242969750470664) (lf 14967070879) (lf 14967070879)) (node (lf 3522881) (lf 7453340386469849055280) (lf 3522881) (lf 3522881)))) (node (node (node (lf 73735) (lf 116557292929064) (lf 73735) (lf 73735)) (node (lf 129754184654988) (lf 8265006130714777223212) (lf 129754184654988) (lf 129754184654988)) (node (lf 8634058123378647646346) (lf 9150620998433449492552) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 129207851638955) (lf 909808493555646484) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288473609) (lf 1080966174479351866) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 8633977046484216512566) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 132506252353741) (lf 8486529212276024311894) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121147479) (lf 828755800259641370) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107389979) (lf 1008926172627337306) (lf 6107389979) (lf 6107389979)) (node (lf 12819292335) (lf 8855337977568157040698) (lf 12819292335) (lf 12819292335)) (node (lf 1794139) (lf 7305541231908302716936) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 127557308121124) (lf 3293463) (lf 3293463))) (node (node (lf 55528088969251) (lf 954873077803057192) (lf 55528088969251) (lf 55528088969251)) (node (lf 56630151028807) (lf 8486466149786613104704) (lf 56630151028807) (lf 56630151028807)) (node (lf 1013431976714698912) (lf 1044943974328483848) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3359067) (lf 127556503666756) (lf 3359067) (lf 3359067)))) (node (node (node (lf 900799099506311300) (lf 954857688062918700) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1450033) (lf 9150503889449974857772) (lf 1450033) (lf 1450033)) (node (lf 121510062301325) (lf 9150548943038434689100) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856929895) (lf 909808495971876884) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1812127763) (lf 954873081225707592) (lf 1812127763) (lf 1812127763)) (node (lf 16711622839) (lf 8855392018564662329398) (lf 16711622839) (lf 16711622839)) (node (lf 6107619411) (lf 8486529217773582450784) (lf 6107619411) (lf 6107619411)) (node (lf 206716307161204) (lf 909815090625413152) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 6241345549) (lf 1080990363735162982) (lf 6241345549) (lf 6241345549)) (node (lf 106115624272032) (lf 8855401027962940342330) (lf 106115624272032) (lf 106115624272032)) (node (lf 990912328639266970) (lf 7453160220494521352200) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260711) (lf 7305793449980110340134) (lf 3260711) (lf 3260711))) (node (node (lf 8486322024707295297670) (lf 981901273039798312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7896134315035445444742) (lf 8855464081656258527296) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8634112179769926238370) (lf 6272586616372495335436) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3539301) (lf 8191264200311683235902) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 999910175333400650) (lf 1335429)) (node (lf 102816082649251) (lf 1117018059967332392) (lf 102816082649251) (lf 102816082649251)) (node (lf 128106595147913) (lf 8486457146985404858440) (lf 128106595147913) (lf 128106595147913)) (node (lf 135805324288199) (lf 1044928581433901068) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 918828891648401546) (lf 963870385144250422) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1080961229026328720) (lf 9150666019036560490540) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14027448523) (lf 8855401042256591503444) (lf 14027448523) (lf 14027448523)) (node (lf 132506990739664) (lf 855785094336987158) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1237015) (lf 1053954472319729740) (lf 1237015) (lf 1237015)) (node (lf 104466155454618) (lf 8634103147273783115830) (lf 104466155454618) (lf 104466155454618)) (node (lf 990909030104334484) (lf 101165405528090) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3227907) (lf 8191264183819008819232) (lf 3227907) (lf 3227907))) (node (node (lf 14966595743) (lf 981884780365135912) (lf 14966595743) (lf 14966595743)) (node (lf 55530505183301) (lf 7527172407557188288576) (lf 55530505183301) (lf 55530505183301)) (node (lf 1826911) (lf 127552475922440) (lf 1826911) (lf 1826911)) (node (lf 3391803) (lf 7453340383171314171946) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3473789) (lf 4630585349) (lf 4630585349)) (node (lf 33538393350181) (lf 7379535393577343860780) (lf 33538393350181) (lf 33538393350181)) (node (lf 113813212455107) (lf 9150566955237920948296) (lf 113813212455107) (lf 113813212455107)) (node (lf 9150666052579048063176) (lf 909804097925365772) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1433735) (lf 864793392365174842) (lf 1433735) (lf 1433735)) (node (lf 12550824099) (lf 8412580088802280210486) (lf 12550824099) (lf 12550824099)) (node (lf 101553310987325458780586000) (lf 9150666041026793046100) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023651) (lf 6272613645666841002010) (lf 2023651) (lf 2023651))) (node (node (lf 12416360585) (lf 1117009265149542484) (lf 12416360585) (lf 12416360585)) (node (lf 34638576148511) (lf 8486367067296275890234) (lf 34638576148511) (lf 34638576148511)) (node (lf 9076798001593970114710) (lf 101166881923120) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195149) (lf 107764488110116) (lf 3195149) (lf 3195149))) (node (node (lf 15101075617) (lf 900825483422728232) (lf 15101075617) (lf 15101075617)) (node (lf 117111747289221) (lf 9150503900445091135552) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843297) (lf 909828288926007304) (lf 1843297) (lf 1843297)) (node (lf 3260743) (lf 7453376415266868084784) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122439) (lf 126453166161960) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 8855301941074556616748) (lf 3154468903) (lf 3154468903)) (node (lf 12249052440094493458500) (lf 7896161338824648720460) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1062978719843958954) (lf 7305703368091958116372) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 5436219409) (lf 1116994971498381370) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091735) (lf 8043699250522946633782) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085524113) (lf 9150666042126304673878) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986667575) (lf 855785094605422618) (lf 7986667575) (lf 7986667575))) (node (node (lf 837756402512576650) (lf 1117012563684425818) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738356260913) (lf 9150503897146556252218) (lf 35738356260913) (lf 35738356260913)) (node (lf 104576584825608357357961242) (lf 5903624711100845686792) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3391773) (lf 7453250308979743342630) (lf 3391773) (lf 3391773))) (node (node (lf 10773096719422698307588) (lf 1026930672914726952) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 56630687883331) (lf 8265123235300205346880) (lf 56630687883331) (lf 56630687883331)) (node (lf 6913040483) (lf 909801898902110216) (lf 6913040483) (lf 6913040483)) (node (lf 3490139) (lf 936859785516154954) (lf 3490139) (lf 3490139)))) (node (node (node (lf 352267) (lf 981879286095626284) (lf 352267) (lf 352267)) (node (lf 62126769446957) (lf 8855392013067104190508) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707854109071898132676) (lf 8855419052257054507084) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 61030076833871) (lf 7453178242589612261398) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14161191059) (lf 981894675969933323) (lf 14161191059) (lf 14161191059)) (node (lf 16711688377) (lf 8412679167994082541622) (lf 16711688377) (lf 16711688377)) (node (lf 14295916691) (lf 9150621011627589025888) (lf 14295916691) (lf 14295916691)) (node (lf 1007723) (lf 7453232291282698944544) (lf 1007723) (lf 1007723))) (node (node (lf 10478164998020239933460) (lf 1117024658043895920) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 4765294659) (lf 8486484160886587736122) (lf 4765294659) (lf 4765294659)) (node (lf 6241869909) (lf 7453178234893030866952) (lf 6241869909) (lf 6241869909)) (node (lf 3195179) (lf 7674737338654227218470) (lf 3195179) (lf 3195179))) (node (node (lf 26940786647049) (lf 1080980466318344232) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486466157489704943750) (lf 8855491103254022799424) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13134604253569890156580) (lf 6125039685380314759180) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3457383) (lf 7674737355146901635140) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 6862972516324592599178) (lf 1117024657037197352) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 128107132035209) (lf 8043744296414825070664) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076843046387410583718) (lf 855785093665898508) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 385041) (lf 1008906381149601846) (lf 385041) (lf 385041)) (node (lf 3959873587) (lf 7896044233139708969014) (lf 3959873587) (lf 3959873587)) (node (lf 14966972619) (lf 8634058127770183745620) (lf 14966972619) (lf 14966972619)) (node (lf 974965) (lf 7305766419586253045782) (lf 974965) (lf 974965))) (node (node (lf 84023517546408279781031942) (lf 963886877818667092) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094124077) (lf 8855473083357955145782) (lf 4094124077) (lf 4094124077)) (node (lf 6376054855) (lf 909815093511405600) (lf 6376054855) (lf 6376054855)) (node (lf 3350935) (lf 101166210138148) (lf 3350935) (lf 3350935))) (node (node (lf 12819095703) (lf 1053942375476805672) (lf 12819095703) (lf 12819095703)) (node (lf 112713432342723) (lf 8265042170506912530496) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025195735) (lf 7453232278088559411208) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522875) (lf 7674755355251759988778) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630683653) (lf 100064886702087) (lf 4630683653) (lf 4630683653)) (node (lf 11068316684945203691532) (lf 8486340038001930223660) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 129207314784459) (lf 8855446071655795523656) (lf 129207314784459) (lf 129207314784459)) (node (lf 1117024664621465800) (lf 6272586620770541846548) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1695919) (lf 954865384912748602) (lf 1695919) (lf 1695919)) (node (lf 12349489300) (lf 9150449851752004452406) (lf 12349489300) (lf 12349489300)) (node (lf 123709085573325) (lf 8634058128869695373398) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859763) (lf 101165404815386) (lf 1859763) (lf 1859763))) (node (node (lf 101165137297544) (lf 1008923973604081750) (lf 101165137297544) (lf 101165137297544)) (node (lf 11732412989545260630046) (lf 7527172404258653405242) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510272585) (lf 127555160940592) (lf 6510272585) (lf 6510272585)) (node (lf 3211535) (lf 891817184522125348) (lf 3211535) (lf 3211535))) (node (node (lf 2885984291) (lf 981890277923356712) (lf 2885984291) (lf 2885984291)) (node (lf 7822338331541218279556) (lf 8412670166292385923136) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6510223393) (lf 7305793433487435923464) (lf 6510223393) (lf 6510223393)) (node (lf 3490125) (lf 7674755358550294872112) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122313) (lf 131950724382760) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 7896107278036934131756) (lf 7449468967) (lf 7449468967)) (node (lf 130306155323595) (lf 8486457149184428113996) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726093) (lf 7453340371076686266388) (lf 15906726093) (lf 15906726093))) (node (node (lf 14026940557) (lf 963875882433953856) (lf 14026940557) (lf 14026940557)) (node (lf 9076626847213796245654) (lf 8633995060882726027318) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8265082710607389065360) (lf 9150593986731289870426) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16712130743) (lf 7453376403172240179226) (lf 16712130743) (lf 16712130743))) (node (node (lf 8043618172539877081226) (lf 1053965467167572064) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11806208975238779502624) (lf 8486457139288823463994) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 122610379350171) (lf 7453151213295266594824) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178785) (lf 7453277330577507614758) (lf 3178785) (lf 3178785))) (node (node (lf 30239724216359) (lf 1117002666804314152) (lf 30239724216359) (lf 30239724216359)) (node (lf 113812943986883) (lf 8855419045659984740416) (lf 113812943986883) (lf 113812943986883)) (node (lf 15772459235) (lf 6272559594774731063308) (lf 15772459235) (lf 15772459235)) (node (lf 3440993) (lf 127557308973136) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1400971) (lf 1116987274648551468) (lf 1400971) (lf 1400971)) (node (lf 91882494582086001678942224) (lf 9150548925446248644652) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8707854107422429315212) (lf 8634085144969901506636) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503521126143398363182) (lf 101165136379926) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14161240211) (lf 1026930675532202056) (lf 14161240211) (lf 14161240211)) (node (lf 33539064422427) (lf 9150548930943806783542) (lf 33539064422427) (lf 33539064422427)) (node (lf 14698569923) (lf 9150639028225121796196) (lf 14698569923) (lf 14698569923)) (node (lf 1007677) (lf 7453277327278972731424) (lf 1007677) (lf 1007677))) (node (node (lf 1302559) (lf 864785690750451752) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 8412724206189379584058) (lf 14161584323) (lf 14161584323)) (node (lf 6510321741) (lf 6493974564656153624584) (lf 6510321741) (lf 6510321741)) (node (lf 3326251) (lf 1044946175365038118) (lf 3326251) (lf 3326251))) (node (node (lf 1400875) (lf 1026938369496236072) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 7896125307828606435400) (lf 40136939708425) (lf 40136939708425)) (node (lf 1062977070778040516) (lf 7453205258689818394636) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3441003) (lf 7674755369545411149892) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 286725) (lf 3408241) (lf 7674755370644922777670) (lf 286725)) (node (lf 90068884532267570048622602) (lf 1117012562409111592) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535120437257) (lf 8633995070778330677320) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 6494001588452941152268) (lf 1892455) (lf 1892455))) (node (node (lf 5167751181) (lf 900819990092513334) (lf 5167751181) (lf 5167751181)) (node (lf 132504104607919) (lf 9150593961442522431532) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376005711) (lf 9150639015030982262860) (lf 6376005711) (lf 6376005711)) (node (lf 202317723713584) (lf 7453232285785140805654) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1220755) (lf 954875280248963148) (lf 1220755) (lf 1220755)) (node (lf 94905178124558541550665754) (lf 9150566945342316298294) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5704818709) (lf 792708309462679560) (lf 5704818709) (lf 5704818709)) (node (lf 2015454) (lf 999900283084193824) (lf 2015454) (lf 2015454))) (node (node (lf 2080595991) (lf 1053936877918584872) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 8634103149472806371386) (lf 14161633475) (lf 14161633475)) (node (lf 15101305051) (lf 7674566185375712411656) (lf 15101305051) (lf 15101305051)) (node (lf 3211569) (lf 828759099868315690) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 7896026213243641315372) (lf 1417261) (lf 1417261)) (node (lf 1044949476249747592) (lf 8855401035659521736776) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 128108608659657) (lf 7305793435686459179020) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1302673) (lf 1053942377423388726) (lf 1302673) (lf 1302673)) (node (lf 1499315) (lf 9150422830154240180278) (lf 1499315) (lf 1499315)) (node (lf 62127843434569) (lf 8855446078252865290324) (lf 62127843434569) (lf 62127843434569)) (node (lf 1007715) (lf 7453376400973216923670) (lf 1007715) (lf 1007715))) (node (node (lf 10134659209) (lf 1026937272601968724) (lf 10134659209) (lf 10134659209)) (node (lf 1564735) (lf 7379562422871689527354) (lf 1564735) (lf 1564735)) (node (lf 135804653068487) (lf 855775196920397862) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178761) (lf 891806189405683748) (lf 3178761) (lf 3178761))) (node (node (lf 4362346513) (lf 954865381221548072) (lf 4362346513) (lf 4362346513)) (node (lf 117111747322053) (lf 9150485886046581620800) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101321375) (lf 7231916385199915925512) (lf 15101321375) (lf 15101321375)) (node (lf 3408193) (lf 891813893100847152) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 102263909990440) (lf 13221601413) (lf 13221601413)) (node (lf 129754184655018) (lf 7527136367765052981292) (lf 129754184655018) (lf 129754184655018)) (node (lf 8043708269824413548682) (lf 9150611991234194735176) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13355992209000575549482) (lf 828750302298767380) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 3288473613) (lf 1026922978950807610) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 8265042165009354391606) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085556937) (lf 8634085150467459645526) (lf 123709085556937) (lf 123709085556937)) (node (lf 958549) (lf 7453232287984164061210) (lf 958549) (lf 958549))) (node (node (lf 6107160603) (lf 1080981567642140758) (lf 6107160603) (lf 6107160603)) (node (lf 12819325111) (lf 8412616119798322495546) (lf 12819325111) (lf 12819325111)) (node (lf 8120868937) (lf 127556637384774) (lf 8120868937) (lf 8120868937)) (node (lf 3162391) (lf 936859778536783908) (lf 3162391) (lf 3162391))) (node (node (lf 12013887651) (lf 1080969471201902632) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 8043744292016778559552) (lf 1630279) (lf 1630279)) (node (lf 123709890896033) (lf 7453376393276635529224) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473749) (lf 891820490707484740) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9740205152083120300038) (lf 837764098019508268) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11745452199) (lf 9150485875051465343020) (lf 11745452199) (lf 11745452199)) (node (lf 121510062301381) (lf 8265105227498765598796) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676941) (lf 7674755343157132083220) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027202705) (lf 1053947875249963072) (lf 14027202705) (lf 14027202705)) (node (lf 16711622839) (lf 8412670160794827784246) (lf 16711622839) (lf 16711622839)) (node (lf 1728595) (lf 8855491117547673960538) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 1044949473094664218) (lf 16577781943) (lf 16577781943))) (node (node (lf 4093861909) (lf 1117018060974129252) (lf 4093861909) (lf 4093861909)) (node (lf 106115288670369) (lf 8265105217603160948794) (lf 106115288670369) (lf 106115288670369)) (node (lf 999920078253867210) (lf 6493929528659879837704) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162407) (lf 127555698212902) (lf 3162407) (lf 3162407))) (node (node (lf 819750800901554310) (lf 1080976068271767592) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 118211393151171) (lf 8855446067257749012544) (lf 118211393151171) (lf 118211393151171)) (node (lf 15504007331) (lf 7305586270103599759372) (lf 15504007331) (lf 15504007331)) (node (lf 3424613) (lf 7453376422963449479230) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539313) (lf 1044949476047454278) (lf 77978150488493595035746308)) (node (lf 102815948431523) (lf 1080987063388209192) (lf 102815948431523) (lf 102815948431523)) (node (lf 128106595147973) (lf 8043735289215570313288) (lf 128106595147973) (lf 128106595147973)) (node (lf 13208400242012121219110) (lf 828755799320117260) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 774698310208405636) (lf 954863185621057590) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132504104607889) (lf 9150620983040286703660) (lf 132504104607889) (lf 132504104607889)) (node (lf 7449731147) (lf 8412679184486756958292) (lf 7449731147) (lf 7449731147)) (node (lf 132507057856689) (lf 7305703369191469744150) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14295408773) (lf 1008918475777507404) (lf 14295408773) (lf 14295408773)) (node (lf 105015911276699) (lf 8855446061760190873654) (lf 105015911276699) (lf 105015911276699)) (node (lf 120960574963908) (lf 792710508485935116) (lf 120960574963908) (lf 120960574963908)) (node (lf 16510599358) (lf 7453376406470775062560) (lf 16510599358) (lf 16510599358))) (node (node (lf 10805829787) (lf 918834384642424872) (lf 10805829787) (lf 10805829787)) (node (lf 55530505150531) (lf 8855491099955487916090) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101305037) (lf 882780298319003656) (lf 15101305037) (lf 15101305037)) (node (lf 3424567) (lf 909828291207708714) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 33538124898341) (lf 8855256905078282829868) (lf 33538124898341) (lf 33538124898341)) (node (lf 50032947060803) (lf 8486484168583169130568) (lf 50032947060803) (lf 50032947060803)) (node (lf 136905372803301) (lf 7674737324360576057356) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1433739) (lf 1116992771199516679) (lf 1433739) (lf 1433739)) (node (lf 12550856883) (lf 7896071254737473241142) (lf 12550856883) (lf 12550856883)) (node (lf 62128917192781) (lf 9150621005030519259220) (lf 62128917192781) (lf 62128917192781)) (node (lf 811059) (lf 1044946174291296278) (lf 811059) (lf 811059))) (node (node (lf 12416376969) (lf 1080980467862077524) (lf 12416376969) (lf 12416376969)) (node (lf 35738356211759) (lf 8043645209526441345082) (lf 35738356211759) (lf 35738356211759)) (node (lf 1108007568553951382) (lf 127554489901094) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293449) (lf 891809487940616228) (lf 3293449) (lf 3293449))) (node (node (lf 15100813471) (lf 1053944574500093992) (lf 15100813471) (lf 15100813471)) (node (lf 117111478853765) (lf 8265060184905422045248) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967038159) (lf 1044931879700398088) (lf 14967038159) (lf 14967038159)) (node (lf 3547567) (lf 7305793455477668479024) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 117656804573224) (lf 188423) (lf 188423)) (node (lf 3288719403) (lf 8412580083304722071596) (lf 3288719403) (lf 3288719403)) (node (lf 8634058124478159274122) (lf 8855491107652069310536) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 129758144512202) (lf 7305658332095684329492) (lf 129758144512202) (lf 129758144512202))) (node (node (lf 5435957257) (lf 1116994970222804999) (lf 5435957257) (lf 5435957257)) (node (lf 11437512780695877238806) (lf 9150485880549023481910) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709085556881) (lf 9150611998930776129622) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147447) (lf 7453250302382673575962) (lf 8121147447) (lf 8121147447))) (node (node (lf 85232590957989897410068490) (lf 1026940571136852058) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819292319) (lf 9150485882748046737466) (lf 12819292319) (lf 12819292319)) (node (lf 52232909840411) (lf 7453115184498247565320) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 127558247759908) (lf 3326231) (lf 3326231))) (node (node (lf 55528357404707) (lf 963880277192015912) (lf 55528357404707) (lf 55528357404707)) (node (lf 56630687899719) (lf 8634040102376557953088) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709957996704) (lf 7674755336560062316552) (lf 123709957996704) (lf 123709957996704)) (node (lf 3391835) (lf 909835988728627270) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1138699) (lf 954857688331354156) (lf 1138699) (lf 1138699)) (node (lf 35737416622121) (lf 7896161321232462676012) (lf 35737416622121) (lf 35737416622121)) (node (lf 130306155323533) (lf 8412697194487219961932) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856929871) (lf 5903651740395191353366) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10134659219) (lf 954873081494143048) (lf 10134659219) (lf 10134659219)) (node (lf 1581241) (lf 9150539923744552026166) (lf 1581241) (lf 1581241)) (node (lf 14430150867) (lf 8634103170363527299168) (lf 14430150867) (lf 14430150867)) (node (lf 16712122600) (lf 127554086535200) (lf 16712122600) (lf 16712122600))) (node (node (lf 2214764557) (lf 1117019160485757030) (lf 2214764557) (lf 2214764557)) (node (lf 106115624206496) (lf 9150548933142830039098) (lf 106115624206496) (lf 106115624206496)) (node (lf 999919527894007962) (lf 7674521149379438624776) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309863) (lf 7453367402570055188518) (lf 3309863) (lf 3309863))) (node (node (lf 26940786663461) (lf 1008922871206674472) (lf 26940786663461) (lf 26940786663461)) (node (lf 8486430125394151096454) (lf 9150611986836148224064) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 828747003226963980) (lf 1876069) (lf 1876069)) (node (lf 3359079) (lf 1044946176975650878) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1597573) (lf 3473779) (lf 1597573) (lf 1597573)) (node (lf 129204361715875) (lf 1117019159478976552) (lf 129204361715875) (lf 129204361715875)) (node (lf 128107132035269) (lf 8634031099575349706824) (lf 128107132035269) (lf 128107132035269)) (node (lf 1108013067185963206) (lf 828759097855049740) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 918828891447050372) (lf 981884783385329718) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1080969475564880016) (lf 7084387493895012302902) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14027448519) (lf 9150548947436481200212) (lf 14027448519) (lf 14027448519)) (node (lf 132506990739632) (lf 891813891356016662) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 47832447049751) (lf 1117004866834595916) (lf 47832447049751) (lf 47832447049751)) (node (lf 104466155389082) (lf 8855464076158700388406) (lf 104466155389082) (lf 104466155389082)) (node (lf 120960574849172) (lf 909811794976522266) (lf 120960574849172) (lf 120960574849172)) (node (lf 3260675) (lf 1044946174962384928) (lf 3260675) (lf 3260675))) (node (node (lf 10671579287) (lf 1008906378532012072) (lf 10671579287) (lf 10671579287)) (node (lf 55531042054213) (lf 7822320312737077985344) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690034775) (lf 6494001586253917896712) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440955) (lf 7305793452179133595690) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 7822257251347178405932) (lf 26941055082509) (lf 26941055082509)) (node (lf 129206509478091) (lf 8412724213885960978504) (lf 129206509478091) (lf 129206509478091)) (node (lf 1117024664621465828) (lf 5682272796012252938260) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1695879) (lf 900822189115768890) (lf 1695879) (lf 1695879)) (node (lf 12550824083) (lf 8486367065097252634678) (lf 12550824083) (lf 12550824083)) (node (lf 101553901283135817486237712) (lf 8265123247394833252438) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023635) (lf 828750302701420570) (lf 2023635) (lf 2023635))) (node (node (lf 12416458889) (lf 981902375571374166) (lf 12416458889) (lf 12416458889)) (node (lf 96111964126363120197550110) (lf 8633941019886220738618) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510272597) (lf 855780694075883568) (lf 6510272597) (lf 6510272597)) (node (lf 3244301) (lf 111063023042596) (lf 3244301) (lf 3244301))) (node (node (lf 123708011454609) (lf 918839882200645672) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907840311429) (lf 7896161332227578953792) (lf 125907840311429) (lf 125907840311429)) (node (lf 6510338129) (lf 936849886690279432) (lf 6510338129) (lf 6510338129)) (node (lf 3293511) (lf 7674737344151785357360) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1237127) (lf 128651921014824) (lf 1237127) (lf 1237127)) (node (lf 4228243499) (lf 9150449846254446313516) (lf 4228243499) (lf 4228243499)) (node (lf 12249052438445024641036) (lf 8043735291414593568844) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 129207784521898) (lf 7453277320681902964756) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 9731940489) (lf 918839886428602432) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841255) (lf 8265060179407863906358) (lf 105015642841255) (lf 105015642841255)) (node (lf 132505178546321) (lf 8486511200076538052698) (lf 132505178546321) (lf 132505178546321)) (node (lf 2040055) (lf 909828290133966874) (lf 2040055) (lf 2040055))) (node (node (lf 981871590588432522) (lf 1026943869403299936) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35738356162593) (lf 7896161328929044070458) (lf 35738356162593) (lf 35738356162593)) (node (lf 104576584825608357357895706) (lf 6124985639985762959368) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3440925) (lf 1044928583178731558) (lf 3440925) (lf 3440925))) (node (node (lf 88255274378863047984037892) (lf 1035937872303685672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687948871) (lf 8412697187890150195264) (lf 56630687948871) (lf 56630687948871)) (node (lf 7181475939) (lf 8191291192222633558024) (lf 7181475939) (lf 7181475939)) (node (lf 3318163) (lf 999910180299456586) (lf 3318163) (lf 3318163)))) (node (node (node (lf 614411) (lf 1008900883591462956) (lf 614411) (lf 614411)) (node (lf 35737416572945) (lf 9150539918246993887276) (lf 35737416572945) (lf 35737416572945)) (node (lf 8117504253868195217548) (lf 9150566957436944203852) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 61030076833839) (lf 7305631311597431685142) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10403111059) (lf 981894679258415176) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 8486466144289054965814) (lf 1531963) (lf 1531963)) (node (lf 14698602707) (lf 9150639026026098540640) (lf 14698602707) (lf 14698602707)) (node (lf 1007707) (lf 1044926383752790048) (lf 1007707) (lf 1007707))) (node (node (lf 10478164998020239933452) (lf 1117024658312331376) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 5033746499) (lf 8634058113476532584506) (lf 5033746499) (lf 5033746499)) (node (lf 6241869901) (lf 7674539163777948139528) (lf 6241869901) (lf 6241869901)) (node (lf 3244331) (lf 1044943976341749798) (lf 3244331) (lf 3244331))) (node (node (lf 1333091880732508196) (lf 1117009263874179112) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1646665) (lf 9150639008433912496192) (lf 1646665) (lf 1646665)) (node (lf 1603345245796859940) (lf 6272613637970259607564) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3539303) (lf 8191246189211708604484) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 8633859947400709554314) (lf 6863008545114027376684) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044949476249747652) (lf 8265105225299742343240) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1108013067185733798) (lf 882806691430170636) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 647185) (lf 1008906381418037302) (lf 647185) (lf 647185)) (node (lf 3691405347) (lf 8043618185729653817398) (lf 3691405347) (lf 3691405347)) (node (lf 14966972615) (lf 9150566961834990714964) (lf 14966972615) (lf 14966972615)) (node (lf 1007735) (lf 7453340372176197894166) (lf 1007735) (lf 1007735))) (node (node (lf 14429905047) (lf 981901276059746388) (lf 14429905047) (lf 14429905047)) (node (lf 499771) (lf 9150620988537844842550) (lf 499771) (lf 499771)) (node (lf 6376054807) (lf 909815093914058784) (lf 6376054807) (lf 6376054807)) (node (lf 3449251) (lf 882796790993436708) (lf 3449251) (lf 3449251))) (node (node (lf 14966579351) (lf 1080963973643681832) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853827) (lf 8412616123096857378880) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025195727) (lf 7674593206973476683784) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211583) (lf 8191264189316566958122) (lf 3211583) (lf 3211583)))) (node (node (node (lf 9463472261) (lf 102263909990407) (lf 9463472261) (lf 9463472261)) (node (lf 11068316686594672459788) (lf 8633913990591875072044) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 120410416439491) (lf 9150593976835685220424) (lf 120410416439491) (lf 120410416439491)) (node (lf 1117024664621449416) (lf 828747003763834900) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 7600842271574581133446) (lf 963872583899070522) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1458324) (lf 7527172402059630149686) (lf 1458324) (lf 1458324)) (node (lf 132505178595533) (lf 8855419057754612645974) (lf 132505178595533) (lf 132505178595533)) (node (lf 1728691) (lf 891797393312612378) (lf 1728691) (lf 1728691))) (node (node (lf 101165808402568) (lf 1026938372113596502) (lf 101165808402568) (lf 101165808402568)) (node (lf 12953575611) (lf 7822320309438543102010) (lf 12953575611) (lf 12953575611)) (node (lf 8120967255) (lf 127555160989744) (lf 8120967255) (lf 8120967255)) (node (lf 3244303) (lf 909831583300042788) (lf 3244303) (lf 3244303))) (node (node (lf 2886000675) (lf 1008911876090232872) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 8486457142587358347328) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738600452128) (lf 7453367386077380771848) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3342673) (lf 909823889134665776) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9740061023700435124228) (lf 136348502523944) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7449600047) (lf 8043681230626878980140) (lf 7449600047) (lf 7449600047)) (node (lf 121509793849541) (lf 8634031101774372962380) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906726061) (lf 7453376399873705295892) (lf 15906726061) (lf 15906726061))) (node (node (lf 11879456905) (lf 981890281211904064) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651826838) (lf 9150503894947532996662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8855378520966094717072) (lf 8634103167064992415834) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023655) (lf 7674755346455666966554) (lf 2023655) (lf 2023655))) (node (node (lf 2214813717) (lf 1053965467436007520) (lf 2214813717) (lf 2214813717)) (node (lf 1441187618913386528) (lf 8634031091878768312378) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 122610245066955) (lf 7674512142180183867400) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244321) (lf 1044931881713664038) (lf 3244321) (lf 3244321))) (node (node (lf 56628540153895) (lf 954875276826345512) (lf 56628540153895) (lf 56628540153895)) (node (lf 118210990497987) (lf 9150566950839874437184) (lf 118210990497987) (lf 118210990497987)) (node (lf 15369789635) (lf 828743704692031500) (lf 15369789635) (lf 15369789635)) (node (lf 3490145) (lf 15570763886) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1663115) (lf 1116987274916986924) (lf 1663115) (lf 1663115)) (node (lf 91882494649641645491191824) (lf 8634058105779951190060) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8707854109071898083468) (lf 8855446073854818779212) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503516619794991923246) (lf 891795194289356822) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7748434236364146507923) (lf 1053952273296474184) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576115755) (lf 8265123229802647207990) (lf 34638576115755) (lf 34638576115755)) (node (lf 14698569875) (lf 9150666049822886068324) (lf 14698569875) (lf 14698569875)) (node (lf 1711434936395464764) (lf 1044931881311010848) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 2214846491) (lf 900814488306286632) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 8486511182484352008250) (lf 15235326147) (lf 15235326147)) (node (lf 794717) (lf 828750301493461000) (lf 794717) (lf 794717)) (node (lf 3391789) (lf 909818391576526886) (lf 3391789) (lf 3391789))) (node (node (lf 32438613270563) (lf 1080981565829988392) (lf 32438613270563) (lf 32438613270563)) (node (lf 5436416071) (lf 8043699260418551283784) (lf 5436416071) (lf 5436416071)) (node (lf 129757943210210) (lf 101164465291276) (lf 129757943210210) (lf 129757943210210)) (node (lf 3457387) (lf 1044946177378304068) (lf 3457387) (lf 3457387)))))))
set_option maxRecDepth 524288 in
private def p32156 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x59477a81331ca1081e066804d04a602842cc811a83cb0b1c8938e74823b0e343b4838d00e6062408e8f5d1eaa382c1298301045a44bc103411d831201cc028825b225636ac7c58e911c320c040df80ed018600bc10487770eea206c41587150e921dac39e800f023a0794050913986e60f4c28c8607090244de7da913580b60fd2895c25b031201cc8959133860206fc898c209225f1dd4415879f067944ae12d81890ef73a2c6d281f322550e367b48fad1db23e546dd8e9f1c4a01441288073037e07cc066818701da00bc116820521b21ddc3ba877b0c0e206c41587d70e2a1cac39e87870e72003c03180a104fa02241c683c9225b129c7f18fe7081a3faa3b4cec71aea3b446f98ecf00a2096c0f98071045a1da287dc14f21f6082219dc82b0f3e0cea895c0cd000d44a632f8248a1f743ec3a8512780e6014412d82c71d2235b47458de903e6033418081bf005e08243bb881b0e56017a892cf65058e3a62891c0e9023144860c880bea23f0f9429850e5a1ca082288ec62b00d9446e20a806ca233039c24b80bea22f13a4822511581ce126405f47338e6602223d8c7b10e4d444e40787af0f5a0d7a3d9c25521611e2603e8261017d112e03f844a8e7f0a3405f473b81421e2408d400981421cec39f882910361c9c3d9806100120f62227c07f089d1d7e033875f035944461638006a21f00bc044510da1be1dda87ac04d006606f487a82088e8b1d14050510b809a046a884c3a30c05433639d80a0a16b42d40f150b9a2120282409c83110261aca3b7c693052d1d3602681f10066017a19bc301066d00361bc83ec800f01343a687d70ede0784006800721711d36026872f0e9a4332884c7410f4320043d050bf801e028485f8712a20f1f5c3bd47338e660282882c73d01411cde86f8736a20703b408c42038602080a880c57309da165c2aa50ff80ea080a87ec32104e20d7a3cac8310f2943ee4008778a1f306d42e850f790421ea238ec71d0f7d43d63bd800f0fae1c62879c26303cd43c6376907d8dfe207c418882e8ee320343b847cf90621f3a3d2d0c90eed1e4e3c9883b0f49208641188208e871d0c05047c390621f0a13dc77320fa09ea3b4c1bf0ed242c2877c3590e4b1c943c950ed81b2202a875c4eb208943a606b90d2a1cf0814872c0a1217e1dd2871c8290ee5438640d876a8ebf1d7c86fc81b0e55436e02881f321b5437641d8792a1971dd4865827ca1b700c402f473590561cd2822c6b30dfe411440850b78d6642dc3f150d980ea01440df90cf0ed308143b490d790561dd286ac051219d1cce39d88290e65434e03c803f011d1ee63dc871d81421c743a250d18e7e02823b3c767219f06fc0f150cd80be001408c50cb90561e1a864c81b0e911e263a4881b0e7d1c6e38d8788901701e440550c790521d1a862c04f0066032c02f90af814242bc39350c3830e0462860c8290ecd1ec641487b0a17f20ac39e415980f6056285ec0a7052142ee3a588010ed942e608c805f0e8e20a439350b790762042859c07d216541ce03f90728ff720c43fd50b58ede028438d8742a16709a4110415d80f60572858c1bf03c1057607b815ca15f20a439d480b808a023a390c68708331c84405404380861062856c0df052942ae03d815c8f230e9c2c8850e8e471c8c3c850a98386071436047a58f4a0d6a853c14d02e91c7e410871f0f520d62852c26d06b1427e15382bca05f1bfc2df909f105d1b7636e902e85d71b7417586f28e4b1c943d250a386b60b34850c7a50f1720ec3c5509f90621f6a84ec58b0e05426e0ef82ca902b2054359509989a21a623e2c8230f89425e3e6883b0ea5425636b8708a12703941b850918faa1f843cd508f90761f32846c6290ddd422e0718290a1131c7c3c782cca10f1554842c6b30fa2208c40a5083a1061b02143c28f050e02fa841c025004e17b2272c2690439136e26d80ab09c9420619f83148a670e04299507f80fe126c1c0844ea0fb20a43c247b587fe3732000c009000a000424283ff0a420f6408d87b50c2b20043a546138c261854360507b85520aea83cc0b1016e00aa83bc6ff0fce208c419507580b6126c1f65073893a113a838c0f50a0141be2c7847aa0db1ad435d852ea0d706542d950698b1e11fa833c0a5016606e2832c055083a01b2831c66b0e05418636b86f2a0bf1264271505d852e02e40dc505b80aa106c036505981c60d9c14b453380fe126c223452d8a661adc29650578b8e1c0a82ac5c10e05414e03f837b20a5103624b805b081a0de41f7504f892e413a20cc05501c21064036505388b212542235051892e104c1f6504f8826138a826c6bf0575412e37f8359105e20c43d350498aee1bdc21890478aa61bfc3e69045907620b2821c1c10439410636186ed0be640fe40f87e590621f9281ec23920771bfc3c0880d106940e633590378b1e1c0a81ac6f70aee10c42ac50338ae61552818c4c109aa02fa817c2ed0de540b607e8156a0571aec35b8616999340ac653853b199140ae29f8545192940a6191831f1671409e191832514a913d627984f50055409613a868aa0471be414e832906360c12810c1c104ce07b280fc5730dee165c2768552a03b15f422a501ba03614fc2a08b9ca0372e642a48bc8a0334064561854915e5406629f8541158d405e25684b11901) (ReplayFast.packedGroup 6 0x208e02d911890370604885481580e2443a406c25521b11ed620587b480bf013402f4065809a0192030c04d00c1019e02680668c931bd432446478dea191a322c6f50c89155e37b85568aa71bdc2a945f58d8a17d20f0c05103c102260388088840b01d410243db80a60f6a1ecc05307b1078e02881e28237013c08d4119809e0462402c4af203914263638508841301d410446ed8d861bb2182c6f90609156637b85588aab1bdc2aa48038dee40ca185c6f906150c2637c8308860f1be418345f78d8a17da2f8c6c50be117ce36285f29003208c40a47f390461fca3c7c8230f1d1f9e41187e68fc320c441747bb90621eea3bfc8310efd1d5641887548e2b206c38a476590361d923d7c82921991c4641487108f5b1ebc3d6479d8f5e1e723c1c7af0f051d6e3d7875a8fbf1f843ef47d58fc21f523e4c7e10f911ef63f087bc8eb31f843ac47ff901a1ffa3fac80d0fe91fa640687e88e3320ec38c47f990761fe23f7c83b0fdd1e8e3d188048fb31e8c3ec47cb8f461f2a3dfc7a30f7d1f5e3eb88028ec320043b0471390561c4a3b1c82b0ec51bfe41c86fe906720dc37f482f905e1bfa416c82d0dfd206641a86fe902f20cc37f46b390321aca408c8170d651c6640886b2801f1c6400747178e2e003a38ac715001d1c4e389800e8e231c4400747b380a21eca695c0ed009e430a3e6c05921e51e7e37b91008db71b6c37944e580fa13923c2c05b20a11e06070904e888f01fc223409780f2025a049c0790125079e02c81e6889301fc224444d80fe11320f6c05903d907a602c81e883d701640f5422580fa089210ec07d0439087e03e821e844301f4110477b80fa410a111c07d04450fbe02d83ee8247015c091409180f20242047c079011d025603c809480db0154036477580f640b20abc07b02ad055603d815482b701ec0ad43f180b60fc21f9c05b07e50fb602d83ec8ee71b64846476b870241d208ec0592041018e08e80630ed63c2476c815f1cba04a47e2427b84f608123b5c12d1f891d7e0b08efc8e571ddc40d872b0ed11d766ae81651a9d018e08e80631da23ea40968efd0e83057c0948e5680c704740318ecf04a63bec0af8e5302523e3a39ec5bd08161d7a2ccc5e90055094e0968f8e814320343c040638e8204743ae873d00c635d40508e4302523b5a031c1bf00ea094c02b81890602018c104877510561e7c3b581290b323c123b5c3010312094c3bd473d9d8e3bd40af8e5102523d92050c0cd037e01d412990db0e4e20a43b9820504523b02031c25300ea06fc18082090eea20ac39e877710361dac395871503120144075815f1b0a03340f980310142433c00780630902181c1b983cb07ee0fbc787477b8b32392a3aec07504a61d0408e875d037e04b4092877b10361ddc10483011dad1dee3958db51cb61da606690da8ecf11bc82b475d823a04b47b247518cce1c0a3a0c74102391d2e33582468e8304ac3a047498e9205840af8de28e9337f40b28e4a8e831d043a3c12f1dad1d06097812706773c140f2c15f1cb5047608e81e51ed23eb476c8f951d3e09fc784833b02c238921aace5d026a3f1219dc03f01ae3b640df80ed030e01cc128805100aa0cdc102877710361d240368fef082a046c2908fe6866f035c3a8427f826e3f120f2c1e51da23d747c58e9100e60624180825b037e0b1c89841e583ca09fc19b8ecf1c2615340b08efa866f0cdc73a8de91d3204dc0b08e78866f06fc03a825303160b1c1aa83371be63aec1168357040a0cec3ba4337858e062c0df807500a2094c18082090eee1dd440d882b0ed61e7c858833703de0d5c7764355871a0b1c0c581bf00ea094c180913084ff3b1c705816102ca3bd40988e5083cb07941aa8ecf1d1606240398051007e035c1298055040e1d1c3a5882910021d743c287410a9a3bec0688357014206b4869822704fe12a40368fa1083a3e722a6c1371f1d0d561aa8e75058e062c0df82530ece206c2a68ed68ecf01d406b8777040a1d4611390d28a9b01443a4912307eb04d4721438d826e3b5a1aac1bf00ea094c18082090eee206c3a482071d3204dc73c815f026a38e2103c18900a20b1c88141e59d8e3a1c02781891eaa0c0412987690eee1dd440d882b0e921e7c8819125026e166477a411d823a3da47d68ed91f2a36ec74f8187019a06fc03981f304a201440f290d9040a181c3bb8775103620ac395873d0f0e017c03380a104fa00d41e6912c801b014400683f50e4e181c4148766801b017c033803507ee00347f141e584523cfa0a7c07321f5047608e81e51eba3d546ce8ec71d0e094c03a8301031203b43a8814f040e3bd41ab83550eea20ac3cf833886ab01d4129838c840f15e42a680cd009a01d41298d2b0102068c3b487770eea206c415872b0e921cf43cf820701423dec240811b0a3213b483585530b8a1f347bc83391076102c1aa875300c200c40bd42078eea20ac39e877710361d24103476980ea0e323a8c30100ea094c3a888010ef20e3610481bd1e450cf685c833c83cb096c0f29125058e39d47488d6d1d1601cc0c48301037e08243bb8775103620ac395879f071a39e42ccc35706710e36066813321b638e20f2c25b03ca35d47688e75019a07cc0c5800683cb096c03981892266062412d877b1f1504761c6811d224a07947638e0b02c2)) (q (ReplayFast.packedGroup 6 0x3b3c039825100a2104c77d817f0ed21c9c86c87ae88270334767807304a2014486c812d1d16061c7d64005801e43ec6c98004849f03740d6c46d01210016007800521e900e686e882c800b00e488090fb08261d94094804502fe037486280d101ba06fc028824f00ea081440690750eee435c303868121be4324882805f00ce1204002803507ee0f3426f846b1d463fcc3b6881a807343ec0078d93001e43d425380d90072030405380a921f60144127807500c6104c0bf91031cd61c9c396872f0f5e42c43b0871b06a606b2399c73308160d4c03390b10e4d440e8108f46807300e475d44a7a1f6003c2538d9383de07cc6c944a7801e43d488090fb0826129c0228764894f440c09490c502fe03440df8051049e01d4102880d094e1ddc86b86071d5a437c864910501da019c40d8481079a0fdc28c83f3200d440e0bf80d1037e014488190c5094d440e0af8e66a203003c01c90f59aea40847604e6b8816019a253c24f00ea081483a877721ae437c88284a700cd1d96810815f1c99003e87a90f30eca01d412790fb00a206fc73581371d7604d40978e43066e39d4074820503021ddc88390c9023614642908edd0f0a0dcc760803b001d39ae3b2803f01ae09ec0368135083a057c73550fb85023b1a3b2c76521eb3b4409b81351dfa057c72b4fbf89123efa3b2c76521e73b3c09b81351df6436e0af8e52a1b312247d150d38f3a1aca3b2c03f01ae1d947638edf00a206fc0368137025e3aec73a8181066e03541278075040a435c8828ee3090a105476e4765849e01d401f80d7050209ec02881bf01a204d43b28d1f82fe435c68f9104a08703441278075040a435c8828fd5090a3f3c20a8fd88e97079413d441384f60a0420980d701ba373c068817f037e014412780752066410a209c28104f61d2c20950438e86441c82182048827104c06b8e6c8827104c736c15f1ab9104e0df824f007e04bc3b280d102fe014412780750eee435c86490e1220a435424086071a3e057c71c80ed023614642908e5f08260fca68fc15f1cce1224736427b850209ec01c4d1d86f244d2395ce2102ca396a13dc1ef1dda09ec0f78f3684f707cc0f781371b2505a6154831880730a040df824f00ea018c1938039019a1cac0b48d1d1a3e37f4116820504f6441c39c88150b0a05ac83550cf891238d2858c1bf2182438c0f0820905860bdc1a841698e5600e40668281037e093c0b481331c4208b401790b082d31cac01c828102d2433a6f1c529226905a606681bf00a2093c03a812d02d208b46f18de901d600c43b481870e4e1ebc86390c10e22120408d90d506e614642908607226a38b2867c1bf049e388472d822d0ed24434102474b808a023c3a580908e571cac01c90211dd93c6678984891e311cae01c872b050143361bc83eea19703643b3840b1fa91d9686282048e57408479b902101b203340df8051049e01d4099812d02d23934740822701d61da40188187011e1c9c38887af002e011c86390c109023d0408d90d506ea146430391351e8505a606681bf049e42d4102872b1c9900e601c80c702d237f46a780c7026e38820b4c03901aa026c14081691b0a3c4c77681bf049e01d411482050eee3c148648051026a04bc7258e7901d600ec08d87150a3214841b987851e1d05a614081690ec94316113808e8ecf02443b381b89a8717140dc4765837e1d946a18d5c8ecb093c6c982290eca08123c3c497226905a6098833702d20a021ebc46f012505b6370870682d306fc12782050eee4324406860701aa026c0288075025604dc72d8e991faa3cdc075803b0236147c29087150a323f5c7e78373093244d201cc281037e01d403183270f0e00e468e8d1f1bfa08b40b6827a807306fc028824f00ea05a46a7822d101a08143038777220e43243ae81251ada061c076811b0e8614641eb84811b8e44d41b98379001e00e46df416d82d605b483550b98f5a1bfa0b4c131064e04dc710822d037e01d40b4827a8f0f1e1c85c8d85026a3c1285cc1311a8704cc6da4787850206fc3c38d851a860cdc83ac24f219608126a1d0e9037e01441278075044e203410291071a861d0c0c38e79025e3c126a1c6731e311e1e1408d431b6a1e1c821c2291b2540ce2448dd49a8319743814787837e01441278075101a081486b91070f0e09f40968d6d030e1d0c3398dd48ecb1ddc3b28d409a870cdc14081bf049e08143bb90c9026e00fc06c8e5b01d63f64095806d1d3210540c3811b0a423f3a6a0c03b03a905a6191835b1a82350c72d87a702d21f82140d0331dea0a0483a90431b3942be8478552850340cc77a90af217236720d6c1ad09520a0285cd0b904523c8a861c379078142e612780d11e4642d60de803321630814886805ea15f40cc846cef520eb3d9409a815f1ca141ae37f87ad06b541760998f64a0a3163c0dc504f86fe0df43605033a03a3674819904383ea3c8a819d01d1b3a4084791502d8dc2168c3835021849e00cc11481bd040a1ddc3b281d4a03b04dc7b24fe383e23cc27d6d0af0ed120ee3de88328edb14641f9473d89c61d9c26f42df8f661db430a8d2a85b30b6435c82de8e67013439e427b849e09ea038c0710e6520e602890b4906f01d487a483583024312101c075040520c6071905c905f0604891482b80aa4472414c05b2235) (ReplayFast.packedGroup 6 0x57c10482431aba1ddc86b8045219244140488207090235b402b80bf033e37442438dcf06ab11b4381433984aa06fc3a5883504aa06fc03a805121d2089c10290d7220a0ce41aa805500f2120405f81bf04aa43a411382050eee432401f80910ec20a5c264806c8ec3081c3b0819f0eda049c2438e6902be3c523b0c03f1d5a121475388291d5d0ce60df825521d2089c10287790f4220d41a9833906ab3c240af835486730954180833887eb0cdc0028255037e01d402883f51b76353c180818900f208243bb90d72192441410384811ada015c89043f5800a09540df83f51c4a0c0410487772192081c0958de887eb09540df90e9044e08143bb90c9025604dc7e282071d310f560c481871d3d0cde0028255037e000419b876507aa36ec6c2830102be08246ae87772192081c6b681291b690f5612a81bf00a20f541fa874b8ec238921fac83500ea43a401f83f5044e090c142806d0f02081418b8653083a435c882874b06023fc42488fe68e972cdc5c081a91e2d0f5612a81bf00a20f543a58e3087ab20d412a81bf00ea0144874822704860a1410283170ca61ddc86b90c9220a1db41ea881a906b06240bf8f08903712247f88301171e12a45c0476d9fd63c4c103815f1d5a049c733476584aa06fc14184111c4a353c3b0c7490602049c1048de90eee1d7e8648206882343a40478d85008a39b219bc00104aa06fc028875f066e02e40dc85c50e190fd601f806d098e024219bc0b90372000403a83370e960f546dd83f51ba90f562da90e9007e089c121806d012208141fb84510b1e1df423a87bf082212d4244848520150cde0008feb1b9e38c41ea8301025604dc12182d9224a0c5c19b475f85060d9c71090e91b691d2e03a8e251c6a0fd61808189091243921eacdcf21d238c21e4c6910e05080e07184dd09be1a4482b40059d8e0014705816102ca3bd482e8e50809b415c26e40058002036c1ea8d9d009a3b1c0398f551e4606f47b28f7d000a3bd40bf80cb02be3944022808f044e080c1328361052e1a4c7bf8f7904b2122487342038002036c76380051dea057c7288045011e089c1ea8d9d019605fc7918f6500663d540de804d00e63da412b830104061ddc86b90df2192441403083c901da0fd21e4c3f709023d5441b837307923dcc1f6851910360fd60948e86800b0f546ce80011e463df47b28f55037a036c03c8ec700e60d9c3998f79019e0fd47b48265032604b482c829103723a1c3328227030e03b47bf870304b2163c0028741802202421facf23037a095c18082090eee437c1fa473381b61a4c41882990b8e1c5e121870287eb3c8c019806107ea102c7bc441b83420d4220ac5910e051036331870287eb0fdc06d83671efa1a4c14b8831017a171c39643d59d8e407484643378ca62a92140c26503424452002c04f040a1ddc86b90c9220a046c240851f000a02fa13dc5e30ca903462778790800b06847bd4001800a00047d4406381de048a000c00500023e3a016d04f0781003e2ee86548003001476b800102c209ea000c0051dae0014710827b001e00140318001005a36d201ecffd219a401a016c1f302fe0344128802d0152029c06e87331fa900b60f981e5008a05fc06890c50079000601f80d704f605fc0028281005a01b40938e991fb2107420a8fd500023f3a01ec1bf00ea0944028820520ea203486b91050ce63f6a016c03f01ae0014016803d00da3f6420d8fc8850300141fa83d504f6003c002833705010fd6002874a87ab049c74c428180a2034403a817f04a206fc10290d7220a12043bb90c901da046c38a851907a20dcc7e7878520860fb2016ce5b000b00140168f5d1da238643af8f8b1da2386409b8dab018600bc0b28e5702523a440c38fe3081900b6002800f04a200b406883d51d9e37cc0df822d040a1ddc86f82811be605bc1fa43d587aa1c5c0b081f32042380239ec6810c711c5e0b08e128c2b05846a743d5834605846a780c7826a1d22016c00f04a200140168ecf1be63aec0df822d018e08143bb90df026e0a066ba81f3005e017a016c00504f6384c77d81650266394a007cec705023d52002c063001e00147ae8ed11f1636ac1ea8efd0c2a3ef47f180cb02fe01cc0168717081b01cc076873c805b037412a81bf00a200b401a8fb108d6024c1138205101a1ddc86b860721be44142068067079a3ed239ec255037e014402f8727218e43043d78711023644e486a4615819605fc30a87178e823a4230acfe301da01cc30a80331e61185612a81bf00a2017c39390c721821ebc388811b21aa120424283730a321d821eaced11f1604b40998e911cae00c47f183d48827185438b43d580e6061c20980ed06c6064c12a81bf00a21cf40328727218e430485887110236435405e83730a320f543b0c607226d1cf63b080470e791cb6253872c8ec30364048846b0e7b10247d8472d81b21cf2253c68d0e05104e12a80511f7a033c20980610e4e3efc3d7441388163ef2002c00f00c600147aa8ecf1b4a094403981f3019a104c72981291d16061c07681331df63ca402881bb0e9a00cc41a87270e521c4c24090c721820dcc08d81e30a320f5430391351f35104e767841302be3bea209c4131f3a037476780cd00e60944028819306c604b474581870ed21c9c3d78fa30926350c7cf4413819a))) (q (q (ReplayFast.packedGroup 6 0x1ddc7e2875f1d310b566ae815f1b09075673c815f1c71031e72e815f1e11019e16382de800f00140008007018e0fd47c784811d9e019c72981d51c2605840998efa83ab394c06d80451e5206ec019874d0e521d8c0ea40679d9e019c76780db00f200c402f8727218e03ac1b0826505aa057c7458efb030e046c0c981b90a3e14847cf8f9b0b4a016c05f43f5800e3e3c0038005018e00041fa848183e23ca21facecf1f2a062412d91111d160fd4709816509010fd67ca83f51d9d12060948e5287eb096c0c491111d160b5606d812d1e523bec0dd80330e9a057c3948e530ec601140eac08f044e07520f2c2a70575031e0038da521e63e3a033c1651c25001e0028001018e019c003417d81ce1dba033c067079a019c76b826504aa0d84760874d03ca1c9c0be90b083cb099412a807500a21d3439387af2162206c0d08ee080cf019c0bf818705aa07c40f28f3687a3127c89a42d585aa019c79b817f02fa099412a874d0e4e42c41b28f0485ab019c0c3817f02fa099412a836121621c9c3a681e59d0204b4776406784aa06fc028806703ca38847ec82d501c61de216ac26500ea0f443a19107040a089c16a829087a3099416a82970d263f542448fda85ab0d943bc41e587a2029c07382d503ca05841fa42d586c2099403a874321a2441c3eb90c90412081417b822705aa0d4414982c30d0234ac33d8eb087eb039c0718f1887a30d84132807505220a5c11382050eee435c88390df220a1ce424083d1005e20540308451094a05941fb83f502c23c4c3498f1687eb04cc1018e6687a338cc34981e5a19e38c2033c3d104aa019c39381bf21c6081411383f51e0a079406d880a8927015c0ce80be87eb019c3938255037e438c102822701b609941b0829080cf09943a6806706c23cda1e8c26504aa0d940c983d10e4e42c40f8806687a30d94132874d00cf036c12a81bf00ea014414882971e92089c34982051e8e1e047a54007800e3b64033818303163aec1aace75025a3b5a033c0c7000e00040028355079a37cc12a81bf00ce08141188ec086ab3b641aa83cd07a21c9c3a68ec087a309540df90c121c61ecc19a820886ab3b641e68255222239d406d825500ea014476090b50e9a089c3938095011e43043d7801721aa181c1e88edf08de0d521e8c481090a121c76e8de31dc10f360f88ec0801b1b842d1870a800f0014063800703e200320cfc19f025a1caa0cfcde902ca38e2006cf3f04aa06fc18082090eee43241038e81001a3cdc776815f02523932006c12d1e6d001e063800504aa06fc0038189033e3894017800c833f062441a8255037e067c8768e5d0062003602f872721c605141044007800a031c0038255037e00340338209060238940b28e5d024a0584784406784aa01d4028877721ae437c870910500be019c86a8481006a00bc1fb83cd0c0e38a48668e2c801b0014063800707a23f141e88255033e0034784815f025239721eac65d0ca90f4e8508358801b015c12a81bf00ea01448768e5d01d600c402f872721821ebc38890d509020dcc1e98fe7001a3fc429484931fd90f4612a81bf00ea014418082090eee435c86f90e1220a1d3402f806721aa120401a83f7079a181c7a090cd1e85001e12a81bf000e3a7c18082090eee437c3a68e80800f09541ea8007058e03b479f8255000e0b1c0df807500a200cc3a68727218e43043d787110236435424083730a320f4430391351fcd067e11390b51e7d031e0028001033e031c6ba87470ece037c02a826504aa06fc03a8051096e0a44113820521ae4414240838d10363b840d083f50f41206e2498ee48f43390c75d80bf00f205bc6f94767830218561c68eba896f0d8476b40c7818e037c06d80e30c29031e06384b71ada1d9c6da4781a1ae12248824767825235740af812d1b0912de6da84b71a9e1d940b08d848ecb04cc3ae44b786c212dc6c2818704aa06fc03a80510822057c11382431aba081402290d7220a40cc3b0cdcf049f093c38144b7830e099412a81bf00ea014425b8761220912de0c9807904ca120481980bf1b9e00443b340c7896e1d94063877982c23c12063c081018d1d9609b874b82ca04c472d44b78eca12dc3a581270e910b560ce826506c20b541a8476d8cb2194a3a5c19d04ca09540df8051025e3c140bf874a896f12dc0638e20896f12dc3b6826504aa06fc02884110e96089c0d082050eee432474c80ed0236147c7eb44b7807e099412a81bf00a20d8409a8291052e01b411384b704091db60bf81871cf112de3be87bf07ee1a0401f8075012211442648d1f1cf23c4c0c384b70e96121c0d08f148ecb04ac0c98265026e3a6412a81bf00a2061c3a58e208ec30a4486b822704091d2e02a807500f243a405f82270902439a0cfc001033e037c06d80e31aea185630a8d84833f00140cf8ed91aea1d2c6f9838d1d760fd40b78e428e970e3475d8255037e43a411382050eee43243a587478e8e39d23a5c051058e20bc72183f5826a3b5a0cfc005033e0cdc19cc08104aa06fc0b087491b0a3c2418082090eee432410381271cf10cde0408255037e059413f8dbb0eba0c0410487772192081c0928d6c84ff09fc12a81bf060208243bb90c9040e04ac0988e38833f00040028255037e01d4028833707ea20d419c8dbb1a9e361418080790822) (ReplayFast.packedGroup 6 0x127c1f9478189361e0241ac199062209a41a8429986221392149c29901520a4a414c3231655208e2ea85f290371634381480d8b1a143a405c4f70ad11ece07881548f630c9c1b643098dfe1e7418447a589e2143a3d0c6590e051e061c083ee878b1f9c3fe43bb8776005c1e2477d9032106434547798d7a180a379c2f30de51dd62c484f10a211dbe31885fc8ecf0aa415f476585de0b023b0c11f0dd214d23afc3ad0ebb13bc289474d875a145a3a5c4d30ba11d2640c87ff0c911d1e27785108e7f0ecc30147398dd2047c16d47338bba193a395c58b087a159a38bc75910651c46374811f0a5d19ee2f0802a8cf31a842f84615871617c22ccc5e10bbe00aa2a6c6b70acd12de2c38702894b163c6a04493850a1cfa240c6cd0dd90b7e2ba82de883b43dc1ad4411894617221fac5a10e0d0f5e1098650879b15c438143cb85520c4a1c6c28b0d310e16193870880eb01dc03a833686e70cfc384436590421ff21aac323067706a40bb43398932136405f43378bae192216fc4eb0ab10b562c5856c84ff183c3fa881084af011c04842538896113c1bd9068849f03946a142438bc6193a104c03507fa0f6c103c7b100c1078620184091f5d075601f8090835701ec2d285a1017e067e00c8156831f065c07b8154825715843ba41198aba1704075c5b3018f1b84384409f83160b1c08c409d89ee161c2ce8566813703c404cc18f02a9003e32d800e80cf05540ac80fd0acd01962f5859880bb1b8c383403b8b461722003c38507061b02002c07504ae0c04872400180020014003809d007601746d280cb019e3bec7ce8ecf1e520194132836502fa3e82032c1f103763e5403282531d15019616382072176078202ec03b00ba019409a8f8e80cb3bec86d8ece80bb153401dc007013602740608005000200ec06580cf0186017475d8edf1be6019472180450356093a032c3cd00f200c4032826506ca064c41190b11dba1c9c04c40659db20d5416380e90f6642ec08c405d800e00ec06180cf01960274002800100ba37f4718806502663882032c0651c4a0d94132817d1c6501960df830104121ddc8648207033d0176003803b019e032c04e8005000201740638067013e09940228365032604cc8588f370e4e00cc8658064818f07c47768f371e8e3d241b3873280cf0174003803b019600140df809d00ce3c2418082090eee43241038e7902523c12033c1bf21da089c102877721c21ecc0928133224a3f1202ec0070076033c06580050002019c02e81f11dda09941b28f4702fa3d2202ec0cf0196017404fcf131e0a09941b0817d1e2d0176067809b013a030404f8fd500ba064c1b2826500f203040dc85c7027a124c25e87170129027e1b28265032642c43938079013e03ac0188065018e09940c9836503720a5c34884c50ca6215c05f40c787ee04b40c9836504ca06fc7a38ead05be0b0c1a882f7041220dc3bb83730806432487090070236435428c860707e1027e0c982651cce393441180331cbe0266201806480cf001c01d80cf019600140df8099013a01440338f091c963c4c18080eb006208243bb90df21c21c541b98eed03e2019486a83f70796181c0638f0e80cf00ec0028007013a019c0f88f371e7e06fc18082090eee4324103812d1d01019e003803b019e026404e80050002027c0338e5b01d600c47e281bf00a20c04104877721be438438a806521aa0dcc1fb83cb0c0e031c7e74067825a0274067809f0132019c075803102560d9c3998fee825706fc028830104121ddc86f90c921c21c54032820721aa0dcc1fb83cb0c0e3a9c063c49707dd019e72e80671c71027e0df8feb060208243bb90c9040e3ab40968fd48077001c01d8d75013e0e3475d80d31dbe00fc06090651dc5027e6f980c50c2900ee00380050002031c01d809f0256353c0628d850eca36d2095c135026209fa04fc03b013e36d413283610266361406981d51b9d027e02280c1026a04ac060809f00da10747ec41ab84860f5a01dc03b03561d720eac17d1ba506ae0d581d504ff38840628f0483ab06ac3a58e20835704dc3a4403b81360274060803b1aba0b546da819306ca03ac13281bf025a35b40dc8291044e090c10287030eee170c8648dd10a3e046a097c8010fa2154a01dc0c1025600ec19d409f9e0a034c7ea403b807e015403c8265037e026404f809b013a03041b0812f00da0a4414b822704861a0410287770efa43243d181ab0076034c0ea828102fa3abc0768d2b0236077c33c851f202900ee028803b0c563c5a0d5c1bf013a09940608291044e08143bb90c9052e01b404c809b00a22034303803b01a607542698653138a06ac50641d59d5a03b408d8521202620a4803403ba192392c73c80eb023614647258eed0076147c29087151e2a3c3c1b983d08257015403c8265032602fc1b2803f037243a4048858f048612f423a905b0d2a0a5a063c0c702020014003809d02560ce40ea8d4f026a38820eac001000a001c04e80c7020204ac0ea8db5013a04040958339024e0fd20eac0c10822090c02281351b0a034c3b0412b84fe12946da40c7800a001c04e81bf0256031c18082090eee432410381d505aa04bc19d412b866e12941fa812b1b690fd60df83f5090112960968137090306fc6dd8d6d0602081c3d2820887eb38848748227040a)) (q (ReplayFast.packedGroup 6 0x1f403d88330fbe152429f804f10ea003c49388fd127e059c277894f0f2205344898333810e37ba027c29d0afe08040938ecd1d12383c7c783350666020c0b0804f090612342df487580f201ec6fe894311fe059c2778dfb0f2237c46f748738bc6195a437c2011f252196432887510de151443c8583063e37840a68e390a7621ca43ac2ef015e00840b3887503ce219414e86cf003e01ec18f814d1ce63b141638e3a9c7b15e46fb4de1853a1be436186ff0f3a0c1c29d8327001a21ca23ec6631c790c0623e847b098e0f020afc07900fa19a4125411582be378418081149cbb01e403e828b1c85396e38082489caf1b3c3764e538dca447a728c5871bb91d0e2c687468cfb123c33e87d70e8537c604389149bd737946f582c71be1045603c807b022a378271dce3b060d39366fd85890b0e37f2725c14d121939161008d129c7b01fc03c84cd08f538763678df78d8643c26eec07f00f616842b5415f80fa38740af816102ca39120afce1d00f201f46ee815f1bed38c60a68e309c771e5c71bc8210dd937ce218855282cf01fc03d858902cd1a76193800c82df175c10084310c91059e278856c825b080476141159c760b1c71b8e6f02de379200fc12d05de02b40b381151c7a007c09185290df21b6c4598955063e0a742bc814d060e1e746f9869d0dfd37ce0b38e3d022a02b400f81230db60c7c459829d0a5237cc4aa412d9c7a04540b3801f015a048c0578351025a1b6c03d852912aa053476a412d825a04a46f04e3b80f201ec7598e3b02de37aa724c81908321a12689c6f900fa01ec1858d130071391e32f87029c87199412447998ffe1e62390c7211031390640c8e3f8fd217c271ec327015a007c06381229c63077c7644e1d80f201f403d8ded1d6a05bc71e4df98ffe191a08ac0ad003e048c08a8de3864e031a6bacd750dd91ee636786c30df20c748784147903e1bb2093c6f9063a378a08ac167003e02b40918115024e14a48168e1d022238c46fc412782ce049c3dc81469bf705344a847b9803e02b43dc81230a5215c408a831f0d861be43f086ff0f1a1e74183814d1bf622623dcc2ef0f7114a603f807b0a5138e603f8875013a21e2712c07f00fa194a70cc6bd057d37ee36782cc9bd3175c2f94d7f8df2378a0a3c12702ce02bc05683511afe221418f85710d861be403c807b0fc21e9c1ad81a31bc204a40a38ed49aff02b4057835102ce007c09180a300fe01e46fd8d7f013a06e46f08129028e01ec76a4de180f201ec6f08de89aff38646bf4dfb863e1b3c14e8df3822a38923d8c3270e15049e056801f0246205409387470f6235fc71a8e009bc3378472481651bf535fe0b3831f11321b3c14e8115015e02b403c835111be0ca46bf82cd1bc20c1c6efc7950f191ec6056801f0246049c3a38167015e1ec41a88ddf001a37e26efc01f015a048c6f9800d1bbd37ce08a814d00f201ec7208df102de35fc6f947b1815a007c09187b11c6b06d43ac4de99bd23ae23d8c1270f6204b416047b1815a007c09181270e8e059c6fc811505de1ec47184e338e46209a718c6cf053a0c7c712c14d060e42243cb4127815a007c091881502ce049409383270eb2387408886c30df237e414e8e249c5b1b0c37c8573063e3882712c31f0af238860a68039060d38760888e008eb3168c2e5417589c611ea093c12502520db408880ad003e048c40a8e19024a04a408086c302ce1be40938891110a0c7c2bc814d09d620cc3ac87d502ea15540d485950b96227a093c815024e37ce0068df29c33049400f80ad0252048c44c812711bd205603f807b09ee15b239bc02f00c21cdc40a4e01924215144a64dfd925a15144af4d7f863635fa6fcc8910a8a227a6f9c8db0a8a238a6efcddf0a8a236c19488909bbf238c194889e9aff1b3c14e832921451ee614d82bc82cf220c056801f024635fc36d88d50d9e04540b383270dda20743c582cd07b30a6c15d41738fca1f8435385f282cf220c056801f024635fc1ec86db11aa1b3c03c807b06da06d409288c50afe1ee40b98ddf02ce37ba0b9c17302d638fa6bfc01f015a04a44418123015e0bcc17788d506a235fa6f4ce4102de37c26f0c15f02c237826bfcde9116a0c8c367857f0f731b0c2a288bd0eea230437b90f087b3007c056812307b21b6c46a43d9916a220c00f80ad024602bc1a8807f00f60f64093852989ee16a42b743d9815a007c09180af06a2028c00681b8824f01e46f981470652049c46041479c3a058478041279be6051c41f851900fe01e4037832f001a23140d48df91e0a05942a78e471e0e049c2948d7f1e06030c2a4837709161ee41ec4df380f63adc76a81a9065237a600688c493e327c44ef83951399378e100882d21ba0c126eac1c703921b026e9c6c103920c626e8c0e709c1013e076804e8f5f01dc24687ae9b9f16e42de8dd69b7716dc2cd40e381c6064c05f4db58b1e11843814dab81c6065405f4d6d832635b26d2d03f0dd90b4602b82d09b3b175c2fa4d939a8602fc03d83189b0b0c8413a904a86cb0d943234d758d0e1f2e20c8824840f081c1ec47318cae1974223454b8a961f2c39842d180b614b2164c2c90d4a0b426b6c26506a1357613282909a9f1b1c8254d4380fa09a405f4d2b81f642aa39dc7130e51013e027873a9a3f179437386c0906f) (ReplayFast.packedGroup 6 0x53e00082ef0eca04440af88c7117a01fc03c8023002601f403d824b05761c04335865f0d7e15b445c83c3119623041cc84311f9101be1c585128003000402788d500de0bbc44186cf003e07fc19386ed03ba1b3c361807d00f6207c40e878b04661f8437b86ab0dea34cc6888d15059609540df818701da053a119c8cd10ce02bc051807900fa211c14a82731c2e08cc7c341ff800201bc46682ef1106219c00f80af014600840ff42a5875a10920ffc1ff108d07762bc858303b907fe13981e7052a3a347ac82c71f4901be1778001009e2354361888310ce01bc15288c51cae07fc40f84330fc201e403e8f930466388a219c6f503da232a152c00100de0bbc433807908fa22e40438e2283ff15ec2b981dd917a059c46040858b2a16fa037c2ef0002219c441801f015e028c03c80130042079c423808503ba077c464882b0c46231c0e88d8d1bfe030c73e807b1d7a01fc79b8681107e01bc0c3867d1e750216433807900fa3d4470482311e39020e0da836c80030bbc830808501060004177887f03fe163c1528ddd12a90a9643f831d053a05342bc84a51c8a25ca0ffc07900f624640438e51054a2552042c001009e0bbc041829d010a07fc0b3895510fe246403c807b010e0a960a68dee83ff25942c881ff1a8225ca0ffc16712aa15cc43f820102ce255418e814d1a250216000804f10fe0c744b28083053a1be449a86c70af602140ff82a512e6049c1938301054625c2209c6270bf90c0636985d920890a9603f807d0cba19542e985e3208a1b4c4b842a38dbe1c220ffc07f00f6139c27582d512a90216000804f05de02c4051808503fe1384152863105450a96000804f10fe07fc05880a309c207b44b9891912ca24d41808201063a1be4152823d810e08f2180c001060207b44b943018002246449a887f05de01e4011801300fa080418086610d2225a41e183991f1208dc7084301854617fc35e82ba83ff0bbc000804f10fe02144b2807f00fa07fc4bb82a3001e18c44378972854b15ec363903a8547218448c893510fe008c009896907860e640e88f3483ff246449a807f0046004c03e84af03fe25cc007896907860e647e541ff84023e42042c919126a259405880a30046004c042890482ef07442fb4105864e049a081c5d50d8a4112042c4dd077a12ac1c98fca81070004459804f85de4182000c2ef003e21940278001113e14a40418e511131020e4488583107a0c7436186f900f201bc03e807b029a13ac37f882d0eb6423c3fc82df0aaa020c4468087085e37b46f2817902ee07fc0828103082620ba041c48d029a22442c1883d063a01e4037807d00f611f42c788ad060222a410084331bda39c46898083010a063435782a50546191c3898671220911f62c7847c8a53059c2c68899029a01e403e807b1d9a37bc1008087115235044464001803e0bbc432804f0002059c29487b9103625323dcc6c3015e008403d8579029a0a7418e86f91ce61bfc3ce8307058e079c762452990ca0bbc14e831d00f201ec2948579029a344c6f782311d7914a6027800102ce25340da85288aa313bc2d186e10a5d14a638082ef015e028c1b885d10d220a52199c1b506e10006432804f05de00041998529124a1ee42bc85508f73080414e831d0f72344a294c201053a0c7403c807d0b06344c2948e0f02c206d477c4529863a0a7410085831a2605344a685290a7624f2199c865009e0bbc000833312be21d46a0891090eb249403f807d12be003c4ac80790046004c228808710e90cce43282ef000201e403d8333125a0c0448480871bde1ee60a685519bba248219ac4c70ba10cce43285830f710c0603f807d001e01e401180130cba0c020f6c6591c4900061778865009e21e42c3858f00020a7436182010ae20c7437c81270dfe344c1938783066a392a000c865009e0bbc43c858f0b0e15c4380829d063a1be403c807b000224546fd833280031b3c36180af00fe01e403e802100f6003c32a85d30bc607b40008889010e205c8228def0fce1544490894f11ff0e642f8488992124114275890c90f315c4380829d0d9e0c7436186f900fe01f449288790b162534275814d1112257c32a85d32089222614e831d1c8921e61778911010e249403f80790046004c03e807b1c1e37bc1008e4d001e256443ac3c30732387a30ac6610e0504ee218901e809f219418e86c30df20bbc00f857f0a8a013c44886ff105a059c3ad908f113205343cf889509de15fc2a488890f222234043817902ee04040d1813a809f15142da829d009e14fc48e85291c02378c716404f803e0bbc432854510ea1b0c2bf831d0df2013c40b87e70dfe1e7414e807f00fa059c43c8307029a14fc49c84ef0cae194c2e987010c2a143a43cc167064e21e40a688fe90f30c9c0b3887911ff031c29f893890f30c9c0b3801f05de21942a288750afe0c7436186f9105a423c2da80b1015e02b403f807900fa008403d879f1bc616cc38586b50dbe19540f6865d1bd6021c48548758d8615fc18e86f9009e20b4847829d0d9e16d443c816711fe25446fd879f0a9221d247fc29d016202b4093832701d703ac3864879863a1be437f8783105a01fc03d892d0402175c0938d130e320c9c0a684e712420b54484833586d6021c136823a809f15fc2da831d0d861be403f807900de)))) (q (q (q (ReplayFast.packedGroup 6 0x399409c836702f9345602d8d150806357a68ac05b00aa35546ad4cbf8b72361a03bc3f7016e029402d805700aa01dc41c8d151b660fec1e48db1197e138a68ac83907ee02dc052805b00ae015468a869309c6100c2048fc7197f032c82b813e9073016c41c840308163f4203bc077005d187e02a840307fe3762247c4091ff101de2ca83f700b61c0c09985cb122601dc7088cbf0d1e123c6a98468891f100c6c0407787ee244c02a848f07fe0bd46f58076891f0fdc489805b08d2354c17a8dea88d31654168805b00ae01546c18dcf1ad6147c49d407788063762017c0770806187c6b1807707ee016c017840908163fd46cc8fd0805f01dc2048d630c3e36dc2e083f700b600bc7fc81818e06032e05b80a508d232fc26f402f80ee358c30f8db70b82129c03b84091ac6187c6db85c50b820fdc05b80b5014a016c26f8e1f1e1600bc0f09063052900be02d80571d420604065805b00b23db412880a5016e137c22880b50096006c7fd87031c1e19ac32e846f1fe6087c713848f1f2e00bc70b4e1f814a0fdc05b84df1ac6187c03b8db70b8211a43814dd791b209d44974dc38a8214e44994dbf84da07cc4a14db787ee02dc052805b0812102c7fb9011201a389470f418b8316444203bcd630c3e0fdc02d805500ee20e46db8dc9080a36646de4db7907201541fb83ff07f637046cccd99026617426ccc01d002214346c8c58f077920e602d80551b660ffc6db40779ac6187c6e18077014a0fdc05b84df10720fdc05280b709be32fc82a48399072360602d8055108b37341fd8dc49073170425340c58cca1c0a03bcd630c3e370c6eb84cd0b8a170403b905500aa016c6c880591b3602d4052801b0cd619742378295043e35346d48d8b03de211203bc3f7016a029402c805700aa0fec6cc8d691b02363c6e281bb03021c0c70786670cd611bc6df8639052a352c03b848b0c0e369c06281ef1071375e30f84691ac641546e14d8b845a08dc6c54945928a237413a88709b870fdc02d80551b960ffc1fd8dd71b86388c712c01d0022119c28683bc9c47015402d8dcb07f6370c6ed83ff1bae0fdc05b80a51c3f129c381846909bd385e11680709c2302d4052829692171b8c4854e0f816e0294346845d09bd382600e80110782199c1de4e0189be199c31f4751803a00441e08751077934ce699895f1c02258a6b1cd3312be258c6b18e018a8e248a6b1c1110c3d250602d805912823dd26b0c40b1e89354e205900e8c3f354c02d80551ab6187c6afc40b1cc1187e02a805b1aa6398c02b861f0b8a04e230fcd331aa6187c02a805b1ab6016472783f7016e029427186931aae39526a9c4031aa5355e0f988529aa734cc02a8d611aa6355c02b80551abe04e26abc05500b2355c02d80571ac618344ad86e50c421aec2984dff8e3220726afc5c51aab0ffc6af4d5380aa358402b8d531a6637fc6aa83ff0a42357c2e2893a9bff015402b81a3027137f62ed85fe9bf71aec35a8530922324446d04df1835223a26f7c63f0c7a176c3014deb816a0294347863f0cd20a526f2c4a709c537862ea85f08c3f016c732461b8c3e1ad430d4ddd8b221d1a6c6c571094d34ce4af85490a8614f44998b6d129134562018fd29a27162c0cf4d11887a193a65fc01d0022198c33083be921b1b7c486419f8166067a5b6c6e1127125de2c487028e771cec0304915928a18a448a492d925a21324b8c2f112db1b5c378496b8cd21c0a377c6d70ddd257e179906092b3419c09f495184f20d7a104c3750411253e46e82791289250e02d805900aa366c79081f51eb5250602d805900aa0ffc2058d9a927f24fc29b854311e124fe47c8539127524e602d805709de14c2496c92903be223a493c89d12b6077c42949218b22350248ac9411126077c4274913816e0294271866309b924460f78dae921b016c02c861e9217016402b8347055e0b82484c669119b1de415d48c980b2015c15382dc918f07c46ec461d8bb61872462c05b00aa36cc0f98fa69183016402b834105b122f62a0853f1092134c429483984a220e245cc1870312428a456d0a106b522661bd8446911b1b8c38445618ac242aa444d0a903cd220e27c887987121b023cdd02d0f3521d60db84cf0b9921be07285ca90cf063c29745518e861d6409285508f371b34364879b07ea32fa3cdc6cd0d9e2bec35286c90d46219c5e8886f064e0d1c5b6831b10ea16543cd8b6c90eb1b24383479b829a0c1c3cd87d50af21552437c6c90e111f4e3ff87d290cf2bec432c3410e11217602b8055036a04e242cc81f0fca17c242ac5790dee0a740a69086908f1b7c3834787884a1e1c214483f8a22145c27983be907b0e5c41dc5d70be120be172909e90571b8c1a0870a8f730e542f8471389e217142b4809b0ee9104e2ed84128d2317542f884550f7a1faa33ec2ad02160afa2dfc57d10762012294c66d0bb21912246c3a1076200aa219c32103a209c411f427b808e025a119c07f00fa09ea0eec2ef20c2000472e81dd02be18da0eec0af0042079c0008e5d05de0774456885d03fe25b20eec00105de01fc03e823303ba215442c866d1fbd08ce00082ef00fe01f41198f931fb210cc4b586431fbd10ce03c807d0cbe092a119c00105de02bc01081e703fe3f7c03f807d0cda077445441ff83be3d9a0eec65f0ca5) (ReplayFast.packedGroup 6 0x24ec2a4808880bf0fdc00e801100be2db41de4089811200f2066c01b07f60ffc02a809f1b8201646cf861f005e148401e810107ee02d406a80cd030a17442e485a310ba0bb446e8915109e1a0413c90591b59061606a810112921d0c3a840cd80360ffc04f802f0a4204042a38473019905962d1852c819b02cc0528055003200440ab8d7702ca354404790390121027e017801b0a4200f408084830346027c2e385c510ba0b4446e832305e625242a3891b08e6144449b86b70dee15e406687b106b5033636190b8813f0fdc05b80a509ba017c49d854901130bcc4a4405f9bba34ca026d0c9023500f60178101006f015c02a813c80630354381401b805e015c00d8055020204f200dc19f006e00bc08083f7016e029402d8057003a004401e818b00363a3c2058fb71f76022426e83bd0b8a1d0c7dc82f510e1006e1fb818b033e00bc01b803100b6007400880cd003601340d6894103e609443b487270e521cbc86087630e3635840dd81e30c0e017c1e085ef03b1017e02f80a500220ecc04782270e7a09f202fc0a50e81013602d83f7016e02942358d530406013200dc05f01d2033408083f70166016c02c804b0036354c0c28f77201209443b48727218e027c7f48363049e11bc8084185803a004422c90530eea0ef200dc0cd007a00c41fb805b030a25040f987690e4e1ca486387350ec6358400d840b1c5d006e0dd801d0022006c11b845103ae17bc1df4185820202dc052801d0022022426e84df077a0efc3a1862f05ea213c45e885e8113032c05b80a508ce415c6f2401b80b6006c0448165030a089c11684691d7e0a64793446f831a1eba02fc0cd0062016c1fb805900ae3a140f9840b1d52017c75587290e5e1cd438d81ad1bce17e4228846f011117e602b805b00b23a1412880b7014a137c340827d08df08dc73f41ad816e029400881ad0e5911a602d80571cfe3cf4074809e831700dc02d848f033e00dc017805b031620fa0f0c27506420d7a0c5c03d00b604041fb80b7014a07840c585c70b8a145c168846f0d1a137c3358469128a17e429c886c8bf314e46eb446985e211a2237d057031700f41fb891308de0d8c02d805900ae078406684091d423db47f081f304a2062a237c3f7016e029482b85fb09b900f601e80b508de080a1b3cff9080e403a101c3f700b6354c065848e807b016c08083f7016e20e401e82031aa500f61b380b520b205f41fb80b700b600740088941107e0e2c1de83bf0eea188c2fc84471ac2193c0f8885710962144218840b007920fe20584091fe920e61b385fb8e0602cc052905088d7354c235848e85eb36fc02d894303e23cba0cfc483005d00de02d8055005e36cc01b805500b60fdc05980a5003a00440cf85030a86141c2a38dbd077a120c3a8858f03720bd44b1448380aa015c462419f80aa016c0808473033e353405280110122023c335870300b6015423684711b9210146de419f80aa016c0cf81651ae511ce02d80570eea246c296859d12be248c2a48932806f00bc02a805b00ae35ac6d983f70e3a20e46e487b50a3e10146e58dbd01aa174402c805b00aa366c02b8d6b016a02cc052870308de36a41288037030e06ac6b940d5803a00442c68d90806f015402d8dc9020202d4025801100361744381846f1c1217ec6d4883f01aa40e4228865d1b6a11cc10f8dc71a9a368c24180371c2d23160808138907300bc38e81011072015402b81389073015402d80571ad6171428f8dca8e3b14f42a084b992be258a237c68f20b111a605b80a50d1a38020c2c2370111060638e84b880ef0804811402f87ee02dc052801d002201dc0c0802f030a119c1de858d09b9061602d8055030a36cc2048fc6830b100c1fd8db0805f01dc017859505a206142c682f31b86246c2a38948830b01dc1fb8181016e029426e8591005e165416882f307ee24fc6e1891a830301dc017859505a220e468a81810266061423483f700b6015c49f840908163fd4754850d0a3e246a0c2c59503020b441fb8055127e100c1ff851d07f6246c2868dc0830304cc2e74077805e01dc0c088391a2a0614237859505a201541ff851d0b9224ec0998cbe88df016c02a859505a2015c6e48d6b0b6e147c2e4893a830b1654168805b00ae100c4a0840b1d523edc28f8d4a830311bc201846f07ee016c02c8185081206047b64185805e01dc23788c51aae0fdc05b80a500b6015c0258d591d1e102406681f304a23a8475580cb094e415c26f8e7f1cee116401981851d4e017c3d787269ab301dc23783f700b635640c081e09ab311bc0f9802f0b2a0b444384d578b2a0b4402d84031aae24ec6ac85b91cca04cc7884d578806016c02c80570a3e14f47478d571d09356602d8059127635542dc8e4f02663bca462c46f00ee23126a5c1f3109d231602d802f0b2a0b4402c805708063a5c7b188c510e3147c427446f805e01dc1fb846f03023602237c4a70b2a0b441fb80b7016a029402d805700aa006c26f8d4b1b5235ac28f87030cd619742378871043e362c6a64d4b814a0fdc05b84df0b2a015428e83fb0302369c02a82d1016a006c381866b0cba11bc438821f1b16352a6aac3f7016e0294271893b0d0215244a482ed122901de1fb805b00aa01dc68a8d551ab60fec0c08d589aab01dc2018d15016a016c02b80551cb2)) (q (ReplayFast.packedGroup 6 0xe641cb8c088d230e641cb8c00846b42bc3f1422b8bae1a1c11582350d223b0e2eb86469ba7374c6e74ec18dea41dc41d4ebf8f061fb275ec57b0ae6303a75dc6f70dea29fa75cd1130d153a8613a90251d420d62673c6f70dea339a75bc6f70dea337a6fcc8190bae37e2548c27915213ad62ec86d30cda3ace0ef860e9d6319b47b0485d893a16ca25dc4bb10b93aa675485089d5f16dc22a4eada09e0efa755c6d520893aa63e387e910753a9e84787e29d471b1449f4e2d805238b2750c4190f551d8e2ba84eb057e180c08087629d3f0c9c748823890db1b2c43685289d3316cc3864e9183fa0f2a746c4f912291f2e3e5868a9d17127422548578856215a390c2750e413a2684785549d0f423c73b45578862155c742c5951ad53a0624685fc9cff09d43434e7d8762180273cc49d089132fe2ed8cbe8edf19843b74715a10a40d20dec1bd0e2a1ddc87f4cbf87ca32fa699c6611a65200e27588029cef13ac81a4e75802a00a41de4e738dee1bd466c4e7197f615f4608436586ca1bb264ec6f70dea3272737c6cf0d962ba2736c2730ef939ae5888e698a862b3a646cc8d1775399e1388358991b15245cb474195ca151c563417580f201fc05180b102e917ee64685fb0e82399a716c0250a0238b215bc2b7062532366468e6b1cd132366468ca90a823042735c53b0a8e307a734cc3f0a72332a733cc970a7a306a732c44b1cc712746b54e618bb219b43234317862a0c5c03e82b69cbf01ec03e83169cb313bc48a4e558b2e335215bc2b5056e00aa727c6cf0d9a2aba726c0bd01560a52725c33f06d9391637b86f519d1390637b86f517b538ee37b86f5160538e636686cf15e538de19f870a9c5f20b484790349c5b0ad42f086c09c4f12bc2558c329c4b10c46424e2389ce143a3bdc6670ef5387e15783470629385e3f08e0f8f4e0d7a0d6c6df035938261bd844c9c0314fc2a48c249bd713b42a94de78bce1b026f2c57f0af233726ebc82110f1373e18c831504d2087a20ac6630829372e1c58da49b9315fc5f44dc78cc2176c31185fc9b871b943604dc18b0a15fc6404dbd8afe36f26dfc57f0b0a2eba6dec58518f11b9e37381ac9b773284538800b13dd0e36332838c9b6f15e42bf8c988e3f1c7c3764da59b4a20ea6dac4eb0faf13a466047b78fae1eda6d9c1e70c41369e24a8da69b631f9c3d44dad83a241026d4c5451855369e266844a9b4715145844d718b1e35c26ccc4d30d35364627487189b171adc3854d878fde20726c1c5d50d96410233dc6050bfe0edc33d4d81864e42922b2c5650d8135de27b87109ae709b48254d71899a17226b7c4c90c561a526b5c6d70e0d35a636986c521e121e636586ec8de30e1c43c46338de218a43198c409acb14ec2a28cc29ac7021c41987bd08ad358630185ff0c620ef262cc5830afe161462c4d5f8b0a318a6adc585175135660d4906a9aaf18ac30b4d5584da091a6a9c4950b9135460f783589a9b03740484d4b81920932699c5db0c4617fa68ac4950d3117be25585ee998f0e640184cbf8dca185a4a2c381093611224a1c4ed2089250629d8cc6927f1bd42eb8937a0ee17ca48ac6e10d81244e36c8620918b1b94310409b8136172a45ec5490a82331a441c01b120521c6848830a90db38dc3fe485d899602fa42cc4f90055215e0a182de90970d1c425485189261a62425c6e30e1d20fe36f88398bb61882414c6df0c4113ee27d802a8f6b15142a38c3a8f5f15142a38c3c8ef70ea420942db85b603de0cb80f702ad039607284e28ed3220c2274763871614223abc71702f51d462ea8e408e931764389474381ce0a5a3a0c53f0a92303239ec02b056e13ec36047358f5a0d62399d0f70dd91cc61f282f486cf0d9c09f472fa1720d72396c5d921a51ca640087fd0c911c9e31086190c5a0fb238ec3a90c051c6e1db86028847132431883a908451c4e37a87488d230f142f9468d8a861514628462f803623b22fcc6c50bf1187e36b870a8c0f06a45fc45fb8a86151429b8c288bf31bd42eb8748831320843ab4005831200122f7c3950d21121e2438dba8233066c08c41ab833606aa101c4a3040506ee18f81ba80bf197c02f448f8806123a127c58d0e25038e13280e2832b065412745c78cb61cca0eac19b03a904ae0cd812a8b8b099c3bd456188961124278837b0a29120e81d823a88e70d044464207900e1a1a005c1d11045002613181ea80070024001800b040d11be2ee846b8cb617fa234c7310ca10b7635f82dc88b30aa418a436780c605021b1c0dd01290bd637084f70b5214aa14cc5a9101509f618f882884a31634288420388020d9a0f1c1e30f6a37620f1c4031aa507661cc83971395075e65783991909075607e85608193035c0ea40718192122403841bb8af2429a0d6c6c1209e067e2f3802a83171b84295418780ba0d42076c65d0bd210ec32740cb8522199414b408981122eec29d8be8811314dc29f8bc480bf084c1234047808e023a01ec07301da061c85f40318d96175442c86ec805f00bc491853f123500be2a2853b1275006e017801b007a0224201805700aa04041fb80591aca0ffc1fd8d6f1ad235c4065803100be1c746aa41858b22145206ac667206d033623684a6813f140436040898036100c00d802f020201541ff83fb0a42027c6e080cd00be) (ReplayFast.packedGroup 6 0xb2c14d829d11860cfc84080eb1ed61c342b185c70c6d0b164b0866d12ba0b84239889d016e02cc1938709018e03ac38686b512760b1432f87030a47156c32742c592c202d4052805b00b2015c14a887704e63d6c7418d250c12148c16288128d5f11cc493889d12b602dc05980591f0a183c31b86af0bb20b2c4ae83270b8e196c075870d0ab61c0a1ebc65f07ad18b600d88f900b2016c30d862712ae20a42f1879112b90b8602c805b05c220fc41485e312ba255c30d801b11f218b44b18791803623e435d80b7014a016c02b80551bf600bc49d87910d9a138445c42e192c2238413c80a5016a0a5c05b80b300b6016402b895b11822674493895f12c618dc31e86cb0dda209c3d6890b0dc6230c18d8359064e1c3c17086bf0a6200bc2d983ad08f1267625c895b12c2029405a829700b2238413c8f610cda257402d8f5b00ae3a0c46080b7003a1bac31b863d0a42171c2ee865b12760b442d4871d088d230602d80591f823eec3068f5e917336941c5842091530c6c1ac42e385c62302209c3ad08251f2e28c802f126614dc4b14119893204623d2c6590ca10cd62c783348e7f160c6db46f38cd61c6a2f0c6670e7d154633485e088f316243d244778b1a1542180c6f5060105fe0bf88b8851311e4380847682e71b140b9428385120a0c05f45c38aee205a240c5871f1d038637980e10b4a13048168d6b1f3a2b32070c0e109020bcc59144818de6170c55c8481001a2be47cd8b210d9a128c4ce82790eb31f2c376448189023e8459187590b961634575853b205a2be23acc5c315723e8c59083271f422c8c36187590de6128c45488a70b2a16842d185a7160638ec57c80bf09da0d24552831b1f4e2b747508a2d0cd641527d3c31b0aee3e9641987d5029a15527d1cfa116463e6c3794fa185e603823acc0e10de6135456682f30eb22c8a7cfc2792095170e17780e18de6120445488a70b8640b47cf8acd098203841b64f9fa0c23e76591854115f103861a28f9101c20d9a2e1d06116461bcc2e18f9b89a62b343acc4810a82151c57c8aeb0b1a1d627cbc8470546188c14086969f173a1c15145c3a0c22c8c55c86c30902170c403880910421bb434f86cd15f21d642b883230fc1170e55c86f309462c842e1868a877b01241de46f3a05a12042e8858d1f16257c59145c384f22672240c5c30e0e1bcc59185a30b422c0c71d81b51572120440f86c3064615e43f0448189022be2379c5c30de53e560db8f908b8706d455c85c30dbe2c6c36b8b231f2a2c840628a2d034621e441387ad21fa26727cac6d7164606d455c86df16361b2435b85c303461bb441387ad03c228b438186690cd62c5456e8f950061107620e86ec9f2b0e2c1cc880d15d53e4e190827506b9170e0da858d15d61b1c2c38e3b0ae2068c55c83230b860c9c83545c38b861634575800d0c3e2be429d8b229f230d141a180be9f1f16842e64f8b95d614ec57c47b58f6a305c2a48ca49f1319442e286209f0f01ec03f856c9eff0ca41ac40d781ae024a7bec5df074a17f27bdcf7b175a16045dc4f358dd214c2738ce710af6160460047418e823cd22f0c5e10bfd1d262188748802b178400a4d1f854e347a11cc20104713c7678e853b0a8e2e627bdc5750aee2ea27bcc22906b13dde1d284f30a290056330801482371984301804902353d4603f8f509ac3068418a411b8cc2046c6b04f6d814a02d41484f59817a3d62130c26104393da605c90bc9eb302ac1484f5585520af226ec4dd0d313c2e6608f0b19a53d461bd802a9e7f3cfc5a2854716b53cfe2a28f3e9e9711342ef811b86f6180a00ac01500523582074c0e902353d26145824c870f0e1c2234f438d76180a3a0c7410a923d0a733c3211ccd3d1e24f83ee83f7101c0fd4f45887211d23ebceed0fae327a7a1cac1158e15145674f4186f20aca79fc549167d0ace15582ad00550ac615882b300553cf624c84dc9e7719f415f82ab00553cde6dc8fab03e63d9a79ace6b15dd3cc60298c8d974e2f142a18be880a732342a385451739000e029800281e703cc07a86c096ff2dfc0ff89ac9a7734ec3be4f2f8962389c5ff4f298022007402a805b0786108221ac011003a015402d83c30849094e8378253086a41ca793c53b14b93c8679085471e4714ec6124f21982e15046494f1d972e15045db4c8b9916151c29d8c1c9917322c2a08c0e9e3313ac2ba8e889e2f1b9430c43df87be109a3dcc5d70f7121ae00d886a9d4f3a9c81a4f1586f20fc2789c4c509b2364a788c5d70c893c3e19f83129e1710c46364f09a1fa2772783c4eb09d22f1a77dc3991df53c162d188469e07175c7554e899d1220b275fcebf047d3c0678085750aee318a780cc9f0b0231da77ed0b710453bee1cb8c0a9deb0e6477a4ef990462fca77ac39717fd3bce36a91169ddb13ac2768c96845719b41154ee586921c22267c4cf097a02fa770c7d320693b7e14383709c5f1bd42bb8e2e9dbb1b94360819f8bca067a711c38b1c453b6636785d71b593b5e29f854514dd3b562ca87069da30e2c28b4d919b221f8a767c4f90bca370a766c53f191d3b1e13a871e9d0f211c34b82810d2924fe74387e2845f16bc383422b8d8a08ac3f0882d127e201c3fc868704523b0a115c22b100e1f943fd8de9045e3b0a044c08917a53a9e7538d9c9d8b))) (q (q (ReplayFast.packedGroup 6 0x193a32ac6b50d72084c32a88570631195632f82130ca93f8e21e83d49e57044c15f4f198b0615fc65442378dee08c63638f18845b08b47c682311e6508b611b822d1e553f86144866b20fe162c23f4fdf8a7e15145db4fd989be3f648314fdb8bba180a7ecc4df0b1e138a7ebc7070d6a193a1edc60d07b53f563df84b4921f0c6c4874fd19baa08927e7c5e30c313f2e0cd870e824706740914fc980aa037c05f4785800e1e127e3c6270cd237ba7b3c6f51ecd3f165f08545177928962a28a249f8721e46c385d50c2125765dc8ba912ba2eda7b3c6f70df22dda0ebc1d719f51cde2d287068187030c39b4f3d82a2116279ccf391ece07c46dc4d7f8632066418941af835e173a49ec1af0b9511b606e846d1e7903ee07d8154924b0bc45ca43f988020fe46e248b58b06161462e4869916a21a248ec31b053a0ca46bf48d791ae14ec2a2893c91af247429f8924916b239c46f88d7116a232e10088ca9c27198440d48cb80fe01e403e807b010e384c6f68431029a232a7e0c58d0e991cbe18d872e9f7f13bc33b4fbd822237726b7c6631add3ee605780ad06a20a8a119c65f04653ede03f807d10e5185e35c86bd0c2d3ed686e90229c8701e403e8e429f6315fc18f86f90352385a0a2c145029242fa7d7c0af015a00041a8416980fa01ec0b44fad8dbe178c30b467b8cce19ea2fec6670bf93ea637a85850fc1379e36f8de69f4f15fc2c18b5a8937009c27e82d50936159a7d1c57f17753e862bc858316b13e762bc857f16e10c5e2bf857917a90ade18b820f056d0c5e0158153062d003e03e807f001d3e6e109805f1f2f092c7c7c0db01213e162bf857919b13dfe2d4816c9ed70e6441d42099cba0002067c0cf04111fde39187f69ec743dc43c4f61a16e17c220ec6cf083900be01789489e4b06cc2e84f179e2e23141f2863e9d67197c6f94ea18da63aca706c0090d2d0d962ec866d06c937e619f90949be7178c3284d81848e36041e54db786360ca481183591aab07f46aa4dad834216ca6d0c3291b2b1be418d904a85c709b417141c384d6079c0e182ba9b1b0cfc1b54239863a08e26b0c38506b1354e360862105af42a413582d703cd345602280969a271f34590c2ab05752c0e3348dfc95bb0c6c7bf4aa58b220ecc28746238c4619847cb869494eb1b842d8870a945b1274121499d83363582373c6df0c310ac615886e681d7077c0754911933a24446ca499d933a07cc0f88f32933b3c940fa8f5e92c7260413c8a7492c307bc6d046e989de1ba408f853081af161c0ab403f807e035a388c4ef0e2108d62ba84eb0bae0e642f88431046925762768df28acb159418c495b8bc61e924abc6670c0924ee0c180d30e89249e36981df10ed248e24b83f2921f408c19490ee92173ce47d581ef1ecd23e67c8870a91c3164428b486f90de1722461c6c70b061f82030c01700d900ce0198060877f008c1df48c19baa087244cc49d11310dfe1bf83be89173754272437786ee122c1ed48b98d9e1b3456140f981f2048a454c6650cc6299c0438c0a913b0a74183449b83360552133cf63058e3f0a0e0c1c104ce079a1c0c49b070244d20fcc65b03f1214e3328246908710f416a47918b0e16842b4459f8b3e354c2b347538b120a6239dc2b30056041c15e46778222144a316c6e10e0e16a4307c49d088d149e68a864e89730c7c3f042e38ffe0b8a19dc29d0afe0c7c19d83290ea6437418343fda12215521bac6c51bf10b8629385251ba90b2685481e881d3063428f80e88443088410e81c90c9d07e62ee865083ef12bc81741798bc60f5a0a3c05b00ae14b44494119829a1e7a075c29d0595024e1fe9000807b1b8402d805709ee16a429a403590a612e4170895b0d9603ac05a801b11f2024c31881470cca1e4447086ed103a209c3c587ad006a09b40be803d113a249c43b88c305520afc38186af02220c9c7948d1308b100f636586ed104e1eb43164035806a242c07581470f22238433288c30df20c6c34c80eb01260b844ad86cb0dda20843618d8d102d00d60758093028e0b844ad86cb0f221bb440e878b11c2199444e892710ee230c01a83270e121c3434c86b9094e046418a403585c2256c365879111c21bb440e878b113a249c43b88c3104a1fd400d88f901d6024c31889570baa18443078491028e207c41387ad0ee21fec3aa87e50cca210c02582cb05920a6c150829f006a074c123824d00be0afc0fe808112ba040419b86af022219dc1bb827712460c8c2c1803d02f100d62fa81f903ee0dd401a82770e7521de14e832905950b8e1718ec28f23051c075801b11f20e3426480eb028e1994052801101223d22171c1fd048d051e170895b003623e407580930c62255c2ea86cb1b5a21da049c2e112b61b2c0a380eb0f2218243c880eb0fca006c47c82e112b6029402d805900aa004443b800b12ae108c487809305c6249c0438e0c8f230b844ad80b5014a23843c8829110ee09c4460479181d61994170895b0d961bb441387ad11c21a5c34a826d0c5a227438186af064e0ca438488c30d720c5408c870c8d5f0c8c1ac462d92162234461832711511826332828b0d2d0b86075801b11f20b16315890c81d712e41708961016e02cc02c86c30dd618b44ad86cb0dda207c412881d0fea1e2c239889d124e1abc336895d058a) (ReplayFast.packedGroup 6 0x31a075c32901d638cc43c4a7b9dae29ec29d8a70878b20ec1e28f1084731e0c11c4eff99f21ebc653455f9e3a2f4c29c8bc4870f157c24e83869c373bfc70d81611da542d63f78610a16309c413c8a94a15f1b143638cac977313b45dc45b9863e16e227fc6c109f713fc85744f99ca613e427d50af89fa00aa855cb2517f20ca45c950a98d9a37da853c53b0a8a27ea852ca1d131209d44e450a38a1641c2850c3d10841427e37b85770ea1095e238825686cb1b2c1b250918176111a12ac4d90d3108166648cf919aa14dc65a41bf837e09541024c7f8cbe17ac10886508c8b084c894430f8b0a15fc63f40fb83320c3c07d445388a61912846c585180529be2a0854714dd357e2c18d5e8887110c80f419d864a28da0c8c19d03220db47b44b2b96562cc242ec39d10b9138e07384e2a113265c4d08545132117ce33486310c0a1544246447b864209c40e885f288eb1ae435e8618808f11ec0238474a00f13b40a6900688ab165482444118b2a104422a4aa59e5e18822f0caa50d761782757d04908623aba843c46f21070ea431e4ffb9ff60d6a840c14d0f25377e0a69010915b1b1423f4535915a249a1f7d01101fb377c49340f782b6056407b80fd004e02ec1f785348e2f1b1476045b9829a1be411b85b90e2d1e4e194879320211ba627786e8a0df1b841bc822f07dd1ba628786e920de1c4283ac4af0d152436315890ca0df0de47a34ff78dc23fdc38543bf80260efa6fec6271bf94196194905aa0bf0ca420e505d87322e22740c5511d01416e2c1814d09d60ff61fe889c965715145954d598afe35627e1c6cb1f8541662bf8b84a0230ca444e415581f6420c0aa4fa38b063e8a4f1c795113925862ce8d7090cf13dc2d482990dc2219a303c60719f1043e4f1856c82130424087802a8937178c80844398872126a0fac1f512c1167e2c3859e8a4f1964293490d921a0a8a1aac57f06a9415e26a8e149e93044c1534f458cd6427275fc6611d7d1b9e2f186e690a70a2c4294e878cca3d2243ac58f10e91c9e370822e832f1964121415d832e05722abc5770aad1b6636c872684571bd4115490d921a3a1a42ec58b1e8917be2be85ee8ac7158c42e50558c72244c31f50538b1e174216ec6b705b941462c685c8a0871b147d8472f8df21cba3a3c1110e8d41063588306a07f1644831503b8d8a1df270fc6c504f2385a6d8c6d301d534762148d1d084d11b608783af0a250b6e0058db121f903e6236838c80c703e40318510855f1b8c70f82af068e0b6a7d2c5791f4940ce2ed85e0a05f17547505021864a205a710c29d1c413e7e1918f9e9c6f0c8c40b486f8b4235aa26fc86f09be1722021c5d1008604e26c5c5ad1c6e15ac2b381991b15407e05f85ab1097212c71bc7011fad212e2b5856700ce1adc35d8e3710961c3c41a8656a03b16ac3835015864a021c2c2903b047d404612186570cbe1712236d0550e0611b4126500d8d8a1b1c6094dc38bb6370a135c1c103d609ac18941cb8436072a805c6610bfd40262518480a00f10c477086449ffb053444e4ffba1420b2a7fbc32711393fd60d48eb89aef16a46bb4e0f8efa1f842de8e0e9fb7196c7ed4ff38df20a7440946838d060214387472b8b5213dc3954fe390121fcc75048439fc61aec42142ed85da1b6a762cec518320e546304f8b8baa1b443594f4f8dbe1cda7a6c3a912ad2936192832314993d06192831f148527c602d8f4093c705540ad819b0acd07660ec89f113c53cbe00383ec9ddf09ac20d49f193e207641c989d49dd7012401641d983b227c225cc0d9012911fe37c84b8889f11fc2c5844f05113ba617782ba9d7f18c42ff4e7d8dbe1c2a24ac495088d064e0c981b901520d42713c0a3015a06e270cc2011cc1376e40b86a70be121661cc8ea881eb03d442c47f781d61fdc75046478c8e1e641824d898b323f9a38bc31f0e2e06ea6bec0f102ad35360228d4c8ef30a6c15f450d8e0214343bc82be9af33cbc7138c74900b2aec559880515551c9619490230e4a0d72688c65d1a21355e01480ed0445347e36f86d70c75336e21e876c996f18a47c54c99993232dc6be81f11de132de0fa81ef1af532667758d7903e63ba22f9cebf0be525362cc8600918f197c109824a911b12bc34247398cc640da2ddc7391dde3d3c2dd8f4c8e731ce444681f11dee16ec7c1488d9b1216ec6ed4739918e3e021a7c2b3057d0ac670c8600854f1afc15f4185876a06120f2c6a7208104862ed86271cf903fe36781e515fe03fc446411f854e0b9439c410b89de1d1c374850f021e04241f482b081ff079450181e501fe32643678aff08e62f541a38b7106360c9c3658cd70d9a32dc364869f0d861cfc2a3904b185609e408f83e519b637ec6ab40ff83ca1b3c57f8347069e25343658cd70d9a32dc01a84ef054e347c6f382a709de3cac01581210216056407f41e5a05a1b343678af105ca1b3481686cf03ca2bc27f8c2e503c918761f2861c9c2b06cc2e74e038682003266dc79b19b5342e54a8a87095e29b2116c22d1c36380c1148e1490bb066c42e436b85160daa684c5e30bba18d23abcd091a161d5a1bfc6590b8e0dfc3274fef81ce417a7f6c4ef154914361d283b90a1a3cea6b1c3251ac53fae3368684874f0e9c4704fe9875a144c35d876e9fcf19a430148578cbe)) (q (ReplayFast.packedGroup 6 0x44416882d90c5d007600d8003110e1b3c46c80111eda1bb441387ad103e1e5405a80a5019636dc45b8767022223b2008c01b0006212400e888711b20044435832104e202dc36788d900b2015c3768f5f1d26209c1638734816f006c42488d910d61b3c37580b70166006437688270f5a399c1938329116e0a8c22c863b0c2a035c38680c70aba16ca008c01b0006007444386cf11b2029400886650dda207c41387950f5a09346db88b70ece044404884230c5d012e3368d74803b012c001801b1202221c46c86eb016a029402c805510920a5c13c801d122218f402d8059107d007600d890110921b3c375805b00b2015400e8011078218fc7d98fbb1ebe36bc3ac848503be033a025c0030036012c48040c38dee170a025c8d90036000c44388491cae09e408888270f5a1d9c56e88b680670c8c6fb4003806604e400180b5014a0a5c025805b00b2015448882a51099012e02580b50272029414b80330372000c0a3813d11b201643138897125e241c4268165125a09e419185850d9e34946fb404b816a04e40528297006606e400188d900b20ea43bd8fdb112e24bc426892d125224ac13c8eb0806706e409c8003028e04f400d88d9016a029402c8055009600cc228829701862104497884d02ca09e41918c991cae1b3c6ba81a9034e209c3ac84890f5a12d41ac87bf065e24ea019c0b50272029414b81b90006051c46c805900aa07c436186eb0d9e1bb440f8897120e21341918fa9122200cc49541f18372000c09e805700aa1d840b241b9827a04cc05980a503720a9c09c8003028e2364191892f027a068c426827906be1ea44108e5702cb0bcc499413991b2000c0618323028e146449986cf00b201544268435006a419c0d48c9904da07c2061c0b3014a015c02a811102720a9c0dc4033a18218da001c147018600cc0b282c500050b662d188e8800723643678323000607c6399835e80071b3c37680b5014a0a5c46c81a5034e0c8c00d8059103e209441384190f5a0d6419780031a4a230a001c05b00ae01541638d671d1e39ec00181f109221214344885a858b14ec01941658066030c2a280350a76016c02b82c502ca213a162c05b00ae05944a740338186051c09e82c505e602cc05282d9006606e48638949016a029402d805900ae217c14b81df1d0614847ad403385b2236400d80b5014a016c02c805700aa217c14b81df1de23a0c7ad8d970352069c78d85210a9600ca16cc97505b22362162c0c311b214644ba82c505b309e442f42c591b2030c28c832312de02d4052805900aa217c14b89110c4e259c16287a706b20c9c15142c58b06016402a88c302e634940f88d068187146406182d9058910d639c88628187030c16cc2d909a623a216cc50305b2108e2a287390069030e28c8435028e006c46c80a500b6016402a891708461324331896710be077c210887d0e7200d40d482db1af6030c38182571be921f605980a50e7206e2162c2c512dd218e26982d8886b04f417984510a06016c02b82d909a600d44318435201637ec2a285371291218e2699067006a016402a869310c632642a2885e90c715146f842d980b6015421386311e51051e16c81471126146445888a111561b3446c86c3064602940088e110dda207c412841910fa128c26390251116024443185851f5211fc4538645110121f6366853b10fa223a450c8b100b601542698427084218c4315838b114200c4452451985e604f20a3c2d90a32051a44bc05500ae1d86088813885b300d416c889316da223c4af854511610b6609e80350a7e0bcc4584147828e224a133c05b00ae3cd20d5c31b202104f616c80370222099c0d5813d12361d8445f426780aa015c09f80370356044409e88d9016a029419188c9111e38fc49c82670652225c7f588ba9c7f068c46c83270839225e02d80571d2e147474d487d8d8641442d088970dda1bdc2bc907c835704f48308883126504f609e906111b2016c02b80551d2a06ac16c8037027e04040d183230b0621f427584e912a625242ce852c90fb21f41ad49598baa38fa43ec05b00aa1e9c3d587c3083214241c584210946134c2638975122e40941cc887d1212259a16cc05700aa25620d5c0b300b2015c19382d911620ca44688f5508b235f401e8949035614dc01a41ab816a02940d5870c9d2b151401a88c90a7622fe02a8057027e3a7474a83270e1a0c9c46c80b5014a1a744498329117e3fae0d584589d3b0c8c46c4e9591b2068c1ad87a910421bb420e90b9028f168c0a348f186520d6a441c111006d04f602b8055027e015c02a813d0222418444188f120cd099e02d80590a42099a49cc0571272148474a48f1a18e23b647685470a82246a476c8f10a7623b249cc05b00b2015c1338e9c8ec3015c02c82dd00b6168c3b048c98dc62322474c545006923762518fea91b3257c474893911ba431429d88d921920a9e1538250a193257c474893911ba14ec08888d8a18b257c49c8035218a23a249cc95f11d21b8416885a3006a24e42a288d8a18f168c16850c58a7e2372860c05b00b2178c41450bd82221dd285dc6c50ea142e636686cf112542de380864e9daf1b5461442039f221c22049c2031bb2024c8074dcd89da2bf21fcc1110ec9080e10183f91b99287e1928a1e8d0b1dac2e344538cda114c3424e339f22) (q (ReplayFast.packedGroup 6 0x1e2c16581db03be2e8436f811c80bf021409c82a900b2055c375818100be178c1fa86c109ee13c42fd405f82ae1bac042813906920d1c19381eb0c7a11bc375863d02720aa434f86fd02f21bb46a28827057e1eb409a835904da07d402f80c113b506060ab86eb010a04e41a58349068e01640a386b50dc21b7c38281eb0c7a0f5c42582930ed611ac0bc8d491a5e34fc0f789d70c1a351a0bcc6eb0c7a1a7c0f28d2f13aa2b240ef8c4082af021409c8349068e051c0ab86b50dbe1b5c0f58c4d159e314c4ee83d703be09e41498d2482af021409c82a9068e0c9c02c86ab0d3e1bf44af8acf18a6277413c83590f521e3c16581db03be313408ec5e30dce1b04414863f09ee1a12060c27512fd02161938059028e1bd437e8ba3189e0214628886f1876276413c83590f56106483a8c0705e63d141498d34810b1bd40a38ba3064e276434f86fd04f21c7a02cc6f70dea30c402c8c330cb20304615814717361bec0ab87a90fba04741368699094605e41938357010a1c320bcc1570f521bdc0608c2b028e2e6c37e81a906b5055e00186f70dea30c402c8c330cb223dc09c86ab0d3e20843c786ed186a425465b8327068e2744617909b1589047637b86f51862016461986590182051c5cd81390dfa0d641938709018e1c3435c86b5062a158c327405980b21bbc37b8147173601646b5811d0dee1bd4618813904da09d452f865f04260f5c38186450ca617a4232860e823b016437b80c11856051c5cd86fd212a0c9c1ac81390d021eac20c868b1af21a7c1a38ac50d561ea43c782cb03b61bd4618811d0bba178c31c411d80b21b5c37b80c11ad604e437a8c310cba42541a586810c9e1944731830d0b661c0c360845f0a4a3f6c82a40598d021bdc0608c2b028e2e6c37a8c3102721a7c61a86ed104e1eb402c8d0907ae297c08bc1a903c1016634f86ed104e1eb437b8147173623d447986f90dfa045c61789d104f20d641af8d3f00b20b0c0ef80091a5d045e34086f7028e2e6c37a8c31027205e452f8275052634fa065c1a90195030608b86b90dee1bd4618813901820d2410c83128183000c37b86f5186204e408b86b507ae297c0a38b9b0dae30d43718ac50dbe30bc2da88f511e623dc34f86fd037206ec38685a7017e030408e827502ae060c376875904be0cc4339881f104e128c3a2877f0f5a1efc1af84b50346060438085d083031bf432881fd010e08ea08ec00303721bdc47b81bb0e1a169c05f80c1022e1b7c37083f30dea30c409c86b507ae297c61786e3158a16d40a38b9b11ea23cc61986590f4a0ce412a811d1b56036c4e881df1a6234a468c8d271a1a34b424881a504be021c0c041bb800606e437b86f5186204e408b86b507ae297c0a38b9b0dae30d447b869f0dfa0c9c1a58157017e30cc26c865903761a620dcc6f70dea30c409c81170d6a0f5c52f814717361b5c61a80ab0b4a1c34193815718660a4429341578d3e1bf4763411782723b9439b81168197032c0f0411780061bdc0f88c33037230d447b902d1ad642542d380bf01821bdc09c8347158a0c9c60e81471736055c37b8147173623d447986f50d561a7c37e83590f521eac3c78419059a0b2c343868b022e0974244874513a21e8c0ef867e83e3000c37b81b9186a051c5cd86f5186223dc09c86ab0d3e1bf432c8709196e27441938347069630bc56280bf03be0954165826d07a506e600186f7028e2e6c37a8c3111ee04e434f86fd037230cc32c8709064e0d2c05f8255037709b438f41b980061bdc0a38b9b0dea30c447b81390d3e1bf437688270f5a1c1c38481a1064e02fc1ac826d04ea297c32f82130c8a0f5c329808d031317a430741838d3e1bdc0a38b9b1aea055e13c89d0828f04e419f87090006055c0a385a103061bdc37a8c310b4a169c09c833f1cbe1ae437186df1e1e2b146178219023a02fc0db836f050e274431e81df1a5d051e37b8147030630d461581890dc214fc60e418986e604e20a3c157027216ac0a382ef00060cfc72f83731b1a392c35c8dab04323c3a0a3c1570b521bd461d8147030737e409c41658cb21a5a0abc139067e1c320a3ce0118a100d62c38034827b197484e41398df2257c5a786f7168604e45a285870b42172c2e48867049e2d0429d8b3e82731be42da895f169e1bdc5a190bd1e7d032e3d584191cfd020e2d4852e80b70c8c2bc8e8880b3060c6ba875904be1224069833c80af198c83440558c721bba01ec6f7208d00de31281d88033178c32f86570b8a244a001c00300320bc48308018806b16842e5402f85de020a00cc00305de220c065805b00ae015409f803703460404017852d0b2a01644998035007a00644a988d1029a06ec84b880280b3032c00182ef110600bc02c8057006e040402a813f034600d42a2888f007a006448f88bb0376062472b404b80960afa06bc597019d00be3e5802e80b3000c02c805705d20b7413340cf863e3e92059c31f20b500660598019007a055c06780028197000c17780ca819f0cfc22c40cb8006015c02a81b5027d02de2c98702816b1afc12840a58cda39fa025c6bf0a29007619083291ef2408a00dc63712210046365804a800704f4172813d0036000c00882f31205004600180111eda02d405280cb0036221c36788d90dda207c41387950f5a36dc00e88b70ece) (ReplayFast.packedGroup 6 0x205a074c01901d20a0636f85e3032e0a8c29982d11aa503a612d80e9174e14ec5cc8545205a2e72074c25d201a03a20eac0030cb21a540b281ed1fae193c14081818d6a1c22074c31b073215dc02c88170fce378462680378a8a14ec61c902d1845006600c80e903aa2ffc59e8c07006e013c5ca403797f6300c604900d03020c6c5fd85751d82418437782c7006d060602c831b0aea302440c8419180a19b40c041d5803203a480681d5058a0b5c6078ef518621604760831b009e2e6a16bc01901d2075480682d705b215dc02c882d211e05342ab42d981d2006418f81d485af15dc00c80e903aa403462782d905ae016483089d904f2412c173832915990b6618d82d7809e2e8a162c01901d207548068c1318860c7c61684eb00a907565a58b47167e2d0c0cdce85046903a60748266831b219455f41818d0e09e44e540e98032403402c80e9181e2cfc60b8c1b0aee10c40c08c150dbe0c7c416908f0e0e16546f58c0d1832303c60b84310e0e40b474584db182212bc31f9012830321b460c40e9a01a006412e80e90b02016418f818083073b5411a41819032205c3f48821073220ec47f8c510d421bb2074c58100b230b46218c4709d603a45cf831f102e412441085951056395c56440e9985a13ac18d8055829a38ba00cc01901d2015436b8d6b0bc607540cd8d2b0d8103a616c80e882bb08c407bc595108d03a600c814300b203a45ff8c0b167a2fec18f82310b2a14ec5fe86e101ed03a60c082d70032060431a815d02860eec02c858103060e64752818d185e313407488ff0d4206e20c6c399028637843f4882501d221e461a40e98fd61f243f1908f0b0213ac16f85550a1210b428f818d01d21d3c3ec859b090e16d426d900083070b140c0cb47167e2d3c6638b488033060c35b86bb0d7e060416882dd1ad6090c24d82a310e6006432f84e5000e0b8424f86d885d30ca456542dd80aa06060c082d98c7e3eb437385330935060602c818117fe302c59e8bfb180a1b2c2ba81b8830309740c082d7981e306c60a831f0d9615dc152c0591bed06060c1863504ba0eec15282c503020b4635b83870e0d0b162c0805905890a962c081830c6a097427383bb201a096c1cc82a51db60b5c1688c4d0a7615146118e3518710b5e02c82d721762e8216bc059034a053461742a58b0218d4806831d054a1c0c32f825b14ca0e64168c2d11db50a9618d8b9f174e331c5d0425d967e062e5a7853b0a8a2d048168b448307060c380818b04ba178c121853305490b1e163805904f2412c19482e7157d0b1e18d8924858701643a8425d80aa062e0c1870103161b7c2f182430e12076e2998d528317060c2b880590316302c59e82c31809062e0c1818b167e305460d86cb0ae201640dc418b8c6a15c41dd8059058e10ac299818b07323b6c12e814d03b5062e2b8900d185a2d1c62384eb063e14ec01e8c210b2a062a163c63507760b1c0c0c3990ae201640c0825d968630bc18f90ba83030e6476d8181029a0972168c0590baa378485d87e300b20bec17c87191fca1b2c3698341159d0b1e2b88059168e0b166238c4105871b2c0dcc31f1bed060e0c185330372398c223838900aa0a9636b86c112260b5c84a41b98372099e6058bfb0a8a300429d902d17f906e60c185330372097e31f8fac83e32d3c2a28b448373060c29981b903cb303c61a853b183a15148168c2a837301642bb81b9167e306c60a86cb1bee0c74381865f14b506e60dc86350776403402c84eb03ca2d346298c4b188a3b1436585d51db63e641818f6083cb13ac0dc85770c6a10ac1dd900d00b2096c1cc8edb1f32076c17e85bf03e230e4419803d0f7a10420edcb4f04ba14ec0c58b408373192c3814183830621cc02a81b883770c7418d8a448373060c43980591c8e06e45ff8c0b167a2fec52c8c050aea076a0dcce4710e60eec02c81bb0aee403402c863504b60794320805909d60e647cc81811db63ffc216825d0606195c80285d30bd209647b08f471ff2182c0dc837684bb2d3c2a2853b168a168c5a0425b9826093e623853b0a8a30848168c36834b0c6c85d4183830642540d241f180b242ea0d2c183034a302c5fd85450a7630040068bfc834b060c72382a300b206940ddcb43185a303c6178a5f1dea160418e90ba834b0a8c2bb83bb00b218d40d281bb03cb2cfc60d8c1514b6076e36581c7863a37da0ddc5c50c820e647f28fff03023dc4216842f04b61c2480286e1106e3fe430683db03731edc33f41a59826311c29d85451842003461b418383061b5c723848a830709a419381fd201a01640d285851c8e08740e38de703062d0c6168c0f185e0c7c0dc418384d208742f581c70b0a0eec80680590c6a230448a86c90dc61c140c0818315822cfc6098c15181a0a7418f85d5128506e61cc90ba834b01645ff8b3d0af2053418f830883070e640424181a0063ffc2a78eda810b308429d8c4680bf0e643a8405992be021402c86f500be31443da8f210dc20fd20bcc1010ecd055e31e85fe828f306c77d8c46827316a42fd405f80be021402c811d9efe17ea060c6b507e9017e02c85870b421e8402f870c810b42f402c40658006019202fc14700be02145d382f300be051c0429061174d0216375814700be04e41a38aa9010a0aa419380590d561a7c4da86ed103a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30fc41986ff0faa1e740a68fa5023222742ca815d185106368068473159e0634533831f09d6163c381865d18a2175c100819b064e00ba0cdc29d00b20c143cb8801205a3b5a0c6c31f0aea01643359037187e053411886ff0b2a165c3ce8ff71851057637087b0825f403400c8037049e09740c5815d08e62b141618a5f025e19746188ed913a1057623980590aea205c275818d05ae15142eb815d0cba066c61d415da06e05720c6c2d90aea288c0c6865d159a3a8c0e8898c85b319ac81b815d08e606320aec0590aea13ac14e86cf0206057212ec31f0315020676c89a4806f006401b8c0f18322e5c2bc8b3f0636304c806825d182e3a8c04082d914b5020659f831b0cd6020212ed00d04b90b660e889cc84bb197418d808180b240dc4e68c11007b09e470740378032403401e825d006e30b46198c35173630c42c1831b00b2206476080a108320e2c1618a5f04ea0804812823b0bf2128c040842b05110b0e335812fa06e36a201bd00d04ba00dc2ba831f174e016437f879d1bbe04bc5674037806e0b62133c41905c61a1a01bc25d201a04bc01b419ba05a3c8201bc31b0aea016470e8036832f16547d2418da06e1d0201ec03d186a1514615902d191500f68068019007a093a0aec545187205340ae403d84ba00f4097c6e301bb13ac06e40e984f2277206ec0590e0e1654067403d8aea13ac32e805901ba0c7c37f879d007a03a416e40f7a05a3cc2074c059204607f470e8df3189900f65658243085603dc01e40dd8aea13ac02c85d5006e0a74369831f208900de5678545158e14ec1794019a01a006401b86d701ba099c0cd8c0717fe2cf45fd8c03031a15d427580e906123012074c19700b204bc36990951ad60c9c074419b806e006406e82671cca40340cd8c0f167e304c60b8473000610c436b89cd11de2b0416184e709da30343938e330152222417681df05e23d92161c003086215dc4778059025e0b0a0cdc037003203741338e650dae0eec80682fd10ca000c173819b1862175c36b89d111ee0e6402c8ac5061230bc17d81df1bc2139c27487e3059230743f78f6f0e4e38cc75080a90c863f447a9419b8732066c18682eb15990c36275805905f63124184c62912e10bf62c086d700b230b45a38c4309d610c417e812f08e62b2217ec2f10c6504be2ec812e84cf1b5c32c81ed0e1235ac1a2834301f2062472382d10b25037601b8019201a03745ff8bfb09d615d41338c070dba0bf2181c00b03a209c411cc2390fd90bf65ca8b3d157e0bf43b98c0485fb0c6c17cc29d06010b460018737067221420c4c26904420b4424540dd806e006480680dd181e099c60b818905db1dcc60a4189967e2e5c0c484ed181a15dc1768b3f172e0c6c02c8ac1102e1e3c49389cc8587305465b88470cca165452d85530fa605ba0c4c31b031104be14e86d31d0a04ba06ec0370032403406e826705ce0b0c5cd831b18620e642c08ec085870e642c0819b17460b0c3b98c4885870c6c16142e79686066c5a542678dae1c246b581a101f2079613486dd06a103766168b47173e13ac18d80dd108e0a042ca9049188503765a38b9f063630b4275858101ba310c0c4c4551ad503766208c2d0dae1c246b581a101f2037413486d106a20bb461040dd9ad6165436b8709034213ac36e80dc81f31db40c487a481bb0c9c5a38b9f063601645648351053a09a406e85d30f4900de01b826681d3175c02c88010f2e03a43218305063a2964332828b01f1065e14e8473157d03a602c88010ffa3b0c0fe820110a6296206ec801025e1e5c215830503fa1db201bc019201a0974074825b006e1b7c42382a308e60d0c0cb80dd1862303c61a8ef5158a175c14e86cf00b215147b08c2b09d23c1460e40dd80060a8c19388470b2a11cc02c857703ca305c4778c1b158210c42eb829d0d9e04bc2768c0d0e4e38cc0938a5b071a037474341e583ca0bf216bc29d0d9e20020f2c6df03060b9a0cbc6590bc6065c516853305ae111a01bc003006e23dc6078c350a76151460e8c2b0e4e38cc2d184d9036e173a01bc25b201a15dc01b82f9182e306c60a86cb08e62b0414e830309da30340638327024e079452d43038bae10c402c88010ffa19240b781fd10a6296a17cc2f905fb31442eb84eb0732016441d81830fc61b243718719053a2b3a17cc4eb05fa060c29d86e30dc20be461142fd8732016462485d50d9614ec7b08545184a0a7461d8e03159900de001900d03da00dc17e84ed181a1c9c719828f0c76059217ec47315820a7460d8c150baa39bc806805910221fa4411863b139a18240e88a5a806f11cc02c839909d600dc6268acf05f7175414e86d31ec100de23984eb006e0be61cc80590baa1b2c29d8f610a8a0a7456382f3a05a2b0a16bc0291b65079631d860881d3079412e900d00b215dc12d80e905ae305c60d8b9708620c6c41987d5058a305442385950aa61a8c6fb42d785ae211c2ca823518a20b9e2a28c3b1e0a3c8216bd00d05ae0b765d382d99e6240b478e42d7863613ac1cc857700b20b5c21885d7046a20ec2ca87e30fd21c1c84787f90d9239dc324830310210b5e02c875118910b1e21883c481d315dc12e8019201a01640748c1b172e0c6c37f879d058a305442381970546256c2ca842b064e07f401e86b106090b1602c831b1bae) (ReplayFast.packedGroup 6 0x8862c1822084b7078481281a3201108866a0800300b205a483181e50fc21e9c29d8c53174e3144533822b03c231340d186df1dca172c2e885a7099d0796191832514890206042900d010204e40aac58317322ff4612832305ad04e62c1853b201a2e9c0a38c5106463b02040c2e3010a006408e81390a7630745cc8bfd0732020209cd00d186a2e9c6058147189a0c8c84f40818e060064806811d0cbe308c0408a5c823b0aa436f8f4f1e5e097a040c321213d00ee29d8c2080330064027811c8033000c01d8b9711de020418f811d0272403402c80190e0215c465b8c15139a205c3c789270dba2b0200cc03b1826020418f811d02720064806805910de30442bf89cd0dde205c31487e7182a002c161403b80323dfc00c803b0b1615c41108081063e047409c900d03ca0b648068019010204e408e831f044200ec2b8858703ca14dc12d403b8032219c1108081063e04e400c811d0dae4074806815510de160c12d82ed0cc610e41f6803b0a6e2e6461289cf18460c0c7a28a5c807718a4151803b0c360b4c4b642eda01a00640408139023a0c7c110815510de160c12d853705b32ff461282d787323b0212dc003173a23ec61d825b0cc632dc61c89d306060bca0aac0030442020409c8019023a403432c81ed05e202ac65b82d70b060c7c8068059018a055216bc059183e1a4461c84e905f61b74563422181020c7c08e8019201a01645cf886f186e088461085a90c3e0c9c6ac41e58dae1c246b585ad0ab607943b64221803204744378537186d05560aa88170fce0c1400581d91bc1055629b8a5c823b006409c81f1023902ae001866303da10f466d80ab02aa362c10684932132407a0aac663087a336c68882210d6a08c208ec13901020064806811d1826055416c8f7f05ad0b6600188ef0b420bb216bcc1b182214fc60642c38e06199452d415597f6306c02c8b97063616140aa8c11024e0b5a0aac0590b42211c60a8d6905b1047600c811d05ea0bf427b86e10b521c2c423834502aa0b0c2b742fd8bf6000c08e81390032168472882ed8b0e0bf426c84c505d90bd608e8139003207b47bf80ab05ea17ea197c76b0c410bd600181ed0b42161c38682fd09b23e42161c94505e9047600c82c3023902ae00180bd015602ec2214305987214dc61142c38b0604e40408019201a16842c382f1108e219c062832f0b42211c17882c306090cbe0dd85870b4242346218c4114c617641008713085615341fa43099e4e299a182c1bb060a016441690dd06122e9c186c53b17310c26184820120462b3c29d8ac286133c8c628430580b2299c5328d6914450bc62d083f501821c3435b86e30f4a20d43c842eb82860a6209cc95f02710b9e2ea86d11df9019e033856a84b71a447608c3a8273020400c900d04b60b9c175830505e2168409c42f198360bc461f857b10562b3c14e831f1836162c02c906314ce0c3461484e90daa040c4238c4c85e3000c482858b10ea0bc417e4305974e0c1409c8c1b187e15ec18482d6861b162c27b872b0ace314421582010bf10c2618d8059105a43742c5829d2022408c0a181fd053215a44218c2909ce3c0c62843059836160c18286c907e90c165d3831b00b2205c41690dd060a0b0c56743058636016414e90112046050c0fe87911086139c62885d710010bae173801905d6162c43385fa85e73d1453042eb80320b9c2c585a11ca20bac17982fd8b421722179c00310ea0bc625e82ed9f221c32175c0190b420b9c2c5808105d60bb45cb83f50b961b8c0d1905f15810bb600c808105ce0bac2d0858b0a760fd42e586e30dc2068c78e905f15850bae7a281ba85cf006408e801905c716842c383f509be1adc2cf42dd80b2387416cc2c315810b5e2fd8d770e810b1641d8c5084bb000c36f8f4f11f102064af808083e3198c84e4081969e2d1c00c825d03e2020454c882b0b423cfa040cf45027a28d40408b4a84bb2c9c5a7801904ba2a6479f82c38dc60fd212ecb3f049f1b3c376881f00b208e619188c283e32cfc00c8b3d168e0e645a781f10b4200c44238b48806f175401b401992be0062023c1df1ff500ee0018fb9196d00de14e86d321a6404200cc003003200dc331900d00b2011c01d8c0f167e23bc18f873918223af441987d5023230343938e3303031344147869881bb1ae435e82ab0e1213943d2405b8006397414586630d321c0c26884bf08b63e440c0864e808f403402c803b181e2cfc60d8b97063e15e402382c51829011e2bc882d21ba053442382a30b2a0c9c820805a8077011c06e803a844b0894118c2690e11037606e8da91869037680685fb0dc20372047c66303aa116c34a4047806e1ce400c4017808e023c00b90728317163c266866301da40b434a8699031616941f6863b1a3e066e2f18f888317173438687070dc635b201dcb4f1e7e006401b84cd0b1e14ec01d8b40806f257c01b412f847237a2093c3291ab100de00c8037025e303c59f831f1836304c80684731582062c52d8127064e066c2b9802f1821066e60d84731582063636782a4824f11cc560831f00b2049c60b865d0e0615c47104127853a01642eb8201024e0c142b98797182240b416b84ed1819062e367831f00b219ac381815d8ae237da097c0370032093c0c5812f186a0c7c2ba84eb201a01642398acf031a)) (q (ReplayFast.packedGroup 6 0x5ba02cc435003100f621884ed029a21c42ac4019860e006201bc111057d006601b803d188e017400c8ba7187e1b142bf8b4f07e6016441690dd0136299c3628b4f187e15fc23f87a7174e06a4784409b822219944178977159e377c61a4037807a006423b8c29013630d42768b4f00ba05342c683f3188e0444062851713ba299c01b838b03a2314439c8ea7181500f6183803c81ff169c49e403d807a03fc5ce857f164e00641f986c300b220b484790dd031216245cd814d02322e643708b27003204441f9882f15520e1444e4189803200f407f8b9d0e8e14fc5cc40ff807a0fcc00c811101fe15fc2bc8775185503fe00c8111105e1b0c02c87e1103e21e407f8d59064e0a8c1748b4881ff0634563403d80ba00642c680c5007a2e7c5938a4502221dd412885171736139c35b838b136a05340c481d117461ce47538b94807b017400c858d018a00f436181110eea094428b84e70d6e0e2c0c58739085a00c40cb832700ba006408882510d6e1cdc2c6851708ee1b0c02c906b0346172c2e885a7099a13641df80bf069a03fa0cbc05905461c2c5a48197185d062e02e80190b1a03140888775007a11dc1524037803211dc6148c3509da2d3c5d386c500ba01640c5818905021b8c6268037159d05be770816e83131964178818b0e121c1c07cc18901f110d61fc801880bb00641fc805c860f03a400c41bb9e4a02fa07fc059117237da02ec01900ba03a6088876680bb257c02e8ba5173e2c9c1f9801901d22e7436280590afe20cc3ea81110eea2e6c08c8b990e8e37743ae8701172a0e2c2df8431213e10ac5d18243174103a602e8ba707e6006402c847701362e645cd86cd1c7901764af805c819f16541fe405d87e6017406786c501fe2d3c62980e9187d03fe06783f300ba006407f8435037507de2c4886683771b1402c8e371bee1f9c35085f102170e2c7df40ff87e606ec07f857f0af242f461540ff8d8a01646fb8e370fc21a8435186c90d9a1f9c3ed85f11682307c1c58fb10352356423c8327183a1a0c7d285b71c91033e1f9805d00322d1c6238c370d8606a429f8c21019e2b243c98143029a1d4c61640cf8afe311447e801900b21c442ca80cf0b2207dc60140cf82161ba202ec019013611dc2da845500ba15e42168c3501fe1bb440f87e50b1a0444831851713a2110c52f405d8d8a16d402c8e37105a208486e8307169e30a461a814d09da033c808859500ba2b3a183c6c500b220b486e88791bee1a8c35286cd01fe2d04611814d019e0c1c2ca83271cf9115600c809b08ee311c152cc21185a1b342bc82a488870e2c0bb44358ae215fc2bc88671855026e2c684f10eea1e442d0809a886705342768e2e885f053481a442d8af216145ff44238dbe067c36040e981d23ec2208c57915890fce191831f164d0f6e2d780be86830d047d782fa8377309c29f8c3c807b06ec5938321146900ee35d86bf1549006600c803b1bf200f219ccd7d0ecd04e63938338807b006401d803d0bf61b841b9408585523ba201ec01900760cfc017403b92be00ec01e801907b617ec5cb8c1b00b204e456083f30cc61c0c2b8808487e7306c09c8ac1172e0164738808487b72e5c60d80590e722fec2c28323205a42a4606409581b60252101c5d5023f021c23d403b92be047c01d8f30823f257c08f40038006080a1ebc00309fd0f4e00184fa878b000c27c4109800604221c4c0030be50dde0018e808217000c085436f800625321a7c003069d0d5e0018d8881eb000c07a419f8006067a1a3c0031db90cf6001850c8673000c71942b780060ada184c0030b310c16001873c85fb000c311428380060a0a17dc0031f210bd60018f9485e7000c39d42ed80063d42159c00305650b960018f3a85bb000c25d42d980063b7a0d6c00303590b5e001867a85a7000c24642c580061e22161c0031a85038e00180e2855f000c249428780060a1a05fc003017d097e00190308057000c015424f800613d208fc11f0076006409c8741049e30fc80680590646378c6ac42219efe164a08fc5fb0077257c01d411d8ff61fc201dc03b174e40b4186403b807600f400c900d023a1ce42c1811f028e30a427482210e72302c3e387c10fd2028484782af0b0e0b0c533808704bd0b0e61a82c50426195407c8706855f0284062870314ce22a412fc43313b9047e39c8583023a016419188170dfe1f1429d878317fa0e6408f8587183a13ac110c1790a11047e39c8bfd018a0c240438433139d00ee01e8c47003200ec08ec00305521b8439385a3001a3b941a58f131c2a364a01ec019007a2e5c08e8c11064615fc4af805918363874560834700b2306c70e8ac1023e17ea08ec03d183200644af8b97183604742b885790b0a1c0c6078bfb0cba16848318c1714b609d4008884718290476191805905ba387456082e5055d00f64af803c810317a4746403d823a3cc408e8583201a020461f832300b200f462941558b160a62040c11d0b06020400c8059064638743a08139868e047a08ed02d010102161918e1c807b00f44ee40818bf602042b88019201a01642c7808502722e645fe815506460e6408e8751184504e6040858f003215c404280590a7604e45d38147064642ec08e8c4c810317ec00c900d00b20214040822118522e6419185831c3a2b0c15482e50575) (ReplayFast.packedGroup 6 0x106440f87fb1b4a175c5d484530c8a2efa36cc1010f9e175c37a86c309a62044288881305360aec099874b05d2173c2b885950bf2216441a45119e0e1b620b5c389022216342888517217a1b3c0b543b582d221a20b5c38b09e6139c08886c30dda369440f88e50e162f5c0b583b5069d05ae3e787bb176220fc218816b20691e8e37a85d70be2388c38c43898712406a249c7a302be124c15f8f7707720aca1c4c84b09190dde0af8377057e1af4156838886ef0434083853b06ed182e0af860a9097212c08883ad875a1d3428987011e85212e367813b09191de60ef8fc2884b199421084250d263534126413b8dda207c3e786c3022242f41d3813b00df1de4037483f8dea1f82037c5d70dea1f94409883b09ce01ba15ac2b5041e20f618c8d7f1af9140e1d182b2861b140c41f883d061921265248ed9137120de41b8bbc9083199c6f7895687130aac1698fe686ef19a446d830907120ddc5e189b90c4e3ad45df483f977a2f2c29c8b9e906f2ea43dc8b96906b14ec5d5413b97622f845e5813b17ad20be3188f4c858f0e64163482b875a124a40aceb5179920462c380c49007200c539480d930e007600e89ae9017399c54883589007399c1948b5e8ffb26fc2a289b88fef38742b88614874b0e9415947dd879e1842008cd5500211f6e559854515591f662a28cd885d7162c175476198b21894317866b0ec10f6e2d883da8fa72b042a08ae08ec319b4133467d8ec21b8a302cb1310762c6a2a8c76716a5124e33e83571fce1af4795434182be19a47be85510c0a0ee424941858d7e06120c0c66303010cfe19f834087df0c6c1f740eb8d9603aa27ad06f1e290b5e27a82d68a971ae42a545df8c4e32fa2b1c6270ac5015e266805686fb0df485144398b1610e227ac5df09e9051636190ae80e701cc0a247cb8df23e923e4c6c51bb51f0636987f68f7f16146b147b79b8e3f1a1bac6f506e91c9618d87248f631b147c547ab8cbe3e6a3d1c15f06790d5e0af8356856f397c15b419d863e06723c4c325063e28fa3b9c3230e891dbe1928a208ec30c945254757863e2a5a3a7c31f16611d1618f8b2c8e7b0c94524473b86460c94523473786460c94529473586460c7c594473386460c7c59b472986462ea22a5c6bf0a961e42285d04f078701241e143af9e563ab20d6c3af073e19f42cf82e50a1606b2127c24f101912d637584b48e3f205427b83468e2715fc65247118b0615e4571470b8af22f5a377c8270f5a09d46b046e99c3a2c220c2c2ab0212061415946e391862eda36ec53b17811b665dc8bb68daf15e42c28c728d6315fc2c28c7c849f0ebc1cf8109049e0942355c6c3102e37dc3f386a10d9a1b3c2f88af48d3f37dc6de8da51f0916be18f832512f50bee06385af05f51a761918bc28d2f0c7c1928a3a8d230c7c1918b328d133fcc40f4681863e0c94520467f86462f9a33dc2d306ad0e0e1c1902a8ce715e45824027804e112232ac3270c973a4411d4123827e03bc09146178d3a399a24cc61707c20aca22bc499108d05ae0b584568a4316142904649836a0cd2322c6df07e916fe21885be8adb19142b68ae48c8b151429f8ae08c732c3c2a28aec8c67160c2c2857918ad18be2c1857f194518a62c1858518bd18762c1861c89ab130426a82fb054518962c1857f194d188e573853b15e9187e36686cf15f503be0a080ef027d18762c28c608c1b1b3c3658b128adb14ec579415182a215b2305c3890b9a041c15f4609821a1d9a243c48706420c6c51e45f992ba2f022f9c08713c917ae2ec84310135133e37c86f5135d11ae2c1846a890b12142678ca287e735941f945d3869629d216cc7090e6e0d1417a82d88aab1b2c2aa45cd8d7a0aac15685cb85a61dba293c3230a4d1716192831f1479170e50685b58a8a27ca2d6c323064a29422b3cb0b0a8a2ba2217c4eb085d063e27b880b0ace063c4a2852c81f703ec0cc87b30579168e550853f1539167e1d7839f0565166e2bf858515ad16662c18d5a8b23160c2bf8ae48afb16142bf89e08aef06a4397456b8b06161456844bf8b0612fa2b1c6e50c3915662bf8583194100fe1b1803e81370a7404d4557835243f22aac6cd0d9e2bda2a9c38b0eb9153e2bb857d19ad15362c2857918e9152e2d080fb0e1514be2c2857915a9149e1928a4e8a4315e463745198df21bd45c74515864a0c8c4be450d853a00f227fc5410a8e323a27dc1b105b113e637c86f5147d13d61d185fc83771cdc0dd44e1934605344de44df8df21bd459b44d7820e0c22267c53b1989130e4fa853b13fd12fe2c289de897b19a412644bb815202f427043bfa14e0efa25ac5491dfd127e6e8909309c1124e08482e489232d5c29f8b5a891b3f7c5e4853b177509ee26884bf017d00fe13d803f0851121e528831d1669121629f8545192111ee191831f064a28ca235c58518b51196278858901e3043c078856c88ab13c4360444386463ea221ac4c309ae02fa1f9cecd19410efe4f5853f13dd078e0f18058869b179c35d85e502121442197cc210a76304a183c0f102b506ee07f825f03750bc637a8d5885d3133482942a5888a193a140c47f103d065e1978242807b080401e418d8b2e21520c5c0870ead01664af805881f3196407c8708831316cc383416f8b2e13b442a409b84021ca202ec14d09da))) (q (q (ReplayFast.packedGroup 6 0x1c9c06285d3011a00b4157839d08e224340b8824880a713ac344401980ae40b402b806f1f7a00643678fa30dea07946fb401980ae01bc7de866b003206cc086810706ae0ea481b8052836719ac15f81b30d7a44220d9c15f057e0d3c35e86f2803301bc81c805700de3ef47d1801904a63ef47e2854700b21b3c376881f0bae20943fa8fbd1f461bd436181b3061a204c7f9854505362cc44718be7137e0afc3048eb502522f8c1e28731056906ce41287f5103e139c27583050366162c433430582d20aa4304876720f62454083812920da0d1c2d48bd917ba3ad44de425391b61bd436786ed1bee209413e87f5055218243b3869d020e3b3c129401980ae01bc7de8fa30d9e1b0c376881f00320c120d9c47f165d00663678fa300323f12046cf450e4e1b8415485d31dca1da405f827b011a0a2200ccf450e4e1b84376881f0dea1bac36185d71b4a151c3f0838b0032132419784eb10260a6c3b482890a8a01e40d9874e865f237c23f81b3165d0c167de86f511b61f840d9827c84a70d1c01584f7056906ce37087270ba63b9418240178b1e0ba426689611ae206cc00b8252860b198c157827b0d31063e15486090ece135c3b1409d8b0e167404e907b031d02762c3809d0b3a25140c7852d02521d9a037c057205a015c37a806f065e0c14235432f8d9e0c8c0f2ca4d0a9215140f2873d09de044433b875f07163694293406f80ae1bd4037846b0dea0c163a385711c3901be02b83230dd61b3c1828f310dda207c41287e50fea01bc2a28baf1ed626fc7e2860b0bbe19fc75a8be280df1b3c37688250fea1bac1828f3104fa01bc7e2860b0bbe1a72037c9b90c120aa446d86cf0dda20943fa8da500de0e2c15f907b026a04a4210842509761d0c6a6869d048a083c1e2430582221d741c584931b4a1d9c3484171841e17b4182416b8652354443b41518b620aba037c3c707ca1de45df405782d601bc0a880d502d61b3c376881f0dea08e40b5806f02a205c4191858f0d9e1bd46fb8057065e131c2bc83d90b91015e0b586cf0dea01bc0a8817120720c8c6fb86ed103e1e5402b8767066e016430e807714dd0cde263858f066a17240d185a1083a0ca47d040578d9e05ac6d2838b00de05440b890390dda209420c833700ae166402c8a6f080a409202bc2e921da015a19bc6cf1b4a0e2c0a884c70b1e0cd42e490ed026216842fc828882e31bd4367811111c20e2c6d283231c3a1dd41d941518d9e1bb441387ad104a1fd440f87950efe1bd40a884850bc229ec1908077077e3874733827121fa0c9c7d381710c9505461bb83f306b21b3c1bb83f311ae1bac2fd86ed104e1eb440f87fb0f2a1bd43358db7064608e470e84910ae21cfc30487671b02041c0fe820b041e0cdc1e9802b0856054416e885c86ef1b3c08883a711c2372c1c4406f82d60ddc03783ad06461bd43fb8514875b04443ba8fc106461b3c376881f0dea1b0c70e842d0a823ea42bc8c6486ef0ddc0b586f5075a29ec190846b98b238721d6c06f02d6044419183ac80df0ddc367816b0dda207c37a86c300de0a9c2218323006611ac25f8fa91db229a2221c6f5047101be03783f306b329ec76c83be80df1b3c376881f0d860444037835886ef05ac1bb86cf0dda20943fa84850886124c38544438d9e1bb4249881f0d86182c69984ff0a76151c2218bfc89ff1b3c37688250fea207c361844309fd121624986690dd617ec3058dfd19920efc75a848489270444249437782d60ddc37182a70e170c8c28a42a782220a9a1bbc16b0cca1b8c408881b0c661b3c1bb46e38d9e1b8c2b88dbd18b236940888ed08dc71b3c0b583778dea00ca1acc6c306463ea41bb423f847e08ec0fe83cb064e0d6411489628cfb05340d5457b82be18243b3810706ae0e8c0158f45056909660528eb504b215ec4c24259814a3ad44c041bd80ea3c4419b82590379187659f854116ad145636786ed104a106437a8e1d0c3a145431943ad8dc60eb433e46e38d9e1bb440f86c31f5119f633e85490a82319a33ecbfd0a7e30022cccc950a82306228ac5a10ae219142e488dd116913fe62e8bfb18aa13fc2ec87dc89ff31740ef89de865f13fc19743d98b42326a1d9c521074e01642a0857919710e261c48cc30a9230821c4c54100b10dde63c853f18d105ae1c4816b07b20ecc78e86cf0dda20943fa881f0dea0ddc33e85150ef616646fb853b0e79145637a869d1186409c28a8eb50b590dde3348dfd06ee2f4440a89ba876b057c48482bb07420ec415943b3a17a1634088849304a23ddc28b8f4907660ed417246d98dbe152c360469d97862efc75a89b887b30f641c4816b1e3a114e33084d30c621a521ecc16b0cc2206c1c4430d8bae1bd41ec881282d70c345e5816b0a762ef2186c16b0dea1b3c376881f061a212429d867c861b1b3c376881f02d60e2422990390fca0c3441b44538d9e175c376881f02d60e2437a86c308a61d9c15f829b10261444408874b0e8a1b8a229c6cf1b4a05ac1c48453176e0e6481c8baa88a71b3c1c4816b0dda207c2eb86d90dea1b0c3a5881305360aec099870b066a114a2fcd07f0841114e37688250832207c3fd87cf1b4a175c37a8f7b1bee14ec394869d0bf2114c2ca8847177d1c2e81c86f50b3237dc29d870b0d391d2e28884e9178640e4385c6ed104a) (ReplayFast.packedGroup 6 0x74016804d0e6e015c81684531e41015e36786ed10421b0c08890bd04a21adc70988171d761bbc673404d809a00b406a801c809b005c00c8737005a00743678df714a62ecc0438e410b0e18544e28bf5052609cc68784b906c61202016c01d002e00b435885e100ad00b600c80170e6e0074026802d00de05a42f086670ece041c08687b506121c72026c019002e1cdc016804d00df387436786ed104e1eb437c84f9170206a487e89ae809b1b3c00b802d0dda209c3d6881f0efe006439b80e9013a01345068c7d1cce09c40438654809b1b3c37688270f5a207c3aa8179035243f42f9817a805b006400b87370d9e00b400b8be501d205c200ec019002e1b3c36186ed103e052439b801d00de013423f8b8680df160c2bc8cab217a337a026ce1d04a63ada00ec019002e0524367804d0dda209c3d6881f0f2a1f940a9806f0ae2058c00e8583018500760888517071617dc0bb801c80df005c00c804d0292054c39b806e82a71cdc36786ed104e1eb440f877f02a6058c074818f1cce09c40e88e9e831f160c4f941638b0615e453990bd14fd054e36786ed103e38740b986f70ece41ec099815303a200d45024153806a3aea0a4c6cf009a1bb441387ad0032005c0a48a8919de06a487e8a1282931cdc36786ed104e1eb440f87950292054c0c783290356058c1ad418f8afe2e020bfc1a920bd054e39b86cf0dda209c3d6881f0f2a05cc6fb84f903a220320a4c7370d9e1bb440f81490df603a411c8712829305cc074809d03a2170a061c6cf0dda209c3d6880313e50276541854514e501be36786ed103e05cc6fb86f909f207444d7404d802e2fac026806f013a2f0429d902d179d02760888fbd074e2f3c2a08ba280df005c5f28171002e2f945f5804d02223ef41d38e00809b005c5d980190d9e01345e0858107321cdc376881f10421f943e4404d802e2ecc00c86cf217a39042c287371bed00b626f8df68033005c36780190cd600b424981b30af6041c086835707520134376881f104e1e543d68db702a62d7a026c49304922f02016c0190cd640dc00c8227002e01bc0168323013a1b3c376881d0f16207c3ca80c3194a2e0414e83290356408c43b82cd02fe05240df87770a760132061c1a9083a0ca42a28b5e813b04447de83a7117a0162016c06f002e0064074802d00af160c389402d8646182436786ed104200b465286c3102e39cc3b3907b01062502016c3230d9e1bb441387ad03520d7c01682790b6900b62a28cb1005a015a037c01700322f940b881111f7a0e9c80d4019802e1b3c00c86ed103e209c3ca87ad013a01bc334815f1b6e0c8c0618c5f16a618243b38d810a8e041c107867b180d030e00b8019013a01bc31480c282a7151c5a540c386461b3c376881f0f2a19a441387ad1b6e1f0c41086c31c3a030c0a9818f096e2dda0c7c6a90c121d9c83d8101020e04cc1ab838b0a1200d464e41538d9e1bb440f87950cd2209c3d68db7031e054c5af418f8646057c33486ed104e1eb430487671b02041c107835705a61ed2037c019002e1b3c376881f013a0c8c31486c308fe387437b806f18be2d4c639876720f6020c29d8c6a80df006400b86cf0dda207c04e83230c52387435386c308fe1f940c7806f04b2094e129876684b31a9c37b8c9d11fe337a129d07b026600d20c7cb5f11fe2e1a037c0170032027436786ed103e0c8c3148e1d031e1f943b3806f03cb41ec041c1290105063e37b87d91939020e27b86e1010501be353806f11fe0fca04ec2a702221b3c376881f0d86027463e857f08fe154204ec3230222161470e87750ece3d9a00cc0170d9e2ecc2c2801903ca124c5e0853b179e02745ed8e41031d09262a38ba2831f124c5e088e70cd21bb46fb881f0e661f0c0c741e58032005c5f2849302e315145e04019802e2ecc2c28beb003205c423b8bc107321b3c36186ed103e11fc0f28179166d07963f287c30be21ab428441718032005c5e782a70db9006600b86cf17ca15145e08019179e1d1c08885890eba39041c5869f0ece1cca0aec38b0ced054e2a28b80811b1994486406f994a015e29f8c928033005c29f8be4802f015c816805700de05c47f68153002e1b3c00c86ed104e1eb440f86f503ca11ec046823902b907967f682a90d9e1bb441284190fea1bd419181e51c3a096439f862f09ee370a0b8c057205a015c037801902a63ef436786ed103e1bd411c825306460cbc0b841e58c4a409c6fb41538d9e006437688270f5a207c3ca806f00ae19ac0a98fed036615ec08681071b6e0d5c1d480d51e7d054e037866b00ae00640a98fbd206e1b3c37688270f5a207c3ca83050491054e037866b00ae005c00c90371f7a182415486cf0dda209437a83231c3a15c42ac873f0ec21c7c0a9829882bb29c451b81a911e1023636786ed103e1e5437a80771f4e387200bc019002e0c8c36786f502ba185200bc01900de015c37a86cf011a079400b847b1f7a37dc197c6cf0dda207c3ca8fa7061b0ca40d581630839079600b8fbd03ca094e15486cf0dda207c3f286f5064638742b8873f0ece0434083871f0afe36ec31740178cc6005a046c08d00ae01bc00c8fbd04a50c166db8fa684a703142b8824982e2079636786ed0886207a0b8c6cf0dea09f46fb408d80ae01bc7de8609005b0aa40b486630dc2)) (q (ReplayFast.packedGroup 6 0x49429643638dca067c31042f5849227c2147c36305170a3c027828b05ea04e21b1c47305de0dc40d8804f20f6082409c426384c622221afc28f02710d661a98058831f063c50d435386a610242028dd886a737142059000868f198c38184670d310cde19b84ab0962279a19bca0f095a2782197c50f0e02180a158cc53181612bc61f404f87f2013a089c2b102260dba182c1c103f10bd60b48000859b256c0fc863a854f1b1c80a42998ca2194c03f8064852b10fc2b7425b84b6367c1ff8d9a84b7100c2058f748247048c1b6425999662e4482d8ce8813b0d4c04e42538cda1a1a0c8c16905520f5a09fc123027e0da2049c09300b101b624b84e280830b04020813100da037c1b8413f827e06441b3424980920b0211fc48f1089081e7ee8db9080e3f320dfc8ad040d06b66dc8fdd08023f4a0d3c6bd0bca179c08482bc831f27a42188a06809f013c177833308e6030c06f82c1021a01b20bdc20114ed02ce5c48b1901663382027c04f0bf505e622b80e589c603941b84153a09a354a09dc5d90cda1f0204ec09d02a604ea0b8c6df1e9e1354384816385ea17420a9c153009e40b417782c119ee04041fc8cb30d8e160c0428b910b723dfc674415387f2013c659858305de334c29b8cf70c920ccc0178c8704ca0b04080815319fa0ed414a806b08e6030a0a9c3f91966334c2748973073214243e387e91bc234040a4c02f05de0ccc13284731e9e0d147e480c2827702741fc804f18a232cc346853919ee40b466940c385de06d4091802e813b257c5fb408d9fc6223203ac7af096a306202bc54f18e215cc63d402d8b0a15e453540198b0a15e45a840178b0a15e45d64011802e0044070801700222c340168057022200643af8549159900b6008801715722c54586854515d604442bf83230d8600b427787750a2638ec1c588171bee1f9c33c40578a8a2baa016cb0d003314fc57c4011802240b401680110032005c02b80d50ad5015e00c802d00221bd400b86c300ae04ec03a8df70d921b34727879b144e0e146c24075802e0044016801908a61f4c29d85471585015e33486f500ea015c1918df70a8e15546fe88b880eb2b8404690a8805b00448168017002200b403a809d0b062b9a04ec017002200b403a87110ad615c42d083f50b921b242638da500b20e5c3e94075a17a11dc088852f074e10442a0857915e1015e556853b155d00b6008902d0032005c01680570c4600442c786f5002e3a8c6fb86cd20c6264c0e88a2680af00b40088017207204ea016c0190dea005c0168df70d56188c3668ad307322b82016c019002e188c00c8017005a0c8c727402d8dda207c3f2832315563dac5564019854e004600c8017002200b42c8401d8366057c48482bb021a140a00cc011002e1bd437580190bc2007409d87410ef6159c026c6cb1bed00762f086eb0366041c086835707521d0200cc0170dd6007404e804d013a00740088451002e1bd437586c30cd6015c3a083f70fc220643d387ff00ea42243ed80c30a8a226c44f80190c72099c13c8f9f0ce219bc1af877d034e3f5449d40c38d861f843d3889115ca00640d489510c7102760088017005b3ef408883a72031007600b80c300223ef404e4011802e166c00e86f5005a004400b86eb0e8215b46fb86cb0bbe159a008c02d003a005c375856d0e8204ec334860b0bbe18e42b3801106c902361918aac805b023400e80170dea04442498df70d461dd40168ab31c9e15243af8aa8805b00b43af875d0716052455f854915ad052637a86c3029228a457f84310f7d00b680c8fe90059052637a86c310661ef42a48eaf1589023600e8017092604ea00ec0170b360072018c3230ead007600b86eb0062023400e804d80ae3a8c84481d1144a28a200ec08d002e00c437a801d1bee1b3436586c310321fa408887750292054c3a3875d0e020e2c38b804d0c0a228c4868ac882a71b343508017144e2bd4569811f1325052655a8aaf0aa61c5a046c6f5002e00c46fb86cb0d421b0c3f087a710321fa4375808d0fb6015c2b687410ace1cc48448593018a18e413c835f0efa16f457288ff15ad023600b80310dea00746fb86cd0d961b0c40c87e902221dd40a481530eba0e2c38b804d0c0a228c0468ac882a737dc366855520322254046802c829322145578ab7155206b43ae4031802e030c018813b86461dba061c3230fb500c600b8111013a1dd43ae8323071622145558ab50eae2ac46d2883b00620aa421886c90fd62adc1d787bd011a201204ec3231c9e04ec80d406f9536151455040579b462b9a026c6f510762c2456c8b170b7e2c02016c6c3102e208437686cd0d92206420c88330fbe38e430f8ad3095e22340d48d590efa0c9c341401d8dea1b0c40c87e90a921ba43dc8ad680331b0c40b88210dd61bb43658741121a159a00bc01d002e035401640178032005c31490bd0dad006600e802d01aa0134016801d0032005c03786cf0e6e1b0c3768821102e027437c88270f5a209420c8057171e096c7b340578d9e1bb441387ad0e6e1b0c4108817013a1bdc02b881f0efe030c0a486170dee1b3c37688270f5a052487e81a3006a14ec65e41498d9e1bb441387ad140a286401a81a303c1030e62f89f31962021c139823e813b1bb441387ad1d7616844c3880b064e1c32037c0170032) (ReplayFast.packedGroup 6 0x33f45c48b19123a2a2a1bbc37719f9144e25f853919a6144c57e45038a062c62289ca7d00ee2dba287cc8319fa2e2458c8ce115161434667403d99a23394642803d151d140e67e8b8900ee2a2a27fc6f70df22cba27cccd1195e14dc67a433b99062e2458c8cf119c22a2c043833a89cb25cc46a887f1232232c4aa44e386463ed441641a58732069218ec31d20d6066485541e1828a078226fc6c71ab1135e0ba8aef193e325c6578cad16c612fc77684d1853a1e743d844cd82ea295c55e8bf3176a2f1459d851117be2fdc36986c70bd512fe5778cb314ee01dc5b144bb8bea36742ea8d008973248c11f40998df23562013c027013100b60ea80f9005a1ad43d244b5864a295c55e8bb517a62cec00b8bdf0a1a2fda0c5c607031512c66828c89164a335454a854d19d614345c944ad8cda401a255c29d20890dd60af830886d30da41ba866d03ad125e2d3835086d342ec1b444918df21bd45c8422b97f22fbc1158bf2891f2a4c38b8a8a890f42cc384448599c22e248408b1889070804392447397be2f14235c5b917d1119e5c2832916210ee6272870883c32fbc1dc8bc483331bfc83587ad03c2290c1948a3081b342ac06c415982b206647e5446589ca09a41a880292121115e2b6848d121e0ffa022c7ab008a231a223c65f0ca1106e20d870688870e2472c409fa09e027a220c6b90c9e152c44c8706887f183c32742a5853201f403282a5005510ee2ad870685870d2c161442d8e1236b4383442b8c1e111c38680bb030d10960b3841d8eea06060c0810888231fbc416440b8df20f62204c6c31c3a205c6fb87e70d421b2c73785f107322b6a203cc590fc1101636f88471dde1c22201c4eb0205045e37b86f9022e3d8c5ba43d783560f5c81144018df20ffe248853b0a8a2d9a08bc6f90dee049451c8b2f022e2dc2114c823095e0c2c114877c87f71b2c367856687ef1bdc37c8b590a8a2dc200cc0191b7d0f9e37b86f916ca14fc5b842619bee38743658aa2805b19640b2869504c200a424a4019805a153400c83e70a5d03e607c870687d70a742ea8dfe87cf0ca476343d9970615145b042638b5a1cec2938cc704c50f5e0fe814310850c96192832314ad0f566e78d7d078f02e410f8d7e878b2d8c6db8aee84572fdc1158a568783053467143bd83722cd21dccbf300be2ed2190c3210e410ece6598a7716c62bbc03b8bc4875f021c24143ad8646412a025c59f00950e9667f8d8517dd0dce13a890e863b0c741b9439592461a521b6c81912b20db21c4c3b907490dde5c4820115150dbe1b78b54863b0c741908b3a86e7290c18d8a5686df2ed456f8a6d00ee321a1b6c48706d31c5c680417b996605ec5b140b18bd2355c05841af933a06ba1b2c36520020ffc7fc4365880a0fec807435f995232d42578c628677053419d435984fa14ec3b942b19f2e091a14ac295056232b21a3c5830af2327a19bc1ab05f7053464f40b5822202d217ac65d0c9d0bce2b88d4118b10b0670e856c85630e4c1cb8c82852b0e541cb8c62851f42dc087428ba02e0ac2144cfdb0cb60bb4327426386461cf2122c5d5040d02d605a82bc840f1b1449b41d99bd2208c68040fb8e12000c07d81ad8b560a52051c5e90052000c051844110ad028e1b98709000613940514181888a1192051c441014505e682d8cdc816702cc65641758dee1be45bd41538dee1be45b941258dee1be45bc40e591ae24d44b285371295036665a8b2519d6416c5c940b188760f52051c5e90cad024e1f185e308d101e6257877c80831af435c8707093a195a011c2ef0082008a036c0070a61008e011902d009d008e177804f0db611cc0d6806d00f2028c0278023068e0bbc1b880930f0204e426880d90511024e02781ad00da01e404980a382d2390c00040938162211a03cc28b00db008c0d682ef00da024c160863d00f20bbc02782bb0d7a0aac17a85fd021a0bcc02c83e701ca0d4a049c1ad00da024c03cc07d00f205a40008e5b02e9024e01181ad05de05e4049406d85de0b040d683f9004601b40a980a30249054e009807900fe05a4000828902be430a092c78105de013c15d86b905560bd408682f307ce138c14480db0005028e01181ad009e0fac271809385de0aec17a88410c7e0d62011c3f9035a0bbc02780230126028c1b883650163060417d40a387f2008c049835f009d024e1fc802302a618f40d682ef009e0b0415d86bf0d720ab409282d70a560dc47f7863d03c5008e0098023014602c40b480010412057c7ec863f0782024a0a9c2ef0576013c3728153036204e20a9c6bd02a60db20bac169000219ac0ba41ad88e60bbc02786db048a081c14783f90c7a136c177907b05760da40ee86bd03b2180419b824913e206b2103c2ef0582013c17782bb20f6081c1fc810d04c60fa41de82b312120002131c245009e0bbc372820705761afc1318838840f0fe4147863f00b20eec14784db05de081a1b4c2bb1e720aac3e6424585de09141604337939a27742a289d2848b0fe41478245021a18f4177804f20f60aec0ee86bf0d721af415982c91e6e0764300837906d1076626d83bb00b2076419b9000848b0bbc086907b05760aac1b782f300fa01e4122800086df0aec35f804f0dca0fa41b4c371024b0494298428f88e60a3a1b2c365057a1afc35c852a86cb)))) (q (q (q (ReplayFast.packedGroup 6 0x172a1f7cb1119ea0fbc5c244078022133c4e489891e32078a186c4070c6e0bbc149847b061a17cc3ba8f1907ae2fbc5e28abd17e62f4c59d84e9053a1b4c37c810287af051478c8605074a0c741eb860703a209e45218fb1150d0c3617785c90eea1554376881f104218dc24687950d860a4c23d86050ada29ec1ff830d2041181637c8d3f04f209c452045c98eea0efa203c2ef08f617246e085f30eea051404485410df2101c40b83a50f1a1f9c27c8927001628c22f9ca11142a27244d990a52085172631b85550dda207c2e486c305de0a4c23d877518b2101c23f840b1a7e09e41398a328b931554376881f0d861dd462c847f135a269c29b89a88b0f1b1c3f087f108ce14f60088abd17e62fe475a8bf688cf0044248831d0c0e06a42338f9e872f0e5c1498305098302241028279098206a475c835f095e144629b8c6c89832a1c5888cf50be632021cbc51113910b8e37688210d86316424683ff0df238da07fc01106e611ec2c180110a060e5c248829480cf1e2c6d840278b0e168417183f5006a03fc2e486b700ce130401387908a1314242c88db50a7a2f7c55e8bf317a62cec5f486d30bfb17540c6453d8022379423d82ff0bfa074475184f2860733d41818cf08677284429e8a00830f198c19d863b09921a647ac8f690b661c3413281868677059434a8f591ed2039c6ae8e98817311ec05c80111ece12d46f2833b05fe1b1402e850d043b1bfc3d685568173196407c86b50f4a193c232870d093a183c2d980290172087208fc4f30bae0744138812f023e2d52286ca070af21432300c82f0bf513ce2798b908bfb281c5088a010b2e01da286ca07143628044d089b30a1a27a2279c4f3164503f62798b9080ef281c4fb89a120ca26ca01ec661002a3d2c0f482ff04e217c404a8513053a13cc03b80fd0079144e567853915f913ce67485ef1a0102565c68aa716f62d545c881df0862021c7ae80951c150bfe2fa898885cf12d40ba81e304e211ec2f886c71b6a206437f904b01421e742ce852b06de179c2ec8513010e41145a782ff0475078e50d89f7134226cc10086c709c506562e381f90bba1984232870d1132180a031c17517be2fbc4e48a57157a2fcc5e98b3b09da1b14031413782ea04dc5f789c914ae2ed436281d1202a09cc5fc41379bca05d419d86c503520c72031c1d105cd010e128858d0d6e13cc28b80ff0e0e018c2d283d1008604dc0ca8d1d03c5006623d80191bed17e62aa86330bef1bb46fb881f0dee1a9c37c81530fca2d6447f8b5081b333ac06c8e5519f117d65188a8f148617bc5404511942227dc4d990a50d8e3ec20c5ca850316399a06bc17517be2f145e98b3b17d2144436380d68b3b16745c845f383be021c70345f1993e2bbc65789f716c617be0a683ee8bdb19b42ec808c8bd7281c5838ce516f62a0467481df04023d5a2f4c0871909179e7a086a5007a1b443698afc80bb2a1c6658b8519ba33dc02e8c808bcb05d46658cdd09da2c4467a8b8519e21b4c14e81028ba332a41cc8c808b870d2c79e45bf86462f121bbccff15160ddc6788bef17122c640d482750e4916d6588879f15f916b62488b2519aa341465a8559053a13a436a85d721a51676070867d19d1068e2488b6f148614e413a80590346385a263c323063e2cea25cc6910971125e75988470546083424b43a595160d4c1d241a3898e068c829459b8dbe0a8c77786188aeb10143734527855211646be899d0e1911ce5bd857508e50dce5b18aef178a29dc65a817b06e5140e5f785030f32149a2ccc57916f516460a284911e322d8c5778bc502f6138a2c7c175028a2fbc5c48cfb195a2c642818cfd1b6a1b4c14e872c8b0305d436288190dfe1fa43ce8de10a550d4e1a98bee88e705d45c68aa716c62dec2ea86d321d511ae235832308e62cea235c1751e321bfc23588328a13338466785530b2e33c2239cf1908e50cde40b86ff0f8a1e742848aef066e2f122bbcb63170a15ae2a18b4e8aa305d440c86ff0fd21e742a8409f813e180a2b3ccd119ca046467a43d7828a11ec40c87e90ace051423d88190fd215ac37f879d07ae15dc4118d028aef208c58f8a8f19ea0ca413a857687af2c641eb85148ad72e344118b88897f051423d88190dfe10643d6879d0112150425f856b19aa14dc67c456b8ad606a429b8a7d15fa0ca47c9456b99ea2a1c58880a507ae33da25fcaef07ae12fa235c7d50f3a15042b5858f08d616022c7c56b0b0216e40a681ab16211606660853719b915ae64b8c9f023232a2268c1751a0633545c98cb519fe2c942ac84e909a115a65b1833715dd15462a885679df22fba2accb9321562c947fe8cea8aa72fbc1a980b28aa314ac4118b89163219f4670454f94ce29dc29c8a7c8893199c35e871b05650db63368320846308c420d422b9b9208aa0c5cb8317ce0ca458740f1864a32240c58a94817703c42248e7901761ecc2b442958d8a0db20a3c295028d15365f98bb517be2fdc5f484310bdd00f601e8b8c8a8f2e346688ce5163e32142868a8e8837106c384454196de2e1429b8b628a63333c656853719e1058602c829502c114ae5c68ce51bbe2c7a173c29d05cd12e60ba8bef17122c646708e2106a72e241948b1882c318d47158edb02c23c3409884b906a5149e67e8cff19f60ddc730451597de) (ReplayFast.packedGroup 6 0x10e47c38185080e051478c861680c700b435f86b9059200f4002801900a2018c20a818680c7004415582230d7e08ac031858b08723e1c0c282e3080d018e00883770d8a08ac31b849108f637942f582ff0aa2179441981d10faa26cc08c8a0080a3001439c802d055a152c0ad8019007a00441558223000a11ec35f86b905920a4c31b850300c617ac36282ff00a2135c268834704ea068c0a68ed28033001401682ab0d7a1ae405882f5087a10dc1dc8468800b00f401686b9000a00640088dc100f6407403f8407028a185a03fc2ad0d7e162408781110ac101ee03d8005007a02e203dc005003200446e08491007a11ec1bb808d0d8a0a5441690dd06de0e6485e83b28033001401e802d0d7e1ae416482ad0d7a0374149863700320a3c03f807b01a602ec485860481a701ec31b847b0aaa02ec62c8d451bed02ee155841c80f70ae41864019800a00b406e803d08f600646e081370bc9001601e802d0a96001400882e9096a035417f80fd04e207440978202800b00b42a5847b007a0aac35c86bf01ba0ee41498637000a01ec03182ff017609440f984d081773454116407b80a200f4016854b0489014601686bf02220942002c03d005a037431b82930556152c35c83b90c820ab40ad847b0d7e0b2415c8043028a17e4319806302ea134425c82ff04ea0eb40cc83211e661df47af8f8d1da6034c24481cf00a2001201ec02d055a00f401182ab00020b4c2e686bf0d721af408986030e02199c03d816708321d9415c8445017603ec0d8806b0245059e01682ad007a008c155800105a61af435f832e80f700b4156803d0046000415582d30d7a180c38086b90e120d0c0dd403d805a00f433382ad05561af435c86bf0bfe180c1db83a307520bb415990790c7a01ec056847d05aa062201ec03d005a1af40898167072e059c2038011049f0b8c1eb416780221af412786610c060e240b384e4849f1afc04685891f0e0e2423c408d8022035404680fc82270ab415586bd01ba11bc7ed8289076218f2072c58d1eed00f6016854b08f61af4127801101ca139406a84b50b9a198430183891e0200f2072c02d049e152c08980e4849f1af432d84411fb5044e15682ab0d7e119400884e5049e0e2431e811288cb003c1c48fda88b7334c5918cf7196634045c88ce909d217f20c6ca11142e26844d98a0113ee286c50385d909d20632229cf6708a508f62748c6c82f729dc0bd823d18c5115e22f838108b6107a229ca7b038e0ffa222c5930e06196c06a808d087f334c67b85371965106662c855505031b0c1ff82810dd90f9e1388fb087af004404443979d7e17ea19ac19517ed0b8e78c83730d8e119a07ec011164603f45fb42db8e0a173a122c47b0bf107ce13a8faa83af39347e440e58022357c248847b096a035417f85f10d8e13cc07284b108a600f2072c27101ca2062016c02d057507162fa8a5682fb29545208a8d124e28ba052c9810a76260a016c2bf014a00b47748133026a0434088810702fa071433187030b16061e0c383e6838b051408082930c6e071478c85f308d60f5c25f86f916750716008813d08f61cfc19a417d828a040468a83970c1e10640be812794861be4093417d8bf6040468a83970c1e0b8c62c847b05b6172c0e287a1070211142ad83c30e1a10843c381d704ca05f20ebcc5919320c0c0e882030df207cc12281d683e73cb478f81f31b1d080e5c68b5504062cea181ccf103522fba16dc1450b22124428a82db0605106600881ed0cb2019432881fd091a29ec1388456872f31640a2847b052618dc19a80890a82181407886f904f2049c1d281d11e650cd62aa84011bed0b8e05c82e2805b029415f8ee900590c1e1cc8c6c81ff074407f84ba85d33d04290850e85cf1fc475a411f8af2160c4f640ff8016075a016c133026a04340888107006a03fc174802d002213342c780d5023e0bfa016c1ed0cb2172c032802d0ca20e04232863b0e1a134c44c842081ff044417184a5066a03fc02c42e38c6e0a4c183847b1a2a17e4268806305fe09d470d40a59dd2029211dca31151e2a1c2f68a6c811b37047a084b104761764336819514622a1c0468a6c84773d042a3419584e619b4343880710121fec3f98e191d6a2a9a072c41901421a1c100866d1719029605282bf0222065430082bf014a04440ca8107021a005407285c8832b11ec0ca8011080e3c641b984910b0d065623d8fdb08de18f41d48d15072e3f6c237863d0752155417140a59dd20292050c0a10ffe08ec73085e881ab3d0430f40a5857e03540998111006a18cc0528195002212d417f845305cd029615f80d5026600d4088863308f6105c0088491096a0dcc25882ff0d8e1434416881909e6437420c80a50a55105e01a85dd0cb63f6c237863d0742105c21f85ce85b7004424882db024d0f9e0a280110a1100662aa83e700310a9e5188aef15be09c415346258a6e2c42311ccd10a6e32ba30fc50d131101de03b89c886072af45f98bd316760a7436985d51b22002a16dc271060606a47d882db1719187650d8a11142a15fc38b461789221644093814500221454044861706072e141818cf68c2f06a429b82db19a1049e23d8a311486295c0938a86838b07a40e081c50f49183e1df86059422280429b89f68b9719643b6864f0d6a08c22e4c5fb0612)) (q (ReplayFast.packedGroup 6 0x2c65c984111d69016e02d8b888157131c2498a110c3a26cc50a8041071611e2021c3f9000a124c31b804280f709e40df4043800a124c08880430169019e59081e880b733f467f8cfb16320d4c09d404f801600ce1fc80108017001432f800b006612dc02d80c503da02ac179804f01620c9c00c814500f6131c2a086f9008e2c645778b1f00be2b7a023c6f90172051414e80470c1e03ec081839909f2378403387e28207144464040fb9952034e6ac8bc4808f285467d8303008e2fba03dc00500b6197c019800b0156013c25b82f301a601ea00cc0190045034e37c83f3063e1022058c7090e1a1ad4291407b800a002c019865f096e0ffa027c5dd0b8e3afc08d804f01620afa02dc0050cbe00cc25b800b00d2051402d80b900f614c406980dd81f62bba069c65f096e183c7a280b7853a1be478c80d3063e02da069c29d0df23c646578c970baa077c18f88ad208a1e3428d82ce816f20643f484f90baa040c47f823c80f7001432f8033096e002c2a0805b80160014019865f096e01a40a2856d07fe395c40f83cd08fd00ce00580050066016c03d80b7028a05d42a085310c1e034c07d829d01721f5c39f831f01ba1fc406f810f0206188a087ccf5199617540ef88550a3a184207dc62515f9037e0818ce481bb02e43e785670baa3fcc57e8b0702322c42069c0b90fae32bc6548aef192e17f464f40b7801600cc39f855501a6023e37c81b880f7197c04680b680b700cc00580050cbe03142c9805b011e02c406e863b09921a64142841b0d6a193c1c0845f057601ec15f40dd8b8e117c7ed40d38066002c1ff408da10e3f6a034c15f0bba3f6c23784470c7a084416983b10742041c1a74033800a00cc030c1dd005d00ce0348033000a197c3818571094a002c04680d3000a02c403040d3814600f426380b90fae05d40a284d101a62c7c55e81a515bd034e2638175053a030c1cc8f610baa00e65f980390a55030e5da89e901770ca47cf40a38be22f12046c069098e002c0ba8033028a001432f87030ae212945c68b8916c6017c5aa406980d20232017c023036a00bc177833306860d14141825f0b4a173a034c1dd1dd21ae401180c300d601a405182b2811b00cc252800b0175018601980050cbe1294005808d00b218ec1dd839503aa059434a8061047d02ee1ac85f880c30a34030849481631af435c841b041a1e92046c4a50cbe134c34c828508361ad4327838108560afc15d837b00f704d42104033800a1774223820d042200cc011806385de0ed2019c0330d72106a024c2d30c7900ce7ed815f094a0afc15d8049020e04cc20b82d305da0dfa005c3f9006e0aac212803705360014249865f1036002c6f281750172131c0168033007a1b140288afd160e2c7c27681190baa4212028c0b91bca023405c814d00a202cc5e94051829a1b14276859710aa0ff42ea832917e5010605c89a10162281a01ecce1142a33ec58c85ef17dd00ce26380b902ea2e345bd8b6f171213b4081402d80f62e12005c0370d7e001432f881b001600b4019803d0082406429f88950b3e19da020c0330df2155436186ed0a7e207c3b980410ae61f8201ec063007a053429f831f016626ea01ec53f13f100ce2d1853f007900b62aa802d006600c4028402d8aaa00b44cb40b383521e4a058c6c5142e28042ea816e811b0a746728bdf140e077c19481a91ff501ee5f48cdd142205341f740638a7e264a028caff0dee38f2020ccbb01d62f1a01ec7731f3a2d945b586f71ad100ce2aa86c300661be414e803d00822f8c5e485d503be13b435988550e46147c167404186360ca4376881f029a278a01ecbd501d6335a019cf9d16e22cc437b8032805b1b0c50189ad13f6282c43c86f709da0faa005c0050926197c40d83f9001500661a18345086a0e32005c00b005a0064584402d805a14fc5e58b6901d63332016cbe119da03ac5be40198a7e2bd2005c9fd0a7e2822002c02d0d7e0a6c35c82ad007a00140118051003201041fc808d028a01ec7a08709064e02c405980b9001629dc5408a31148629f40318a86817302e457e86d1163d02e636986d519a1002e3eb8f6708b6175c40087190fa21f8c0058567171902ce6788ccf19c2165c05940b1942e2684369818c811b008c2c581f1213a043c31b84610702117420f407b8aaa00b40028051003200f4011804107f202c2031c59720b5010635e80dd05ea350431b8456803301440028001007a00b435f86b905920064020808d05de1c2405d83430c6e181448590ad1e71010602880191b8200f47a0802d0d720a6c0ba804105d20354362808d00c603fc0e887e30fda1e0c27c817b0baa36d438c85e7087d018e0318a80808300640288005000200f401686bf0d720b2415580dd077218dc020808d0c0a0bbc03d401980a2001401680190172106205dc709068a407427d800281730004011859f08f1012e15585890302012a058c73f08a500662aa803d005a0a6c00c808d87f2001203dc0031e72037c4854051800a000401686b900f61c241a1834505b2014203fc81305cd01ee177800480c729dc53681831525014619981d7018500660a28633003201442fb86ed0dfa06742e2881f0baa360c40981d109d613a453c40518d2e054c6fb40198c6616bc2fb4005807a00b435f80050032004402880630b16) (ReplayFast.packedGroup 6 0x2e617786df0e120d1401187070b560cfc03581b106cd02de09086270931026603f802700161cfc7b3856d14f60ffc36781c680ff00140128001029101462d08481036e0972013c0250046001436f88470e12009c19f802305de01ac0d8813e809707e431381c11f9d009e2f1804a804b002c00286df004a211c151823103423bbc4ad835104ca009c20385fb0c561a6c30d84750f0a2442013c2a3108e06841a882650dbe08c44ad80111f5e0bf4193859508f616842a98077004e01443158d9880a301642af854f03a209c40978b6f0a722d8a013c25901c100960058005004e0144012824f080d01762cb87ca804b009c005800500a211ec36f85e3080a15d4310805d0c4e0f8420783e3028a0094688860f00fe2e4c8558bf9013233e203fc1450526049c139807f0df234e45b1905d16a901fe0a2812704e63c6423d8819074a1df43f4835f02ee0e645aa806381862b7a012c5e30dbe11a41dc821711820094280405188f600442f180511a22316420082c080bb1a1431f40519992183c39f86c30ada29ec1ff848d04e63682013c00b000a1b7c1fa8026808f0044248898913ee27242c181e2804f0a4c01380110dbe121c0ac806300a20d1c24883730d8e0a8c19380471f3e295a023c49104e636140234051952a2e4c6828bf919d608040a682711d95011e59d8bf7008e2f7a013c6df0bc610142ba80270c42189c342400b800a002c42382a31f5e06840288023068618ac21a869b06c20a1c68981a707c620a2028c0050546211c0d08351017a014485e85b280a300140058847054606841a880bd1dde3ebc36f858d02220d34128803b8c3218ac01d400b87f2002a01bc5d703a2081a005d0bd00a2002c01b84911e8200146f2811100fe02dc1bb86c5105a43742ac80b900b20e9c02e84b506de09e403c40b989223d0436288190ee21fa4093827303a205dc0fd877c816f01fc088829309223d042f084b5096209e405b874d0e02104a05bcde50127136c1458d3a80ff044406a85e1074e0cec02c4051800a163402880050dbe163403f811104a2145c38386bb0546166c777863f081e188203fc0050dbe3d3c2ed88470546166c77786270c420fb408880e480c70a4c4c48a1b13664294503804784020534765400b800a1b7c023800a806f00cc00280630dbe002e2f18fb70016008c3838709068a00dc2d9804b87c6127424d8828806f012c22a400b800a1b7c005823112b5002e00286df0bc610143108575001618fc1f0840f07c611e423483b9055600da031c58d008e0044028c023000205c2023c6df0bc6211c15185a70016011c2cd8351004e18ac13482cc808f3edc151858d1e9e008c26a8162804f211c2d386df07ea0a8c2f1859b080a0d4431f862104d20f84049400b8cb6171c0cd84130ed50016002802703ba0064005404193d2281c50a8a1b058e27da00cc01905de0daa005c041021e011c06e80050082043c02380630a82002c08c814501721244028829d016e19ac84e87d70a6208142eb807f09f102de0a280b9016e02aa08cc1451e3202e42488cb319fa2e446698b231a02175418f84e90955044e294811d1d69043e0208005008e043c2b8906318b1043e023855500820a02031c0270046018c00240619cae361c75a40518082183c023c00500c2009e020800b000a0044013810f01ba00140058041004e043c00884c7008e3d14051802d022614c4028853716dd044e002800b0082009c0878601008f004426381130a82011c19480888227182c2fd410f802202e424890391022028c3eb86c7007203f4087803d02262a9c56f8b07029a24fc7b541138bae1b1c05c84c7016a046414e811310022fcc3cb852a82330e642eb8b8d16de2dec0ef8de1046a1f8c28e90b4821f004405c87d701461b1c01c80fd0cca124400a8f4b0c1607a428980b5021e044c66885391899044e14e86c70bb23fcc400878d0fa2249c2178bde821f2e345b78b7b169e077c2188393079e3dbc78a8f72816b2d546428bb50bde31da01cc0110922286c50b89a11366272450385d9053a0534359879d0355009e0058011017212442638041000a009c78c8039016a051402d87e10fe2201c29e810f163e2c8c592827904a5043e0088f190922131c07d8042816b00442638f19007219a402780dd0163004478c8491098e010c03d86c7178a32d4654835f04f23fd203dc7e1105a1e9c3f890dd1b6e14f2027c15f03660434083835721060b5a021cb630d8e02d201cc0b90922286c50b89a1136628044fb85d9053a13a43639044804f010400580052072009c0088d5f0172124426380a30fae1b1c02180fd007217640278afd154e2c9456f84ad160d013e263804f053a01ea01cc4c7007101ee26381df0bb209fc400866d0f2e1562027c0b11719010e0088a1b142e268417c89b280830fe40028043018a16242b886651036013c05c800b0922124c263802d008203f401e86c5006e175c14d807b00a22bf44a18b0680f72e345538b6f16f613b4180403d807a2e22020c9b300822852021c00b009e001402183f900f502ae67e8cff19e233ec58c85ed190501ee24980b90156016c0878b1f154e2c445918b25157a19b42bf807a821f016c36284c7092202d407d90bd1bc903ee36287e1102e1e343d387f10fce14f40b581d8816b12445c68b9120b2))) (q (q (ReplayFast.packedGroup 6 0x2c945c98a1d17f2181c29a400f8016001423d800100aa003c3958de5005a05d40e2827300c62cec5ef814d004e2f1436382370b6e1df2031c00500160004007872b1bca018c0008fbd001f002c0028055052611ec6e0800f16762fcc5f48a57157a2ed437c81df04e612bc3be86c51a460c145f7400f800a002c0008dc1001e3dfc031c02d014605d40d486c70639003e002800b000207dc0078137005901561498a11134226cc85289c9065215fc0d4872f1a36064c69b400b800a11ec00086c30016015403e872b024a018c40b8673062e1b3c376881d104e1e2c3d6817d0aae062a03ec00500160154361847b061e018c3d488170df22e0c52085571671018e36188210f1e21e40be8cf317160f9c5f8405588f6271c4d88a0f02fe267a005c0011efe002c002847b0002045c02a85710e8e1cfa02ac055001e015e361881710420fec376401780ae14bc7ce80eb002d015636188171042395c6fb86a10d96183410381d11455002e0008f7f000a002c08f80270af9002e23d8005004a1be40058027005f387484440279f7a0002005c47b000a002c01286f9000200bc00780270ff900be36180250df21bfc3ce88170fce009c4c589c3137e13844db89c1053a08a2013c6c30fc2201c8128e1d132e12bc4c7400f8bba003c2218fda804b3e744d580198dee0982005c47b12fa25e44bd817f130900168168001800a0004005884705460684009835104120062009c665050a09a4123400b802600bc031800b063e1502005c013005e018c78c80250002001436f800b004602e47a2807d0922009c1028f19087e051429885d7102e081c38b878f0ba2015429b8ee915de0d7c384829b0daa1df419381ef059501561838c968017004c01780631e320094000800500aa05140608491004e017437f87ad00162fe4855860706b5002e24881451e32030c0678bc517de2af40058bd2819f051478c82791f620272060c1451e32178c32f86511a2207f430785410df202242718b250df209e4271877d162212bc56f4055805e018c0008055000902765088b1117d232a436380ba80c742f4012405d93662e1482c8b9317122cec0d48e1e804b00bc00980250a820c7c0028001002600bc012854100c6008c05c81450a621f5c04e805d0bae05d46f286df01821c1c2ca87ca81833304583829d1d5501766698ce900ba33da05bccc119ba14dc64f409d8dbe197c12188470e1212741a285b280c700140008013005e00942a087d702ea379406c8055028a20b406b80b7211e027405d814d0b69015605c85fa804b004c060802480a3023c4d04025802600140008025005e01441fc849300aa1b140ba8de50dfe20b43ce908f0ab240fc03140c381322fda031c6c51bca030c0318de5013202740a690350356373204eca0701762c1a04cca1b01762c8a02accf1163233841fc814d01662fba028c013000a0004012849302ea00bc6f2822713662dbc5c888cf16f62e242768033207e2d52017c0050c8a0004009805100aa131c01780050132027481c808b0dbe0c7c5b18b7b03062e2202ac05100261f5c0028001207202640458145044e035406780e1013a0154017d039123200ba02ac09920721f5c04581451abe1c5c1cc8055193d03866af84910b5a030c40b86ff0fce1e742b4859d1ed6018a06acd5f092226cc5c888cf16f62d540198b88819f001400080992072014404581450026357c25c8969005d022e36f8b030cd202e44b587b71cea089412582b10116095a028c01300a203061fc84c680a30014000801320720264249858d0182038406e82270dbe01441fc80d519d62c9466a90ab0e0e053427680ce81ab000481c80050182037406a40c381ba030c55e40e181ba1b7c0ac8f4f089633f45c48ce1190625a40a684311a2e3b8c25c81710c7d030627880c10db103762c2857918ed030e14e86c501862f4c5fb8bdf0daa175c0a684ed0e29035636280050002026481c80d515fa0384583843315bd035600280010132124436288170fce20b42c6829d01aa008c0b8897312961b543d140d5853a1b1424880d50daa280405d8bd281ab124436286ff0f3a205c3f3882d0b1a03543d1859c81ab1b145fb8bdf0bae41142768bd2811f272433e8a0680a312444d98b6f1722233c5bd859916aa13b4019c4310d8a20b475187171c5e1fe40e9838f029606f2009c0010066004c0288f4518b215b41ff807f8d9e023a03ec6df0cbe090c21d870280a3004c019873f00a23d9c2b683ff0d9e06e2028c0130002001436f85e30cbe19440e081970c420f8c21640138002001403f80230026394426a80508027000481c80330c66001400080991ece01fc019802f029e0c7c00989310a76251a009c02f05de06d41b8826d002601f481c86c30efa128c87c8701056102f636785f68173189c5814099a0721b7c2f1865f108e090c25b82a3070e076a03fc497002100ce00080050066009636f85e30cbe08cc121865118fe070437381970c42103c1f0847902120e9c2994001804a001405c8000804f05142488a1b134226cc50089f7142a002e2eb829d1de5000603f800b01323c6401384911e821f5c00081450a62150405b843f006e29dc53e8537150d02de5088a0100ba281a000c025000a1b7c00080230016176c31380b70d820e0c83882ef0579026601280050132) (ReplayFast.packedGroup 6 0x2fe2002c005001a40a4000800b164a2e4c5fc902d19f202cc0a1814d02aa33aa005c00100120014819877b001a40b403a4005801a0024000800517f200440058016800b003481480090002001400b8011092242ac007ccff0d8a35648168cf8800b003481480090002002c008849121562c945c9800519f2356405986c70286053465a875319d5002e2ed86e1080a171c0058620801b0024000800f098e003400b8491004a009c59d8abd13922fdc5f7829d0d8a40b46e480370dfe20b440c8a570f3a423c33582671f7a2f140188f7f17bd00c60a6830b0c860b7a013c02508a2003c00680010012005c24884c7000a01747de81451e3202643f086ff0f4e201c3ad879d004e09e405d809d115e2c6457781a9006e0d7438b8ea30efa1a1c195832d07360e440e684a9096601c40398354804f268402882eb035500960008009001a005c00784c7004a2fdc5f78bb50b0a1c5c1c583991f7e2f12012c00d001e000400480170922131c8168dc100ba00940a2881701321f9c01380bb15be2c647b58aee804f370426386ff0f3a3dfc028402580020024007800d205a005c7bf84c7004a1b141818484804b131c248805d09de370440b809909721f9c0ae883a802f178c2028f16801b0024000800d002e1dec81980f6802f003c00680090002001400b85df1919005e002800f001a23ac00b80090bb600042218fe71392009400cc27314ad00360078017092200242ed84c700021b8400c800d0ef600148198f1905c63f9c0d9815f07160e8c080801d0892020c36084e70aee027419b874101661b1c17d400d803209e40078017092200242ed84c7000200346e080270bbe19a47f3815f0516110c345877d100e203c36387950f5a0f12013c279004b0a4c6e08491098e177c049400d8012131c000800d08ee0c9c6af808b0922412c36383728033003c00480190ef627740028a112066009200cc017001e218400485db0002006402a8a110bbe3f9c4ee8443004b150c4fb40198012000423b808b008d005e00485db001e00043708405205a177c0fc85c70c4207f4005801704d20d440538297004a015424584ef1e621d042bb8279121d003e00480010dc200442f1902d080a188478b856303f2171c005800f002e0c9c1348351014e0a5c00c8025091613bc79840259fce118c25e401980323fb43a0401984f2395c41387ad0d5d005e1f48fb70bc639f429284491229003e00884050ac640b400789b50a9226fa007d02d0bbe07e40fe800f132e15244c6400f8d9e1bb440f8795204626b42a489a480170fa4316400980020024263800b2156340c5928b93143a2fe40ef86d3053a40b43038ffa80170024263800b0002003c816804f004a005c5f78b3b17e62af44e486c50df21754369829d208a03ec3958fbd17be13ac5e2401780020024005800f205a0094027866b098e005c248805d0032016c36280991032099c336807b163d009678c81f71bc9006650b8a11143628542bf866d0d8a099c40c40178002003c8168009098e1cac0468de5005a05d401e86c50dfe01743ce805104f23ec2007c009001600040078abd1392005c3348019004a40b405840178012003c5da858517e62cec37c84c700022fbc0f0810b2175003e00484c7001600040078279002e19a400c902d0922370401280b115de2b7c58886c700f10096415863d0681005e13c84c7002e2c7c5538adf16321be42c286c50efa017c2578aef08ee2c4200bc279205a3dfc6e084c7005a05d401e80b5095e40ea007c009098e002c0008a17134226cc4f48329053a16140078669003240b450d8a110bb219b432381a903fa091c13688311a421cba007c58513661be450b84c7142a1b14416805f21ba27dc0fb808e8013000436180110012003c00b902d0e5602347de802517e22aec59c8bed17ba2f0c36588790baa014a012c6390d9e1bb440f881d0f2a1e2c1ec8927078206aa00bc009000240a4816830f002e38740268b1c802f04940fb840a8013004400080050012005c39584ff062e3ef43ed86cf1bee1d3c2a2827c802f002400780050022002c00080190c6e009400b86f91655005e6df80270062005a012cdbf0022197c37084ef03ee0b2427f80170e6a1a443a78031095e1b3c3ac83bd04da360c6a581f4802f1b0c40b88211cae21e455b4009801e0014008800104f2005c395808d0c6e3ef439f80090646015a004c6f70df234fc54f80090049005e0028001002e316419180571efe0fda00cc0690015005e0078279000a0044361800b00021b8427781f7059201a400b863700c600c400c83851b29006600c8a9e80c71b0c72b88211c6e009637b86f91a5e077c5ba400f800a003c4c589bf134615fc03f400f800a00440008323001e1cac7de873f004a1be4017400f8002018c7bf80050afa00440058069001d018e002857d06461b0c00081f7004a1be470e88171bae266a013c6cf1bee0ef439a8691198e09f2007c6c3001e26e44e189a3136e13fc4e0831f00bd003e3618323017a266c4c889951332263c37b805e80170004005902d0022003c54a8b25172628745fc86071a0a09c4241400f8002002c816801100aa003c5f9833514ad003e000800b205a004402a82e31f7a002c0088001205a015417181f7005a139409b874702220cf2005c47b000a002c00790ab1a06)) (q (ReplayFast.packedGroup 6 0x2fa018c0c91f1e2442017c34b02220aa40b483bb0a160de412f8705084e04c42e7402d8cd20d5c1ba83a102ad009e78583cf19ca3894680401f9436010450e866d142d002600082a905ee002400b8101107a044468a81c1003e164c38186150f420f54008907b005204cc09a844d0786009c0168f691eb20f2434785b3226a0d942dd8d1d187d00b63eb83250b261e847228615028a316448885fb0a6210fc2538421016e0f443868327005e00b4825402f976a21645e2402d84e221ec0198a6c803f005c08880010552002400f83d5005241ec00a8133026a0f0c016863b00b20fc411f402d89a642842e7402793ee26244f4818f142a021c1cc8e28803f00041548017107a0434083800902d21e8432c821b0432019400f802b0c9e3da47ac82c521161bc46be84d905b60c52012c3c70671008e733835b03522a1a00fc65902ca1a6412a84c509a6170416682c30e190026000801702220aa441e81fd0012007c19280dd03820a4c01080052162000c3638e4520960c9c2934003993e000c6314021821a041c0b4821b001600aa00fc32501ba26244fb8a0713d2429436386f7075d0026154883d038204340838111052605a4008821b00560024005c169020e0434032907b026a244431b863d0cb60e84301400982d2004410d802b0aaa002408f801f052611bc13184c3014a002c6fb401f802218dc31e83a11fb5005e3b38000802734f4825400580222fcc0028bf8801f0aa4006c3191afe0ce2005c2751a7d00264dd853b137100165fb8abd02262ed45fb843117bd000e5778cb5195e005c65940018002000c0048f7f00090026393820902720bbc05384fa800b000c000902d000a00442638009108e0a8c69985950b620c9c1a880af01520994007800b1ade016400680130a86164200ec01101a5003600e8ca88017000c0048d33000a00444238595000240b415185b106a202bc0548265001e154c2638077028a0c9c7b38593018a164400e800d00162af451881d1054d002e82d800a803b2c440bc8b84801f1c9c7de87470e02243426e400980060004816800500223d9c01680091f7a028c00f80fd001e20bc01e86c71bca131c00e8021160e16e4283871680430a74363847f105a1e3486e802109d6053418081ab17e500865ef892719c900763638de5098e2cec5c68aa7119e234c0d4823908e61d4470b800d0fe240bc150829f07360e441378277066219d485f400f800a004400080091f7a028c001902d005a1b84007801d0a86016200ed0630cc61c9c00e815f03660434083812906ae11c427a824d02a214b200fc6c70022285c4d08a070da613ac01c400f8022028c0168de5098e3d9c20380fd038a003c73586c71bca007a007c6c7043a2cea004c003000240b40028011005a37942638f670dc20564393844b001e028c2c986c7018a08c420380fd038a0084004803d20ee03fa004c011038a03f426386610c62383401f80090402008c58f8adf0e922c1a011c0b5010e37b4702814d004d00860e286c71bca15ac734801f853a0414384400f800a0044000902d0dc213bc08882c9001e02b4057801f1c4e235445983510229003e00081110eba0e2c3a384ef205a0014008833d007a003c02c846d073e0b92007c0111bca131c2c0854c800b000c00086e10836031c002826912b5001600180010dc2196420d80c7000a099413481f902ca1a64264863a801b131c59d8d591709002e6ac8bde8013004459d8a43136609c404a40058dc203e420d8013018d000e00080050046002400583e50ef600340018021003e079c6fd8f1680070004002802300160f9400482ef0e4e1b843848003099601ac0d881c3084203bc1d58362801b0d0c151400b80020014011800901a21b840ee902d1efe0bbc0338709064e0d141a182dd001a18dc0a2873f0dc2056400786f9004a002c0178b1f16322c44583831f0b72141c3a8402f8c6e0c7c0178cf519ca053482d85b71dcd00be18f829d0df218dc369802f03be3b240a68ce101be14143a8402f942a100c503402783be3392005c00b195d009639f86f9063e015a007c00f03ba2e344d98aa7170a077c7c085b70b7a3e0c77b81b107b5003e007806f0a8a2dfa007c9a716ba07fc54d400d8012001417780230cce0ea4466400b95de27dc7188c9e801300140008009004640b4005801f1ca61afc774400b80460f9439382ef093e1b84384800300d606c40e1842101de09241b14009800200140ee80090c6e0fe481680230dc20bbc11786e1093e000c03581b108520f7c1e181408013001401180010dc240b400685df03d20fe40048f7f044a164c0ac896b0016003c0128d031a0a33ac54a8b251726077c0a6812c804b003c0128b1f164606545184025801e3d0402180251e8212446e08027047606541398201195e02843638818804f32cc6438a930d8e12bc736402599ee33d46408cdd002f10c4089400f8922285c4d089b3143627dc503818f13121b4c2ec86c709d6026a005c0050002008c2ef83f9205a00247bf859312d6002c18786810c72146470e400d85563ba2005c001000a40b41fc80091efe164c005896b001a17143c48061063e287a006cf6718b2015a005c001000a40b41fc8009099e31642c9896b0b5e00ba004c65b04421c0a002c001001200348148005002e004424890ab001e) (q (ReplayFast.packedGroup 6 0x1c7bf800e8007001c3708001038241ec7728021043e1d9c0028083000500160e4884705c220a2001c0010552001c00185d30dc23b9401087671afa0c541938085002239140048de5043e3754273907b026a0404074832502d205b41708005028a009c00e800b086a10841c58ea90ea23402005c0070dc2000415480590c763bac11f400585521d9c6be8315064e00447228de5043e07240748325038205a475f8661002a09ec34c826d000a1d047988d4f183632bc0ef825a800b28444fb854313b9000e00386e100020aa40058311000613dc2d4856f0d8219346e940038002002c1a48327010a0024149800720f6070400f80210022087c6f283251c8a1d9c07481c905c2004c0998135118a326400d8607005e00640028d4f000500860038001055205a410d8081004a005a00fc16d000d002e0638006801340b4003c001010a007c0038f45004200043b38107021a007c00385c302d2002433282b1041e0c4401583d3035a0abc1268d4d0d310026000802106920c9c004800b002203a43b3800720f604cc01a860f1e32041c0868135003e00a40448323004500a615481690dbe067c2118191041e0c640958846804700440a281eb0c6e10fc04489110dea35ca010c007003e3d140008169055241ec3b3810d020e001c00f82b709fa108c1e58009001603a409980350046008406240238022183c78c8089064607f421f80ab0dea0da4102401f8002007c003858b081a002401481450016004483d8767026600d478c860f005a0c9c013803103a2008a018ca9314ae2a5437a8f9e805b001c00082a9001200a483d8767026600d400f858b081a183c083810d026a05a422c83cb0382006c36f819f0d8204ac387401b8526006a014c0e90001009e678832517de0bc467e4023864a3a8c0b98bf70f4e008a00fc00700020aa40b48767021a041c00f80270dbe211c0cf901d0d8204ac18c81c10075009e00082a904d6007c0058011001200043b380e9000e41ec09980350c1e04d42e181690bf600a47ac802d1a3a009c1e4402d8012002c008800101d21d9c83d8133026a001c01a83251abe183c014801f028a1a3c3818021064e10fc29884f90dea007402f81028053357c1928c99087e14c438b808903521742013c4350692008622c855d0e19007e0058011064a00240008767020203a46af800720f604cc01a860f1a2a03c400c8145087e14c437a8ea30efa0744685400b800e0004005813d008a1d9a005c009000e0004154816920f61d9c0748133026a041c086803500ca008432c829300160c4c1a480270c6e07ac00f89110c09009e36f856510e5007e149863703d624441df400b800205a43b3810d020e41ec09980350552070410d83d30056007c005860e804300043b3810d020e001c14c80010ece0434083821b0549004e50d89f71392284437a84de80130004003816920f61d9c0748133020e043401a80090af619a41ab82b1041e0b4c2fd4009800205a43b3907b021a041c1848007026600d4074839700021d9c83d8007026600d407480090cce00bc6fe85fa801300040b482a90ece41ec083810d0612002400883250526001c0998035026a03a404b8c590c1e00840e08313064e0d240f585fb0c4e004a00cd0b10031004e1168a9314ae1bd4858801280430a4c48885fb0c4e00441928293098200b2004c46f1fb60c140e580090091007e2f186e70c2620a2004c5dd0cb61b7c0258196800f005c0008009000e1ce420a82a9107a009c307801f056a105439c81c102d241ec09a8107021a00ac01082410bf613241ce8fe108410086331824d1222033434c401f801200040038415002e0aa441e8021004e004472281450e721cfc33181fd003e0c9401482150c1e00c41368f691eb20a4407380db1afa113c18a838b064e123c825903d03a22fba018c6630bf6132434c4027800205a410d80ed004b041c086802a8043001c00484150e721802003c007004a000400b8009004219ac81b82a9107a082c15a8637038205a483d80e9026a041c086802b0c1e24442fd8743073a10a2010c0250c6e00041548017107a0704004829300420044722907b01d204d41a381451222286c50b8989143a0db44e440218526070400084a5124200843074025802e000415480310dbe009c01240318002005c004802f8cce05a4083810d05ae0c2438e863c803b00442df801d195100b650d8a1d142e19b44c48a1d1392032c50840278cd2176c24980f3013d00260048007802e0004154883d03821b7c0b480e9020e04340cf86c120e2001c31040258dbe000415485db0d8203a41be8e2d1fb60f5200fc2a9004a373a004c001055205a40048609002e20f40888107056a084c0158011003e03143328593005a00bc018863b00b20e540a38ff9004e3ffc6d38694806320f410584d3035e35f418a803120ae173c05f813107ba1082018c6650e0a0b42017ce090776142c1bc84d3035e35f418a87050d32173c25080e2805b044406285930cca041c30482a902d20dd42ff907b026600b434981af0b9e1694157402d8cca12f412a8090803f005c088800900020aa441e821300221f5c06e82b50c1205a4083802b04160704080802d0c6e007c0018031005e02ac21f8859020500be31b8111055220f40b4852706960c44017816104be107c21483dd00d6) (ReplayFast.packedGroup 1 0x257c7f880070002000c0f2876680070004154800d0006001c3708001055205a410780170c12009407a907b025201b2001c0010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32156 : (runProg 6 (evenMask 217) (s32156,get4 s32156 0) p32156).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h14 h28 h44 h52 h54 h64 h76 h82 h84 h90 h94 h108 h119 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32156 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R Z7810 u52 52),(R u1 Z3 1)⟩,⟨Z1032,(R Z5163 u84 84),Z1032,Z1032⟩,⟨Z1825,Z5656,Z1825,Z1825⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z6953 u82 82),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩⟩,⟨⟨Z247,Z4314,Z247,Z247⟩,⟨Z1207,Z5290,Z1207,Z1207⟩,⟨Z1977,Z5736,Z1977,Z1977⟩,⟨Z2878,(R Z7209 u82 82),Z2878,Z2878⟩⟩,⟨⟨Z440,Z4502,Z440,Z440⟩,⟨Z1461,Z5482,Z1461,Z1461⟩,⟨Z2131,Z5864,Z2131,Z2131⟩,⟨(R u126 Z3207 126),(R Z7444 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z710 7),(R Z5063 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),Z5568,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2365 62),Z6785,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3531,(R Z7625 u52 52),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1073,Z5209,Z1073,Z1073⟩,⟨(R Z1866 u108 108),Z5674,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2665 u119 119),(R Z6995 u28 28),(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u7 Z317 7),Z4346,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1251 57),Z5424,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2024 u119 119),Z5768,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u57 Z2939 57),Z7265,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z535,Z4560,Z535,Z535⟩,⟨(R u62 Z1515 62),Z5503,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u44 Z2198 44),(R Z6345 u119 119),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3335,(R Z7494 u82 82),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z751 71),(R Z5100 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1741,Z5593,Z1741,Z1741⟩,⟨(R u127 Z2430 127),(R Z6816 u52 52),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3610,(R Z7676 u52 52),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3935,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,Z5232,Z1105,Z1105⟩,⟨Z1909,Z5693,Z1909,Z1909⟩,⟨Z2719,Z7059,Z2719,Z2719⟩⟩,⟨⟨Z334,Z4392,Z334,Z334⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z5444,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2061,Z5794,Z2061,Z2061⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7314 u82 82),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4602,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R u127 Z1586 127),Z5523,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u44 Z2250 44),(R Z6545 u28 28),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3386,(R Z7540 u82 82),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z849 65),(R Z5121 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1762,Z5613,Z1762,Z1762⟩,⟨Z2482,Z6858,Z2482,Z2482⟩,⟨Z3707,(R (R Z7732 u52 52) u119 119),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4184 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1158 71),Z5251,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1956,Z5714,Z1956,Z1956⟩,⟨(R u126 Z2809 126),Z7153,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4442,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1393,Z5464,Z1393,Z1393⟩,⟨Z2080,Z5826,Z2080,Z2080⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7385,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u14 Z654 14),Z4662,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1637,Z5548,Z1637,Z1637⟩,⟨Z2334,Z6745,Z2334,Z2334⟩,⟨Z3472,(R Z7587 u119 119),Z3472,Z3472⟩⟩,⟨⟨Z938,(R Z5141 u84 84),Z938,Z938⟩,⟨Z1794,Z5632,Z1794,Z1794⟩,⟨(R u121 Z2542 121),Z6892,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3763,Z7769,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3828,(R Z7821 u52 52),(R u1 Z7 1)⟩,⟨Z1049,(R Z5172 u84 84),Z1049,Z1049⟩,⟨(R u44 Z1833 44),Z5660,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2625,(R Z6961 u28 28),Z2625,Z2625⟩⟩,⟨⟨Z270,Z4324,Z270,Z270⟩,⟨Z1222,Z5299,Z1222,Z1222⟩,⟨(R u7 Z1987 7),Z5750,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z7228 u28 28),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z470 76),Z4516,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1471,Z5488,Z1471,Z1471⟩,⟨Z2161,Z6041,Z2161,Z2161⟩,⟨(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),Z7455,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),(R Z5071 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),Z5575,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2380 126),(R Z6791 u52 52),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3550,Z7635,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,Z5215,Z1077,Z1077⟩,⟨(R Z1870 u108 108),Z5678,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2697,Z7010,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z321 71),Z4356,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5431,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2038,Z5772,Z2038,Z2038⟩,⟨(R u57 Z2943 57),Z7273,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z575 76),Z4570,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1554,Z5510,Z1554,Z1554⟩,⟨Z2233,Z6423,Z2233,Z2233⟩,⟨Z3352,(R Z7506 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u14 Z774 14),(R Z5106 u84 84),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1750,Z5598,Z1750,Z1750⟩,⟨(R u127 Z2439 127),Z6832,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3616,(R Z7691 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4142 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1126 u94 94),Z5237,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1920,Z5698,Z1920,Z1920⟩,⟨(R Z2744 u54 54),Z7073,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u7 Z338 7),Z4404,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1362 u28 28),Z5448,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2068,Z5799,Z2068,Z2068⟩,⟨Z3018,(R Z7330 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u14 Z605 14),Z4614,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u127 Z1594 127),Z5527,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u44 Z2259 44),(R (R Z6711 u52 52) u119 119),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3425,(R (R Z7555 u52 52) u82 82),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z856 65),(R Z5125 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1766,Z5618,Z1766,Z1766⟩,⟨(R (R Z2501 u108 108) u128 128),Z6864,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3713,(R Z7742 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4204,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u71 Z1169 71),Z5258,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1962,Z5719,Z1962,Z1962⟩,⟨(R u126 Z2816 126),Z7160,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4462,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u76 Z1426 76),Z5468,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u57 Z2086 57),Z5833,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3060 121),(R Z7398 u82 82),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u14 Z659 14),Z4688,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R Z1653 u94 94),Z5553,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2344 u125 125),Z6756,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3500,Z7599,Z3500,Z3500⟩⟩,⟨⟨(R Z967 u84 84),(R Z5146 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1805,Z5636,Z1805,Z1805⟩,⟨(R u121 Z2550 121),Z6911,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3780,(R Z7780 u52 52),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R Z7830 u52 52),(R u65 Z19 65)⟩,⟨Z1056,(R Z5176 u84 84),Z1056,Z1056⟩,⟨Z1848,Z5665,Z1848,Z1848⟩,⟨(R Z2637 u52 52),Z6974,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R Z295 u78 78),Z4332,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1229 u84 84),Z5307,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u7 Z1996 7),Z5756,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2920,Z7242,Z2920,Z2920⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4528,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1487,Z5492,Z1487,Z1487⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6195 u28 28),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3317,(R Z7472 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z736 71),(R Z5092 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1720,Z5582,Z1720,Z1720⟩,⟨(R u126 Z2391 126),(R Z6799 u82 82),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3579,(R Z7647 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,Z5220,Z1082,Z1082⟩,⟨Z1879,Z5683,Z1879,Z1879⟩,⟨Z2704,Z7022,Z2704,Z2704⟩⟩,⟨⟨(R u71 Z326 71),Z4362,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),Z5435,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2047,Z5783,Z2047,Z2047⟩,⟨(R u57 Z2947 57),(R Z7282 u119 119),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z583 76),Z4580,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1559,Z5514,Z1559,Z1559⟩,⟨(R Z2239 u108 108),(R Z6447 u119 119),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3359,(R Z7516 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z801 76),(R Z5112 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1754,Z5602,Z1754,Z1754⟩,⟨(R u127 Z2446 127),(R Z6840 u28 28),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3642,Z7706,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4158 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),Z5242,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1924,Z5703,Z1924,Z1924⟩,⟨(R (R Z2767 u119 119) u125 125),Z7101,(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z4414,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1366 u28 28),Z5454,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2072,Z5809,Z2072,Z2072⟩,⟨(R u57 Z3032 57),Z7347,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z641,Z4636,Z641,Z641⟩,⟨Z1600,Z5534,Z1600,Z1600⟩,⟨Z2313,Z6726,Z2313,Z2313⟩,⟨Z3446,(R Z7568 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z877,(R Z5130 u84 84),Z877,Z877⟩,⟨Z1776,Z5622,Z1776,Z1776⟩,⟨(R (R Z2506 u108 108) u128 128),Z6871,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3737,(R Z7749 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4218,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1193,Z5270,Z1193,Z1193⟩,⟨Z1968,Z5727,Z1968,Z1968⟩,⟨Z2829,Z7176,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z418 65),Z4478,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 Z1433 90),Z5473,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u121 Z2115 121),Z5841,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3119 u122 122) u128 128),Z7412,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u14 Z667 14),Z4704,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5559,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2348,(R Z6762 u52 52),Z2348,Z2348⟩,⟨Z3512,(R Z7610 u52 52),Z3512,Z3512⟩⟩,⟨⟨Z973,(R Z5151 u84 84),Z973,Z973⟩,⟨Z1815,Z5644,Z1815,Z1815⟩,⟨(R (R Z2581 u52 52) u54 54),Z6923,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3786,(R Z7786 u119 119),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3841,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1064,(R Z5187 u84 84),Z1064,Z1064⟩,⟨Z1857,Z5669,Z1857,Z1857⟩,⟨(R Z2661 u119 119),Z6986,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R u7 Z302 7),Z4340,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1234 u84 84),Z5419,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u71 Z2012 71),Z5761,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2928 u119 119) u128 128),(R Z7251 u28 28),(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩⟩,⟨⟨(R Z514 u12 12),Z4548,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5497,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2189,Z6299,Z2189,Z2189⟩,⟨Z3325,(R Z7478 u119 119),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z745 71),(R Z5096 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1729,Z5589,Z1729,Z1729⟩,⟨Z2412,Z6810,Z2412,Z2412⟩,⟨Z3594,(R Z7665 u52 52),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1098 u54 54),Z5227,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z1902,Z5688,Z1902,Z1902⟩,⟨(R Z2715 u84 84),Z7047,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u71 Z330 71),Z4380,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1317 90),Z5439,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2054,Z5790,Z2054,Z2054⟩,⟨(R u121 Z2957 121),Z7298,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4592,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R Z1577 u63 63),Z5518,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u44 Z2244 44),Z6503,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3378,(R (R (R Z7529 u28 28) u52 52) u82 82),Z3378,Z3378⟩⟩,⟨⟨(R Z808 u78 78),(R Z5117 u84 84),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1758,Z5609,Z1758,Z1758⟩,⟨(R u44 Z2461 44),(R (R Z6846 u28 28) u52 52),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3651,Z7715,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4176 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),Z5247,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1951,Z5710,Z1951,Z1951⟩,⟨(R u126 Z2800 126),(R Z7130 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4430,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1388,Z5458,Z1388,Z1388⟩,⟨Z2076,Z5819,Z2076,Z2076⟩,⟨(R u121 Z3046 121),Z7364,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z649 u78 78),Z4652,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5543,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2320,Z6740,Z2320,Z2320⟩,⟨Z3456,(R Z7578 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z888 u26 26),(R Z5134 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1787,Z5627,Z1787,Z1787⟩,⟨(R u57 Z2518 57),(R Z6876 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3757,(R (R Z7757 u28 28) u52 52),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4228,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1200,Z5277,Z1200,Z1200⟩,⟨Z1973,Z5732,Z1973,Z1973⟩,⟨Z2848,Z7196,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z428 65),Z4486,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1450,Z5477,Z1450,Z1450⟩,⟨(R u121 Z2123 121),Z5850,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7424 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u14 Z677 14),(R Z5058 u84 84),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u65 Z1689 65),Z5563,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6779 u82 82),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3522,Z7618,Z3522,Z3522⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5157 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1819,Z5650,Z1819,Z1819⟩,⟨Z2589,(R Z6936 u28 28),Z2589,Z2589⟩,⟨Z3801,(R Z7801 u52 52),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3824,(R Z7815 u52 52),(R u1 Z4 1)⟩,⟨Z1044,(R Z5165 u84 84),Z1044,Z1044⟩,⟨(R u44 Z1827 44),Z5657,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2611 u82 82) u122 122),(R (R Z6957 u52 52) u82 82),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩⟩,⟨⟨(R u14 Z261 14),Z4316,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1210,Z5294,Z1210,Z1210⟩,⟨(R u7 Z1981 7),Z5741,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2888,Z7216,Z2888,Z2888⟩⟩,⟨⟨(R u14 Z447 14),Z4506,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1464,Z5484,Z1464,Z1464⟩,⟨Z2136,Z5866,Z2136,Z2136⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7446 u28 28),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),(R Z5064 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),Z5569,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6786,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3534,(R Z7630 u52 52),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1074,Z5210,Z1074,Z1074⟩,⟨Z1867,Z5675,Z1867,Z1867⟩,⟨Z2693,(R (R Z6999 u28 28) u52 52),Z2693,Z2693⟩⟩,⟨⟨(R u71 Z318 71),Z4348,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1253 57),Z5426,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2030,Z5769,Z2030,Z2030⟩,⟨(R u57 Z2940 57),Z7266,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z545,Z4562,Z545,Z545⟩,⟨(R u62 (R u14 Z1516 14) 62),Z5504,(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨Z2204,Z6405,Z2204,Z2204⟩,⟨Z3339,(R Z7495 u82 82),Z3339,Z3339⟩⟩,⟨⟨Z758,(R Z5102 u84 84),Z758,Z758⟩,⟨Z1744,Z5594,Z1744,Z1744⟩,⟨(R u127 Z2433 127),Z6822,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3613,(R Z7677 u119 119),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3947,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1118,Z5233,Z1118,Z1118⟩,⟨Z1911,Z5694,Z1911,Z1911⟩,⟨Z2735,Z7062,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z335 7),Z4394,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,Z5445,Z1341,Z1341⟩,⟨Z2062,Z5796,Z2062,Z2062⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7320,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z599,Z4608,Z599,Z599⟩,⟨(R u127 Z1588 127),Z5524,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u44 Z2253 44),(R Z6547 u28 28),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3388,(R Z7546 u82 82),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z851 65),(R Z5122 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1763,Z5614,Z1763,Z1763⟩,⟨Z2484,Z6860,Z2484,Z2484⟩,⟨Z3708,(R Z7734 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z164,Z4194,Z164,Z164⟩,⟨(R u71 Z1161 71),Z5252,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1957,Z5715,Z1957,Z1957⟩,⟨(R u126 Z2812 126),Z7155,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4444,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u90 Z1421 90),Z5465,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2081,Z5829,Z2081,Z2081⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7386 u52 52),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u14 Z656 14),Z4666,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1638,Z5549,Z1638,Z1638⟩,⟨Z2336,(R Z6747 u119 119),Z2336,Z2336⟩,⟨Z3489,(R Z7590 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z940,(R Z5142 u84 84),Z940,Z940⟩,⟨Z1797,Z5633,Z1797,Z1797⟩,⟨(R u121 Z2544 121),Z6895,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3775,Z7770,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3829,(R Z7822 u119 119),(R u1 Z14 1)⟩,⟨Z1051,(R Z5173 u84 84),Z1051,Z1051⟩,⟨(R u44 Z1836 44),Z5661,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2630,Z6965,Z2630,Z2630⟩⟩,⟨⟨Z285,Z4326,Z285,Z285⟩,⟨Z1223,Z5301,Z1223,Z1223⟩,⟨(R u7 Z1990 7),Z5753,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7232,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u90 Z476 90),Z4520,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1472,Z5489,Z1472,Z1472⟩,⟨Z2171,Z6043,Z2171,Z2171⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7461,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),(R Z5089 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z5578,Z1712,Z1712⟩,⟨(R u126 Z2382 126),(R Z6794 u82 82),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3572,Z7637,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1078,Z5217,Z1078,Z1078⟩,⟨Z1871,Z5680,Z1871,Z1871⟩,⟨Z2698,(R Z7014 u52 52),Z2698,Z2698⟩⟩,⟨⟨(R u71 Z322 71),Z4358,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5432,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2041,Z5775,Z2041,Z2041⟩,⟨(R u57 Z2944 57),(R Z7276 u52 52),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u76 Z577 76),Z4574,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1555,Z5511,Z1555,Z1555⟩,⟨(R Z2236 u108 108),Z6427,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3353,(R (R Z7510 u52 52) u82 82),Z3353,Z3353⟩⟩,⟨⟨Z778,(R Z5107 u84 84),Z778,Z778⟩,⟨Z1751,Z5599,Z1751,Z1751⟩,⟨(R u127 Z2441 127),Z6833,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3617,(R (R Z7695 u28 28) u52 52),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z88,(R Z4146 u84 84),Z88,Z88⟩,⟨(R (R Z1127 u82 82) u94 94),Z5238,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z1921,Z5699,Z1921,Z1921⟩,⟨Z2755,Z7076,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z339 7),Z4408,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1363 u28 28),Z5449,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2069,Z5800,Z2069,Z2069⟩,⟨(R u57 Z3020 57),Z7332,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u14 Z606 14),Z4616,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u127 Z1595 127),Z5528,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6723,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3427,(R (R Z7556 u82 82) u119 119),Z3427,Z3427⟩⟩,⟨⟨(R Z859 u82 82),(R Z5127 u84 84),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1768,Z5619,Z1768,Z1768⟩,⟨(R (R Z2503 u108 108) u128 128),Z6866,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3732,(R Z7743 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4206,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u71 Z1172 71),Z5260,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1963,Z5721,Z1963,Z1963⟩,⟨(R u126 Z2818 126),(R Z7161 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4464,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1427,Z5469,Z1427,Z1427⟩,⟨(R u57 Z2089 57),Z5835,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,(R Z7400 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u14 Z660 14),Z4696,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5554,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2345 u125 125),Z6757,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3501,(R Z7603 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R Z968 u84 84),(R Z5148 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1808,Z5639,Z1808,Z1808⟩,⟨(R u121 Z2551 121),Z6919,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3782,Z7782,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R Z7835 u52 52),(R u65 Z20 65)⟩,⟨Z1058,(R Z5179 u84 84),Z1058,Z1058⟩,⟨Z1851,Z5666,Z1851,Z1851⟩,⟨Z2642,Z6976,Z2642,Z2642⟩⟩,⟨⟨Z296,Z4334,Z296,Z296⟩,⟨(R Z1230 u84 84),Z5308,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u7 Z1997 7),Z5757,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2923,(R Z7246 u52 52),Z2923,Z2923⟩⟩,⟨⟨(R u90 Z486 90),Z4532,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5494,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6245,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3319,Z7474,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z739 71),(R Z5093 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1723,Z5584,Z1723,Z1723⟩,⟨(R Z2396 u78 78),(R Z6800 u82 82),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3589,(R (R Z7650 u28 28) u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1084,Z5222,Z1084,Z1084⟩,⟨Z1888,Z5684,Z1888,Z1888⟩,⟨Z2709,(R Z7025 u52 52),Z2709,Z2709⟩⟩,⟨⟨(R u71 Z327 71),Z4364,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1277 121),Z5436,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2050,Z5784,Z2050,Z2050⟩,⟨(R u57 Z2948 57),Z7294,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u76 Z584 76),Z4582,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1564,Z5515,Z1564,Z1564⟩,⟨(R Z2240 u108 108),(R Z6455 u28 28),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3372,(R (R Z7520 u52 52) u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z802 76),(R Z5113 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1755,Z5604,Z1755,Z1755⟩,⟨Z2449,(R Z6841 u28 28),Z2449,Z2449⟩,⟨Z3645,(R Z7710 u52 52),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4162 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1137 7),Z5243,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1925,Z5705,Z1925,Z1925⟩,⟨(R (R Z2769 u119 119) u125 125),Z7112,(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4415,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1372,Z5455,Z1372,Z1372⟩,⟨Z2073,Z5812,Z2073,Z2073⟩,⟨(R u57 Z3033 57),(R Z7351 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z644,Z4642,Z644,Z644⟩,⟨Z1606,Z5538,Z1606,Z1606⟩,⟨Z2316,Z6731,Z2316,Z2316⟩,⟨Z3451,Z7570,Z3451,Z3451⟩⟩,⟨⟨Z880,(R Z5131 u84 84),Z880,Z880⟩,⟨Z1777,Z5623,Z1777,Z1777⟩,⟨Z2507,(R Z6872 u52 52),Z2507,Z2507⟩,⟨Z3738,(R (R Z7752 u28 28) u52 52),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4220,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1195,Z5273,Z1195,Z1195⟩,⟨Z1969,Z5728,Z1969,Z1969⟩,⟨Z2831,(R Z7178 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z421 65),Z4481,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5474,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u121 Z2117 121),Z5844,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z7416,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u14 Z669 14),Z4716,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1659,Z5560,Z1659,Z1659⟩,⟨(R u62 Z2351 62),Z6772,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3517,Z7612,Z3517,Z3517⟩⟩,⟨⟨Z976,(R Z5153 u84 84),Z976,Z976⟩,⟨Z1816,Z5645,Z1816,Z1816⟩,⟨(R (R Z2582 u52 52) u54 54),Z6926,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3787,Z7797,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1067,(R Z5188 u84 84),Z1067,Z1067⟩,⟨Z1860,Z5670,Z1860,Z1860⟩,⟨(R Z2662 u119 119),(R Z6990 u52 52),(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨(R u7 Z304 7),Z4341,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1235,Z5421,Z1235,Z1235⟩,⟨(R u71 Z2016 71),Z5762,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2929 u119 119) u128 128),(R Z7254 u28 28),(R (R Z2929 u119 119) u128 128),(R (R Z2929 u119 119) u128 128)⟩⟩,⟨⟨(R Z515 u12 12),Z4554,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 Z1504 62),Z5499,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u44 Z2193 44),Z6305,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3326,(R Z7490 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z746 71),(R Z5097 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1732,Z5590,Z1732,Z1732⟩,⟨(R Z2426 u63 63),Z6811,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3595,Z7667,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1100 u54 54),Z5229,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z1903,Z5689,Z1903,Z1903⟩,⟨(R Z2716 u84 84),Z7055,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z331 71),Z4382,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z5440,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2057,Z5791,Z2057,Z2057⟩,⟨(R u121 Z2961 121),Z7301,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4594,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R Z1578 u63 63),Z5519,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u44 Z2245 44),Z6513,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3382,(R (R (R Z7530 u28 28) u82 82) u119 119),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z814 1),(R Z5118 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1759,Z5610,Z1759,Z1759⟩,⟨Z2463,Z6850,Z2463,Z2463⟩,⟨Z3672,(R Z7716 u52 52),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4178 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1146 7),Z5248,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1952,Z5711,Z1952,Z1952⟩,⟨(R u126 Z2803 126),(R Z7131 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4432,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1390,Z5459,Z1390,Z1390⟩,⟨Z2077,Z5820,Z2077,Z2077⟩,⟨(R u121 Z3047 121),(R Z7375 u52 52),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4654,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5544,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2323,Z6741,Z2323,Z2323⟩,⟨Z3458,Z7581,Z3458,Z3458⟩⟩,⟨⟨Z917,(R Z5135 u84 84),Z917,Z917⟩,⟨Z1788,Z5628,Z1788,Z1788⟩,⟨(R u121 Z2535 121),(R Z6881 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3759,(R (R Z7758 u28 28) u119 119),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4245,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1203,Z5278,Z1203,Z1203⟩,⟨Z1974,Z5733,Z1974,Z1974⟩,⟨(R Z2849 u63 63),(R Z7204 u82 82),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u65 Z430 65),Z4488,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1453,Z5478,Z1453,Z1453⟩,⟨(R u121 Z2125 121),Z5855,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 Z3182 62),Z7428,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u14 Z678 14),(R Z5059 u84 84),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u65 Z1692 65),Z5564,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2360 62),Z6780,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3524,Z7620,Z3524,Z3524⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5158 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u44 Z1820 44),Z5653,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2598,Z6937,Z2598,Z2598⟩,⟨Z3803,(R Z7802 u119 119),Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3825,(R (R Z7817 u52 52) u119 119),(R u1 Z5 1)⟩,⟨Z1046,(R Z5168 u84 84),Z1046,Z1046⟩,⟨(R u44 Z1829 44),Z5658,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2612 u82 82) u122 122),Z6959,(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩⟩,⟨⟨(R u14 Z264 14),Z4320,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1212,Z5295,Z1212,Z1212⟩,⟨(R u7 Z1984 7),Z5745,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7220,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u14 Z458 14),Z4508,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨Z1469,Z5485,Z1469,Z1469⟩,⟨(R u44 Z2138 44),Z5869,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3256 127),(R Z7447 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u7 Z714 7),(R Z5066 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),Z5570,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6787,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3545,(R (R Z7632 u52 52) u119 119),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1075,Z5212,Z1075,Z1075⟩,⟨(R Z1868 u108 108),Z5676,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2694,Z7003,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z319 71),Z4350,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1254 57),Z5427,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2031,Z5770,Z2031,Z2031⟩,⟨(R u57 Z2941 57),(R Z7270 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z573 76),Z4564,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u62 (R u14 Z1520 14) 62),Z5506,(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨Z2226,Z6407,Z2226,Z2226⟩,⟨Z3341,(R (R Z7499 u52 52) u82 82),Z3341,Z3341⟩⟩,⟨⟨(R u14 Z761 14),(R Z5103 u84 84),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1746,Z5595,Z1746,Z1746⟩,⟨(R u127 Z2435 127),Z6823,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3614,(R Z7688 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4122 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1123 u82 82) u94 94),Z5235,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z1914,Z5695,Z1914,Z1914⟩,⟨(R Z2740 u54 54),Z7070,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u7 Z336 7),Z4396,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1353,Z5446,Z1353,Z1353⟩,⟨Z2064,Z5797,Z2064,Z2064⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7322 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u14 Z602 14),Z4610,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u127 Z1589 127),Z5525,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u44 Z2254 44),(R (R Z6563 u28 28) u52 52),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3390,(R Z7547 u82 82),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z853 65),(R Z5123 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1764,Z5615,Z1764,Z1764⟩,⟨Z2489,(R Z6861 u52 52),Z2489,Z2489⟩,⟨Z3710,(R Z7735 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4196,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u71 Z1163 71),Z5253,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1959,Z5717,Z1959,Z1959⟩,⟨(R u126 Z2813 126),(R Z7156 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4448,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5466,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2082,Z5830,Z2082,Z2082⟩,⟨(R u121 Z3058 121),(R Z7387 u119 119),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u14 Z657 14),Z4668,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1640,Z5551,Z1640,Z1640⟩,⟨Z2339,Z6751,Z2339,Z2339⟩,⟨Z3491,(R Z7591 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z943,(R Z5144 u84 84),Z943,Z943⟩,⟨Z1799,Z5634,Z1799,Z1799⟩,⟨(R u121 Z2547 121),Z6901,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3776,(R Z7774 u52 52),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,Z7824,(R u1 Z15 1)⟩,⟨Z1053,(R Z5174 u84 84),Z1053,Z1053⟩,⟨Z1845,Z5663,Z1845,Z1845⟩,⟨Z2632,(R Z6969 u52 52),Z2632,Z2632⟩⟩,⟨⟨Z289,Z4328,Z289,Z289⟩,⟨Z1224,Z5304,Z1224,Z1224⟩,⟨(R u7 Z1992 7),Z5754,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2916,(R Z7238 u28 28),Z2916,Z2916⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4524,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1484,Z5490,Z1484,Z1484⟩,⟨Z2180,Z6051,Z2180,Z2180⟩,⟨(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R Z7466 u52 52),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),(R Z5090 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1713,Z5579,Z1713,Z1713⟩,⟨(R u126 Z2386 126),(R (R Z6796 u28 28) u82 82),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3574,(R Z7641 u52 52),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨Z1079,Z5218,Z1079,Z1079⟩,⟨Z1873,Z5681,Z1873,Z1873⟩,⟨Z2700,Z7016,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z324 71),Z4360,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5433,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2042,Z5777,Z2042,Z2042⟩,⟨(R u57 Z2945 57),Z7278,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z578 76),Z4576,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1556,Z5512,Z1556,Z1556⟩,⟨(R Z2237 u108 108),Z6431,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3355,(R Z7514 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R Z783 u12 12),(R Z5108 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1752,Z5600,Z1752,Z1752⟩,⟨(R u127 Z2443 127),Z6834,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3619,Z7699,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4150 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1128 u82 82) u94 94),Z5240,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z1922,Z5700,Z1922,Z1922⟩,⟨Z2764,(R Z7089 u82 82),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z340 7),Z4412,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1364 u28 28),Z5450,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2070,Z5802,Z2070,Z2070⟩,⟨(R u57 Z3021 57),(R Z7333 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u14 Z609 14),Z4624,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u127 Z1597 127),Z5529,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2295,Z6724,Z2295,Z2295⟩,⟨Z3428,(R (R Z7559 u52 52) u82 82),Z3428,Z3428⟩⟩,⟨⟨Z868,(R Z5128 u84 84),Z868,Z868⟩,⟨Z1771,Z5620,Z1771,Z1771⟩,⟨(R Z2504 u128 128),(R Z6867 u52 52),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3733,(R (R Z7746 u28 28) u52 52),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4214,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1182,Z5266,Z1182,Z1182⟩,⟨Z1965,Z5723,Z1965,Z1965⟩,⟨Z2826,(R Z7162 u119 119),Z2826,Z2826⟩⟩,⟨⟨(R u1 Z398 1),Z4474,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u76 Z1430 76),Z5470,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u57 Z2095 57),Z5838,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7405 u82 82),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u14 Z661 14),Z4700,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5556,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2346 u125 125),Z6758,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3503,Z7605,Z3503,Z3503⟩⟩,⟨⟨Z969,(R Z5149 u84 84),Z969,Z969⟩,⟨Z1813,Z5640,Z1813,Z1813⟩,⟨Z2556,Z6920,Z2556,Z2556⟩,⟨Z3783,Z7784,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R Z7841 u119 119),(R u65 Z22 65)⟩,⟨Z1060,(R Z5181 u84 84),Z1060,Z1060⟩,⟨Z1854,Z5667,Z1854,Z1854⟩,⟨Z2647,(R Z6980 u52 52),Z2647,Z2647⟩⟩,⟨⟨(R Z297 u78 78),Z4336,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1231 u84 84),Z5310,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u71 Z2007 71),Z5758,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2925 u119 119) u128 128),(R Z7248 u28 28),(R (R Z2925 u119 119) u128 128),(R (R Z2925 u119 119) u128 128)⟩⟩,⟨⟨Z493,Z4540,Z493,Z493⟩,⟨(R (R Z1496 u94 94) u125 125),Z5495,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2187 u122 122),(R Z6255 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3321,Z7476,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z740 71),(R Z5094 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1724,Z5587,Z1724,Z1724⟩,⟨Z2401,(R (R Z6804 u52 52) u82 82),Z2401,Z2401⟩,⟨Z3591,Z7654,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1087,Z5223,Z1087,Z1087⟩,⟨Z1898,Z5685,Z1898,Z1898⟩,⟨Z2713,(R Z7026 u119 119),Z2713,Z2713⟩⟩,⟨⟨(R u71 Z328 71),Z4372,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1279 121),Z5437,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2052,Z5786,Z2052,Z2052⟩,⟨(R u121 Z2955 121),Z7295,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z586 76),Z4584,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1565,Z5516,Z1565,Z1565⟩,⟨Z2241,(R Z6495 u28 28),Z2241,Z2241⟩,⟨Z3373,(R (R Z7523 u28 28) u82 82),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z803 76),(R Z5115 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1756,Z5606,Z1756,Z1756⟩,⟨Z2454,(R Z6842 u28 28),Z2454,Z2454⟩,⟨Z3647,Z7712,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4172 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),Z5244,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1945 u54 54),Z5708,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R Z2770 u125 125),Z7121,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z4416,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1373,Z5456,Z1373,Z1373⟩,⟨Z2074,Z5814,Z2074,Z2074⟩,⟨(R u57 Z3034 57),(R Z7353 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z646 u78 78),Z4644,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1608,Z5540,Z1608,Z1608⟩,⟨Z2318,Z6733,Z2318,Z2318⟩,⟨Z3452,Z7572,Z3452,Z3452⟩⟩,⟨⟨(R Z885 u26 26),(R Z5132 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1779,Z5625,Z1779,Z1779⟩,⟨(R u57 Z2509 57),(R Z6873 u119 119),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3739,(R Z7754 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4224,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1197,Z5274,Z1197,Z1197⟩,⟨Z1971,Z5729,Z1971,Z1971⟩,⟨Z2837,Z7182,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z422 65),Z4483,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u76 Z1439 76),Z5475,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2119 121),Z5845,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7417,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u14 Z675 14),Z4722,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u1 Z1663 1),Z5561,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2354 62),Z6773,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3519,Z7613,Z3519,Z3519⟩⟩,⟨⟨Z982,(R Z5154 u84 84),Z982,Z982⟩,⟨Z1817,Z5647,Z1817,Z1817⟩,⟨(R Z2585 u54 54),Z6933,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3789,Z7798,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1070,(R Z5190 u84 84),Z1070,Z1070⟩,⟨Z1863,Z5672,Z1863,Z1863⟩,⟨Z2663,(R Z6992 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z305 7),Z4342,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1248 57),Z5422,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2018 71),Z5764,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2933 57),Z7258,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z519,Z4556,Z519,Z519⟩,⟨(R u62 Z1509 62),Z5500,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u44 Z2194 44),Z6325,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3328,(R (R Z7491 u28 28) u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z748 71),(R Z5098 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1739,Z5591,Z1739,Z1739⟩,⟨Z2428,Z6812,Z2428,Z2428⟩,⟨Z3596,Z7673,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3914,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1101 u54 54),Z5230,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z1905,Z5690,Z1905,Z1905⟩,⟨(R Z2717 u84 84),Z7056,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u71 Z332 71),Z4384,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5441,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2058,Z5792,Z2058,Z2058⟩,⟨(R u121 Z2962 121),(R (R Z7310 u28 28) u82 82),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4596,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R Z1579 u63 63),Z5521,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u44 Z2247 44),(R Z6525 u52 52),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3384,(R Z7532 u82 82),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z817 1),(R Z5119 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1760,Z5611,Z1760,Z1760⟩,⟨(R u44 Z2472 44),Z6856,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3677,Z7718,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z141,(R Z4180 u84 84),Z141,Z141⟩,⟨(R u7 Z1148 7),Z5249,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1953,Z5712,Z1953,Z1953⟩,⟨(R u126 Z2806 126),Z7139,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4434,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1391,Z5460,Z1391,Z1391⟩,⟨Z2078,Z5821,Z2078,Z2078⟩,⟨(R u121 Z3048 121),Z7377,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z651,Z4658,Z651,Z651⟩,⟨(R Z1630 u64 64),Z5546,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2325,Z6742,Z2325,Z2325⟩,⟨Z3469,Z7582,Z3469,Z3469⟩⟩,⟨⟨Z922,(R Z5136 u84 84),Z922,Z922⟩,⟨Z1792,Z5629,Z1792,Z1792⟩,⟨(R u121 Z2538 121),Z6889,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3760,(R (R Z7761 u28 28) u52 52),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4246,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1205,Z5283,Z1205,Z1205⟩,⟨Z1975,Z5734,Z1975,Z1975⟩,⟨(R Z2850 u63 63),(R (R Z7205 u28 28) u82 82),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4492,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1455,Z5479,Z1455,Z1455⟩,⟨(R u121 Z2126 121),Z5858,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3183 62),Z7438,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z705,(R Z5060 u84 84),Z705,Z705⟩,⟨(R u65 Z1694 65),Z5566,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2362 62),Z6782,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3525,(R Z7621 u52 52),Z3525,Z3525⟩⟩,⟨⟨Z1023,(R Z5159 u84 84),Z1023,Z1023⟩,⟨Z1822,Z5654,Z1822,Z1822⟩,⟨(R Z2607 u122 122),Z6940,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3805,Z7803,Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3827,Z7818,(R u1 Z6 1)⟩,⟨Z1047,(R Z5170 u84 84),Z1047,Z1047⟩,⟨Z1831,Z5659,Z1831,Z1831⟩,⟨Z2613,Z6960,Z2613,Z2613⟩⟩,⟨⟨(R u14 Z267 14),Z4322,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1217,Z5296,Z1217,Z1217⟩,⟨(R u7 Z1986 7),Z5748,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7221,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4514,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1470,Z5486,Z1470,Z1470⟩,⟨(R u44 Z2151 44),Z5987,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R Z7450 u28 28),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),(R Z5069 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),Z5573,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2377 126),Z6788,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3546,(R Z7633 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,Z5213,Z1076,Z1076⟩,⟨(R Z1869 u108 108),Z5677,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2695,Z7009,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z320 71),Z4354,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5429,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2036,Z5771,Z2036,Z2036⟩,⟨(R u57 Z2942 57),Z7272,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z574 76),Z4568,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1553,Z5509,Z1553,Z1553⟩,⟨Z2232,Z6415,Z2232,Z2232⟩,⟨Z3351,(R Z7505 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u14 Z772 14),(R Z5105 u84 84),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1749,Z5596,Z1749,Z1749⟩,⟨(R u127 Z2437 127),Z6831,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3615,(R Z7690 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4136 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1124 u82 82) u94 94),Z5236,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z1919,Z5696,Z1919,Z1919⟩,⟨(R Z2741 u54 54),(R Z7072 u28 28),(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u7 Z337 7),Z4400,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,Z5447,Z1358,Z1358⟩,⟨Z2067,Z5798,Z2067,Z2067⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7326,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u14 Z603 14),Z4612,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u127 Z1592 127),Z5526,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u44 Z2256 44),(R Z6647 u52 52),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3422,(R Z7552 u82 82),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z854 65),(R Z5124 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,Z5617,Z1765,Z1765⟩,⟨Z2495,Z6863,Z2495,Z2495⟩,⟨Z3712,(R Z7741 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4200,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u71 Z1167 71),Z5256,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1961,Z5718,Z1961,Z1961⟩,⟨(R u126 Z2815 126),Z7158,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4456,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u90 Z1424 90),Z5467,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2083,Z5832,Z2083,Z2083⟩,⟨(R u121 Z3059 121),(R Z7390 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u14 Z658 14),Z4686,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1649,Z5552,Z1649,Z1649⟩,⟨(R Z2342 u125 125),Z6753,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3498,(R (R Z7595 u28 28) u52 52),Z3498,Z3498⟩⟩,⟨⟨(R Z964 u84 84),(R Z5145 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1802,Z5635,Z1802,Z1802⟩,⟨(R u121 Z2548 121),Z6910,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3778,Z7776,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3832,(R Z7825 u52 52),(R u1 Z18 1)⟩,⟨Z1054,(R Z5175 u84 84),Z1054,Z1054⟩,⟨Z1847,Z5664,Z1847,Z1847⟩,⟨(R Z2635 u52 52),(R Z6972 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R Z294 u78 78),Z4330,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1228,Z5305,Z1228,Z1228⟩,⟨(R u7 Z1993 7),Z5755,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2917,Z7241,Z2917,Z2917⟩⟩,⟨⟨(R u76 Z481 76),Z4526,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1485,Z5491,Z1485,Z1485⟩,⟨(R (R Z2183 u108 108) u122 122),Z6059,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u127 (R (R Z3263 u119 119) u125 125) 127),Z7468,(R u127 (R (R Z3263 u119 119) u125 125) 127),(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩⟩,⟨⟨(R u71 Z733 71),(R Z5091 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1718,Z5581,Z1718,Z1718⟩,⟨(R u126 Z2388 126),(R Z6798 u82 82),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3575,(R Z7646 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1081,Z5219,Z1081,Z1081⟩,⟨Z1876,Z5682,Z1876,Z1876⟩,⟨Z2703,Z7017,Z2703,Z2703⟩⟩,⟨⟨(R u71 Z325 71),Z4361,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1274 121),Z5434,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2044,Z5781,Z2044,Z2044⟩,⟨(R u57 Z2946 57),(R Z7281 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z580 76),Z4578,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1558,Z5513,Z1558,Z1558⟩,⟨(R Z2238 u108 108),(R Z6443 u52 52),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3357,(R Z7515 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z791 76),(R Z5111 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1753,Z5601,Z1753,Z1753⟩,⟨(R u127 Z2444 127),(R Z6837 u52 52),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3620,Z7705,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4154 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1132 7),Z5241,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1923,Z5702,Z1923,Z1923⟩,⟨(R (R Z2766 u119 119) u125 125),Z7100,(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z4413,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1365 u28 28),Z5452,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2071,Z5805,Z2071,Z2071⟩,⟨(R u57 Z3022 57),Z7337,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z625,Z4628,Z625,Z625⟩,⟨(R u127 Z1598 127),Z5530,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2310,Z6725,Z2310,Z2310⟩,⟨Z3430,(R (R Z7564 u52 52) u82 82),Z3430,Z3430⟩⟩,⟨⟨Z871,(R Z5129 u84 84),Z871,Z871⟩,⟨Z1773,Z5621,Z1773,Z1773⟩,⟨(R (R Z2505 u108 108) u128 128),Z6869,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3735,(R Z7748 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z194,Z4216,Z194,Z194⟩,⟨Z1187,Z5268,Z1187,Z1187⟩,⟨Z1966,Z5726,Z1966,Z1966⟩,⟨Z2828,Z7173,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z415 65),Z4476,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5471,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u121 Z2112 121),Z5839,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R Z7409 u52 52) u82 82),(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u14 Z663 14),Z4702,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5557,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2347 u125 125),Z6759,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3505,Z7606,Z3505,Z3505⟩⟩,⟨⟨Z971,(R Z5150 u84 84),Z971,Z971⟩,⟨Z1814,Z5641,Z1814,Z1814⟩,⟨Z2560,(R Z6922 u28 28),Z2560,Z2560⟩,⟨Z3784,(R Z7785 u52 52),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3839,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1062,(R Z5185 u84 84),Z1062,Z1062⟩,⟨Z1856,Z5668,Z1856,Z1856⟩,⟨(R Z2660 u119 119),(R Z6982 u28 28),(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R Z298 u78 78),Z4338,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1233 u84 84),Z5418,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u71 Z2010 71),Z5759,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2926 u119 119) u128 128),(R Z7250 u28 28),(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩⟩,⟨⟨Z512,Z4546,Z512,Z512⟩,⟨(R (R Z1497 u94 94) u125 125),Z5496,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6269,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3323,(R Z7477 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z742 71),(R Z5095 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1726,Z5588,Z1726,Z1726⟩,⟨Z2402,Z6807,Z2402,Z2402⟩,⟨Z3593,Z7660,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1088,Z5225,Z1088,Z1088⟩,⟨Z1900,Z5687,Z1900,Z1900⟩,⟨(R Z2714 u84 84),Z7037,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u71 Z329 71),Z4374,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1280 121),Z5438,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2053,Z5789,Z2053,Z2053⟩,⟨(R u121 Z2956 121),(R Z7297 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z589 76),Z4590,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1574,Z5517,Z1574,Z1574⟩,⟨(R u44 Z2243 44),Z6497,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3375,(R (R Z7525 u28 28) u82 82),Z3375,Z3375⟩⟩,⟨⟨Z804,(R Z5116 u84 84),Z804,Z804⟩,⟨Z1757,Z5608,Z1757,Z1757⟩,⟨(R u44 Z2459 44),(R Z6843 u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3649,Z7713,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4174 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),Z5245,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1949 u54 54),Z5709,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R (R Z2771 u119 119) u125 125),Z7122,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4428,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1378,Z5457,Z1378,Z1378⟩,⟨Z2075,Z5818,Z2075,Z2075⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7356 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z647 u78 78),Z4650,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1614,Z5542,Z1614,Z1614⟩,⟨Z2319,Z6735,Z2319,Z2319⟩,⟨Z3454,(R Z7576 u52 52),Z3454,Z3454⟩⟩,⟨⟨Z887,(R Z5133 u84 84),Z887,Z887⟩,⟨Z1782,Z5626,Z1782,Z1782⟩,⟨(R u57 Z2512 57),Z6875,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3756,(R Z7756 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4226,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1199,Z5275,Z1199,Z1199⟩,⟨Z1972,Z5730,Z1972,Z1972⟩,⟨Z2838,Z7195,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z424 65),Z4484,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,Z5476,Z1447,Z1447⟩,⟨(R u121 Z2121 121),Z5848,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7421 u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u14 Z676 14),Z4724,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u1 Z1672 1),Z5562,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2356 62),Z6774,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3521,(R Z7616 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5155 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1818,Z5648,Z1818,Z1818⟩,⟨(R (R Z2586 u52 52) u54 54),Z6934,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3792,Z7800,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1072,Z5208,Z1072,Z1072⟩,⟨(R Z1865 u108 108),Z5673,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2664 u119 119),(R Z6993 u28 28),(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨(R u7 Z306 7),Z4344,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1250 57),Z5423,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u71 Z2021 71),Z5766,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2938 57),Z7259,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u76 Z529 76),Z4558,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 (R u14 Z1510 14) 62),Z5501,(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨(R u44 Z2196 44),Z6327,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3333,(R Z7493 u82 82),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z749 71),(R Z5099 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1740,Z5592,Z1740,Z1740⟩,⟨Z2429,Z6813,Z2429,Z2429⟩,⟨Z3608,Z7675,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3918,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1102 u54 54),Z5231,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1908,Z5691,Z1908,Z1908⟩,⟨(R Z2718 u84 84),(R Z7058 u28 28),(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u71 Z333 71),Z4386,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z5443,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2059,Z5793,Z2059,Z2059⟩,⟨(R u121 Z2963 121),(R Z7313 u82 82),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4600,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R u127 Z1583 127),Z5522,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u44 Z2248 44),(R Z6527 u52 52),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3385,(R Z7533 u82 82),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z823 1),(R Z5120 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,Z5612,Z1761,Z1761⟩,⟨(R Z2478 u64 64),Z6857,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3696,(R Z7722 u119 119),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4182 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1149 7),Z5250,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1955,Z5713,Z1955,Z1955⟩,⟨(R u126 Z2807 126),Z7152,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4440,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1392,Z5462,Z1392,Z1392⟩,⟨Z2079,Z5824,Z2079,Z2079⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7383,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u14 Z653 14),Z4660,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5547,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2332,Z6743,Z2332,Z2332⟩,⟨Z3471,(R Z7586 u52 52),Z3471,Z3471⟩⟩,⟨⟨Z926,(R Z5138 u84 84),Z926,Z926⟩,⟨Z1793,Z5630,Z1793,Z1793⟩,⟨(R u121 Z2541 121),(R Z6891 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3762,(R (R (R Z7768 u28 28) u52 52) u119 119),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4248,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1206,Z5288,Z1206,Z1206⟩,⟨Z1976,Z5735,Z1976,Z1976⟩,⟨(R Z2851 u63 63),(R Z7208 u82 82),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z436,Z4500,Z436,Z436⟩,⟨Z1458,Z5481,Z1458,Z1458⟩,⟨(R u121 Z2128 121),Z5860,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u62 (R Z3194 u54 54) 62) u64 64),(R Z7442 u52 52),(R (R u62 (R Z3194 u54 54) 62) u64 64),(R (R u62 (R Z3194 u54 54) 62) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R Z5061 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),Z5567,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6783 u28 28),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3528,(R Z7622 u119 119),Z3528,Z3528⟩⟩,⟨⟨Z1028,(R Z5162 u84 84),Z1028,Z1028⟩,⟨(R u44 Z1823 44),Z5655,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R Z2608 u82 82) u122 122),(R (R Z6949 u28 28) u82 82),(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,⟨Z3806,(R Z7806 u52 52),Z3806,Z3806⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32156 ok32156)
