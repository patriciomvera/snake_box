import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s29955 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 4832198663) (lf 1071964475802632260) (lf 90117)) (node (lf 125355399856260) (lf 116553870213164) (lf 125355399856260) (lf 125355399856260)) (node (lf 1712335) (lf 1035953265466703936) (lf 1712335) (lf 1712335)) (node (lf 206716307161204) (lf 891817184522125320) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1269899) (lf 139646432919563) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 1144014369366392884) (lf 1450033) (lf 1450033)) (node (lf 16711950489) (lf 9371972922318135263308) (lf 16711950489) (lf 16711950489)) (node (lf 3178785) (lf 6493929535256949604372) (lf 3178785) (lf 3178785))) (node (node (lf 14161207443) (lf 1144037459110920203) (lf 14161207443) (lf 14161207443)) (node (lf 69823350956091) (lf 1144039658134208564) (lf 69823350956091) (lf 69823350956091)) (node (lf 65427854647335) (lf 9150639026026098540640) (lf 65427854647335) (lf 65427854647335)) (node (lf 3293511) (lf 7231862349700968775702) (lf 3293511) (lf 3293511))) (node (node (lf 1319061) (lf 1026904284635660312) (lf 1319061) (lf 1319061)) (node (lf 56630687899719) (lf 9372062982216054931510) (lf 56630687899719) (lf 56630687899719)) (node (lf 140203907735727) (lf 936830091722391560) (lf 140203907735727) (lf 140203907735727)) (node (lf 3506545) (lf 891813892027105312) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1597573) (lf 4295393291) (lf 1597573) (lf 1597573)) (node (lf 1450151) (lf 112155958018092) (lf 1450151) (lf 1450151)) (node (lf 62127843385361) (lf 1117004865827602504) (lf 62127843385361) (lf 62127843385361)) (node (lf 3162371) (lf 6493920523659648335884) (lf 3162371) (lf 3162371))) (node (node (lf 647215) (lf 125353386082376) (lf 647215) (lf 647215)) (node (lf 12282388643) (lf 139646432968756) (lf 12282388643) (lf 12282388643)) (node (lf 17114603727) (lf 8486529211176512684116) (lf 17114603727) (lf 17114603727)) (node (lf 3195179) (lf 7674584206371291693076) (lf 3195179) (lf 3195179))) (node (node (lf 14295408773) (lf 918817891967926296) (lf 14295408773) (lf 14295408773)) (node (lf 1144019320927797406) (lf 1080963973643714614) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 135805726941383) (lf 9150666050922397696102) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211601) (lf 882806692101259286) (lf 3211601) (lf 3211601))) (node (node (lf 12819095707) (lf 1008889885857857560) (lf 12819095707) (lf 12819095707)) (node (lf 1477220814650114056) (lf 1117009263874179130) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 202317723713584) (lf 882790193923571720) (lf 202317723713584) (lf 202317723713584)) (node (lf 3187075) (lf 7305703376888051138596) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 136348770959412) (lf 1409392645) (lf 1409392645)) (node (lf 1053937981793255562) (lf 125351037157420) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1080987069898653840) (lf 1080983764853276744) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3178761) (lf 6272586616372495335436) (lf 3178761) (lf 3178761))) (node (node (lf 7600842271574581133446) (lf 1008922873824018516) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015777091763) (lf 1144026463994478644) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101206689) (lf 1080983764853276758) (lf 15101206689) (lf 15101206689)) (node (lf 3424565) (lf 8781442893991406600212) (lf 3424565) (lf 3424565))) (node (node (lf 711652314142883974) (lf 1026904284635496472) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 13624729795) (lf 8855392018564662329398) (lf 13624729795) (lf 13624729795)) (node (lf 1925227) (lf 891802894025146404) (lf 1925227) (lf 1925227)) (node (lf 3440987) (lf 828753601236353050) (lf 3440987) (lf 3440987))) (node (node (lf 15100813471) (lf 9371972893730832941080) (lf 15100813471) (lf 15100813471)) (node (lf 129207314784459) (lf 1117021358502264890) (lf 129207314784459) (lf 129207314784459)) (node (lf 679987) (lf 792723697592205320) (lf 679987) (lf 679987)) (node (lf 83571943604235) (lf 1071957877524906022) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 581639) (lf 112159246352442) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 1117018059967332396) (lf 3154468903) (lf 3154468903)) (node (lf 1531287650685304852) (lf 1080992560946430024) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3293455) (lf 8781397853597086302220) (lf 3293455) (lf 3293455))) (node (node (lf 14027071633) (lf 1008926172627337306) (lf 14027071633) (lf 14027071633)) (node (lf 9076653868811560468630) (lf 136347495612468) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772442787) (lf 9150593986731289870426) (lf 15772442787) (lf 15772442787)) (node (lf 3309887) (lf 7674755343157132083220) (lf 3309887) (lf 3309887))) (node (node (lf 12416458905) (lf 83568655548440) (lf 12416458905) (lf 12416458905)) (node (lf 125907840311491) (lf 8412724203990356328502) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129856929895) (lf 882782497342062600) (lf 62129856929895) (lf 62129856929895)) (node (lf 3457383) (lf 828752502127362080) (lf 3457383) (lf 3457383))) (node (node (lf 11476983971) (lf 131948911951916) (lf 11476983971) (lf 11476983971)) (node (lf 112713566560397) (lf 1035944469373550656) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147479) (lf 891806189405683720) (lf 8121147479) (lf 8121147479)) (node (lf 83571943997464) (lf 882806693846089776) (lf 83571943997464) (lf 83571943997464))))) (node (node (node (node (lf 548871) (lf 9060401196) (lf 936859785516154954) (lf 548871)) (node (lf 10846928735012479320070) (lf 112155286896684) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040714443) (lf 1080990361923141696) (lf 16040714443) (lf 16040714443)) (node (lf 2039993) (lf 936856480001851400) (lf 2039993) (lf 2039993))) (node (node (lf 9887652990688889487364) (lf 123154362794048) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62126769446929) (lf 125351036928052) (lf 62126769446929) (lf 62126769446929)) (node (lf 16644833432) (lf 1008922871206690900) (lf 16644833432) (lf 16644833432)) (node (lf 3326241) (lf 7674521155976508391444) (lf 3326241) (lf 3326241))) (node (node (lf 1220629) (lf 1080990363466727526) (lf 1220629) (lf 1220629)) (node (lf 69823350956063) (lf 1144040757645852724) (lf 69823350956063) (lf 69823350956063)) (node (lf 16040911075) (lf 8634112179761805312100) (lf 16040911075) (lf 16040911075)) (node (lf 3457353) (lf 7231871356900223533078) (lf 3457353) (lf 3457353))) (node (node (lf 1302559) (lf 7822338305145354944536) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768226848774) (lf 126450682822714) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 140203773485263) (lf 738672804676943880) (lf 140203773485263) (lf 140203773485263)) (node (lf 3424627) (lf 7305793446681575456800) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1204363) (lf 116553870114827) (lf 1204363) (lf 1204363)) (node (lf 1515685) (lf 1080976068271767596) (lf 1515685) (lf 1515685)) (node (lf 101553901350691461298454544) (lf 1035944469373550664) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3227907) (lf 7305577262904345001996) (lf 3227907) (lf 3227907))) (node (node (lf 1302673) (lf 136348502523976) (lf 1302673) (lf 1302673)) (node (lf 1387172460461703204) (lf 123151745351732) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 139653010899150) (lf 9371972926716181774420) (lf 139653010899150) (lf 139653010899150)) (node (lf 3375405) (lf 7231871355800711905300) (lf 3375405) (lf 3375405))) (node (node (lf 47830836387863) (lf 1008889885857513496) (lf 47830836387863) (lf 47830836387863)) (node (lf 175926222913568) (lf 1008906378532094006) (lf 175926222913568) (lf 175926222913568)) (node (lf 9076870067985174806694) (lf 9372063010803357253738) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391829) (lf 1071957876451164182) (lf 3391829) (lf 3391829))) (node (node (lf 1564831) (lf 8486484142194890063896) (lf 1564831) (lf 1564831)) (node (lf 50033081294923) (lf 1080983764853276730) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194289) (lf 738678302235164680) (lf 16175194289) (lf 16175194289)) (node (lf 3416479) (lf 7674701308757696561188) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630683653) (lf 100059853537291) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 139646433148972) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 1035951066443415624) (lf 6107619411) (lf 6107619411)) (node (lf 3293449) (lf 6493974566855176880140) (lf 3293449) (lf 3293449))) (node (node (lf 3288473613) (lf 1080980467862077524) (lf 3288473613) (lf 3288473613)) (node (lf 101717107859607) (lf 1026937269984591924) (lf 101717107859607) (lf 101717107859607)) (node (lf 7181475939) (lf 1080987063388209238) (lf 7181475939) (lf 7181475939)) (node (lf 3408183) (lf 909828289731313684) (lf 3408183) (lf 3408183))) (node (node (lf 1253401) (lf 1116976278525083672) (lf 1253401) (lf 1253401)) (node (lf 15235375299) (lf 1026920777310191670) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545428901930) (lf 114361558278224) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3440993) (lf 7305676349792728727578) (lf 3440993) (lf 3440993))) (node (node (lf 123705863905425) (lf 9371999915328597213208) (lf 123705863905425) (lf 123705863905425)) (node (lf 8634004080183119200394) (lf 112155286896704) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023603) (lf 765703198936973320) (lf 2023603) (lf 2023603)) (node (lf 112159246352395) (lf 8781532975879558823974) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 40133852209157) (lf 5771837451) (lf 40133852209157) (lf 40133852209157)) (node (lf 7449468967) (lf 1117019159478976556) (lf 7449468967) (lf 7449468967)) (node (lf 14295916693) (lf 1144046255204073544) (lf 14295916693) (lf 14295916693)) (node (lf 3227925) (lf 7010555458514021908492) (lf 3227925) (lf 3227925))) (node (node (lf 1543675923) (lf 1144034161448697946) (lf 1543675923) (lf 1543675923)) (node (lf 16711622809) (lf 1053962166686400564) (lf 16711622809) (lf 16711622809)) (node (lf 1603345245797105700) (lf 9150612001129799385178) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3440961) (lf 7305604289999667413014) (lf 3440961) (lf 3440961))) (node (node (lf 10404224882845061103626) (lf 1116976278525132824) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 125907840311429) (lf 8486529194683838267446) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129856897071) (lf 1071933684510195720) (lf 62129856897071) (lf 62129856897071)) (node (lf 3457387) (lf 6494001599448057430048) (lf 3457387) (lf 3457387))) (node (node (lf 15235113123) (lf 100059853537324) (lf 15235113123) (lf 15235113123)) (node (lf 114362968260748) (lf 125351037157440) (lf 114362968260748) (lf 114362968260748)) (node (lf 8523800631) (lf 882802288551657480) (lf 8523800631) (lf 8523800631)) (node (lf 1008889888475185176) (lf 7305793455477668479024) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 286739) (lf 128651921014828) (lf 7453376426261984362564) (lf 286739)) (node (lf 12282290339) (lf 123151745351724) (lf 12282290339) (lf 12282290339)) (node (lf 1712209) (lf 1117024657037197376) (lf 1712209) (lf 1712209)) (node (lf 1720444884563640382) (lf 936859778536783880) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 13758472325) (lf 136347495432199) (lf 13758472325) (lf 13758472325)) (node (lf 16174686383) (lf 4832362548) (lf 16174686383) (lf 16174686383)) (node (lf 190221619183690) (lf 1144030862041071700) (lf 190221619183690) (lf 190221619183690)) (node (lf 3309861) (lf 6493974571253223391252) (lf 3309861) (lf 3309861))) (node (node (lf 46732801155093) (lf 1117021359509012586) (lf 46732801155093) (lf 46732801155093)) (node (lf 96114251522628260181950494) (lf 1117024657037197364) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 16040911047) (lf 8855491123045232099428) (lf 16040911047) (lf 16040911047)) (node (lf 3244363) (lf 7231889371298733047830) (lf 3244363) (lf 3244363))) (node (node (lf 2080595991) (lf 8855355973274968883224) (lf 2080595991) (lf 2080595991)) (node (lf 126457193447558) (lf 123151745351738) (lf 126457193447558) (lf 126457193447558)) (node (lf 9372026984762366017742) (lf 101165136265224) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3252619) (lf 7453376406470775062560) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 123154362794036) (lf 1597587) (lf 1597587)) (node (lf 32438747504683) (lf 1008922871206674476) (lf 32438747504683) (lf 32438747504683)) (node (lf 123709085556881) (lf 123151745466440) (lf 123709085556881) (lf 123709085556881)) (node (lf 3318163) (lf 5903633720499123699724) (lf 3318163) (lf 3318163))) (node (node (lf 1433739) (lf 1008918476045942860) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 131948912115764) (lf 1499191) (lf 1499191)) (node (lf 139653010800798) (lf 9371981933915436531796) (lf 139653010800798) (lf 139653010800798)) (node (lf 3522861) (lf 8781397857995132813332) (lf 3522861) (lf 3522861))) (node (node (lf 84022336846697872777953286) (lf 1116976278525018136) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5033746499) (lf 1053942375476953142) (lf 5033746499) (lf 5033746499)) (node (lf 16712081639) (lf 90167805509640) (lf 16712081639) (lf 16712081639)) (node (lf 3539285) (lf 8781532967083465801750) (lf 3539285) (lf 3539285))) (node (node (lf 35736342700049) (lf 8412724187497681911832) (lf 35736342700049) (lf 35736342700049)) (node (lf 99739700883462732043010058) (lf 1035951066443415610) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974965) (lf 855771894291628040) (lf 974965) (lf 974965)) (node (lf 3539325) (lf 828759099599880230) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11074183301) (lf 1080963975187660854) (lf 11074183301) (lf 11074183301)) (node (lf 1351106279510458380) (lf 1080983764853276716) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14698586323) (lf 1053967664244621384) (lf 14698586323) (lf 14698586323)) (node (lf 3244301) (lf 7453205258689818394636) (lf 3244301) (lf 3244301))) (node (node (lf 5435957257) (lf 123154362794070) (lf 5435957257) (lf 5435957257)) (node (lf 105015642742935) (lf 1117009263874179124) (lf 105015642742935) (lf 105015642742935)) (node (lf 6913024035) (lf 1117018059967332438) (lf 6913024035) (lf 6913024035)) (node (lf 3359035) (lf 7674701299961603538964) (lf 3359035) (lf 3359035))) (node (node (lf 18143619751945) (lf 8412535036313332006936) (lf 18143619751945) (lf 18143619751945)) (node (lf 55531042021443) (lf 1116992771199778870) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407411765419) (lf 675616911396012040) (lf 131407411765419) (lf 131407411765419)) (node (lf 3391845) (lf 855785094605422618) (lf 3391845) (lf 3391845))) (node (node (lf 2885984291) (lf 4295393324) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921925) (lf 125351037042752) (lf 44535388921925) (lf 44535388921925)) (node (lf 135255098540210) (lf 882796790993436680) (lf 135255098540210) (lf 135255098540210)) (node (lf 131950455947275) (lf 8781559997477323096102) (lf 131950455947275) (lf 131950455947275)))) (node (node (node (lf 9740205143286557491204) (lf 125351036928011) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12819243183) (lf 1117024657037197356) (lf 12819243183) (lf 12819243183)) (node (lf 65426780905495) (lf 9150539935839179931724) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227927) (lf 891813890684928012) (lf 3227927) (lf 3227927))) (node (node (lf 1812127763) (lf 1035951066443415559) (lf 1812127763) (lf 1812127763)) (node (lf 1414164371814629418) (lf 1026943867054456884) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 125909316706469) (lf 9150666044325327929434) (lf 125909316706469) (lf 125909316706469)) (node (lf 3547567) (lf 6493974572352735019030) (lf 3547567) (lf 3547567))) (node (node (lf 14698143899) (lf 1026904284635594776) (lf 14698143899) (lf 14698143899)) (node (lf 1026932878448541828) (lf 8634112154473037873206) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 110621361578709332567638062) (lf 738671705165299720) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3285391) (lf 7674593220167616217120) (lf 3285391) (lf 3285391))) (node (node (lf 55528894275619) (lf 4832313388) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436465227) (lf 1035947767908483136) (lf 5436465227) (lf 5436465227)) (node (lf 17114800375) (lf 1071953475719790600) (lf 17114800375) (lf 17114800375)) (node (lf 1080947482513244184) (lf 7453376415266868084784) (lf 1080947482513244184) (lf 1080947482513244184))))) (node (node (node (node (lf 1106053) (lf 136348770959404) (lf 1106053) (lf 1106053)) (node (lf 8486322024707295297670) (lf 131948912115756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62127843418185) (lf 1008918473160097864) (lf 62127843418185) (lf 62127843418185)) (node (lf 140204310388927) (lf 5903624713299868942348) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 253963) (lf 112159246352456) (lf 253963) (lf 253963)) (node (lf 3691421747) (lf 126450682822708) (lf 3691421747) (lf 3691421747)) (node (lf 14698569883) (lf 9371927890719907987540) (lf 14698569883) (lf 14698569883)) (node (lf 3260711) (lf 7674566191972782178324) (lf 3260711) (lf 3260711))) (node (node (lf 10268876947) (lf 1144046255808168048) (lf 10268876947) (lf 10268876947)) (node (lf 139650796011694) (lf 954863182198292534) (lf 139650796011694) (lf 139650796011694)) (node (lf 15503777959) (lf 9372026978707803340900) (lf 15503777959) (lf 15503777959)) (node (lf 3391821) (lf 7231916392896497319958) (lf 3391821) (lf 3391821))) (node (node (lf 10805829783) (lf 8486457120597125791768) (lf 10805829783) (lf 10805829783)) (node (lf 40136939708425) (lf 136347495497786) (lf 40136939708425) (lf 40136939708425)) (node (lf 9372022478413690945710) (lf 936831191234035720) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3449251) (lf 828753601907441700) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 131950455947316) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 1117009263874179116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1008921229322190992) (lf 136347495612488) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3449251) (lf 6493929530858903093260) (lf 3449251) (lf 3449251))) (node (node (lf 1695879) (lf 1080976070084001868) (lf 1695879) (lf 1695879)) (node (lf 65425170161703) (lf 1026932871938015284) (lf 65425170161703) (lf 65425170161703)) (node (lf 23623114784) (lf 9150666041026793046100) (lf 23623114784) (lf 23623114784)) (node (lf 3260721) (lf 828759098391920660) (lf 3260721) (lf 3260721))) (node (node (lf 100615582834835) (lf 954846689523826712) (lf 100615582834835) (lf 100615582834835)) (node (lf 13356277955) (lf 954863182332723254) (lf 13356277955) (lf 13356277955)) (node (lf 1974501) (lf 891794097932124180) (lf 1974501) (lf 1974501)) (node (lf 3473751) (lf 6272613645666841002010) (lf 3473751) (lf 3473751))) (node (node (lf 10625756950164884619280) (lf 8486529178191163850776) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 113813212455107) (lf 1117018059967332410) (lf 113813212455107) (lf 113813212455107)) (node (lf 974947) (lf 936836688792256520) (lf 974947) (lf 974947)) (node (lf 3441023) (lf 882806693175001126) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1105927) (lf 1144014369366392843) (lf 1105927) (lf 1105927)) (node (lf 3288719403) (lf 1117015860944044076) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 1053968763756265544) (lf 14698569875) (lf 14698569875)) (node (lf 3162383) (lf 828753600296828940) (lf 3162383) (lf 3162383))) (node (node (lf 10805715085) (lf 136347495612423) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925158) (lf 125351037157428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15369789603) (lf 1117024657037197398) (lf 15369789603) (lf 15369789603)) (node (lf 3522875) (lf 8781532965983954173972) (lf 3522875) (lf 3522875))) (node (node (lf 10805780631) (lf 9371765728147973521432) (lf 10805780631) (lf 10805780631)) (node (lf 55531042086981) (lf 8634058111277509328950) (lf 55531042086981) (lf 55531042086981)) (node (lf 130857655943338) (lf 747674506507681800) (lf 130857655943338) (lf 130857655943338)) (node (lf 3539301) (lf 7453340374375221149722) (lf 3539301) (lf 3539301))) (node (node (lf 6644097059) (lf 119852807651372) (lf 6644097059) (lf 6644097059)) (node (lf 1495239061920104516) (lf 1026932871938015296) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 958517) (lf 1071947978161569800) (lf 958517) (lf 958517)) (node (lf 83571943882776) (lf 936849888971980842) (lf 83571943882776) (lf 83571943882776)))) (node (node (node (lf 221195) (lf 136347495383047) (lf 221195) (lf 221195)) (node (lf 16040452267) (lf 1008906378532012084) (lf 16040452267) (lf 16040452267)) (node (lf 1540295949585793046) (lf 9150593979034708475980) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 3195163) (lf 7305766414088694906892) (lf 3195163) (lf 3195163))) (node (node (lf 12013707411) (lf 1080987063388209163) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 1035953265466703924) (lf 1564735) (lf 1564735)) (node (lf 61029808365639) (lf 9150612004428334268512) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162439) (lf 7674566193072293806102) (lf 3162439) (lf 3162439))) (node (node (lf 1319067) (lf 1143997876692058136) (lf 1319067) (lf 1319067)) (node (lf 47833655337027) (lf 9150639002936354357302) (lf 47833655337027) (lf 47833655337027)) (node (lf 140203907735787) (lf 855765297221763080) (lf 140203907735787) (lf 140203907735787)) (node (lf 3408241) (lf 7305703374689027883040) (lf 3408241) (lf 3408241))) (node (node (lf 10773132750418740527108) (lf 131948912001068) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7449731147) (lf 1026943867054456896) (lf 7449731147) (lf 7449731147)) (node (lf 17114783927) (lf 111063023042568) (lf 17114783927) (lf 17114783927)) (node (lf 3490021387) (lf 1071961177267748926) (lf 3490021387) (lf 3490021387)))))) (node (node (node (node (node (lf 155653) (lf 4832198667) (lf 909835988728627270) (lf 155653)) (node (lf 1368103) (lf 5771886636) (lf 1368103) (lf 1368103)) (node (lf 16040730831) (lf 1080989262411497536) (lf 16040730831) (lf 16040730831)) (node (lf 206716307161204) (lf 909831583300042760) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1400971) (lf 9060286528) (lf 1400971) (lf 1400971)) (node (lf 62126769446959) (lf 4832313396) (lf 62126769446959) (lf 62126769446959)) (node (lf 16644833492) (lf 9150639015030982262860) (lf 16644833492) (lf 16644833492)) (node (lf 3211553) (lf 828744804740546580) (lf 3211553) (lf 3211553))) (node (node (lf 12013756563) (lf 1080989263955099748) (lf 12013756563) (lf 12013756563)) (node (lf 35738356211759) (lf 1053968763756265524) (lf 35738356211759) (lf 35738356211759)) (node (lf 13208400242012121219142) (lf 9150666047623862812768) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342663) (lf 7305649325995941199894) (lf 3342663) (lf 3342663))) (node (node (lf 1319053) (lf 1080947480969412632) (lf 1319053) (lf 1319053)) (node (lf 56630687883331) (lf 116553870213178) (lf 56630687883331) (lf 56630687883331)) (node (lf 140203773485287) (lf 1071938082556772360) (lf 140203773485287) (lf 140203773485287)) (node (lf 3539313) (lf 936849888300892192) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1204359) (lf 9060286516) (lf 1204359) (lf 1204359)) (node (lf 1515687) (lf 1008918473160097836) (lf 1515687) (lf 1515687)) (node (lf 101553310987325458780586000) (lf 116554004594760) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3187075) (lf 828743704692031500) (lf 3187075) (lf 3187075))) (node (node (lf 81605370723245044590002182) (lf 126452897726536) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 116553870278708) (lf 12282388627) (lf 12282388627)) (node (lf 17114603679) (lf 8634103163766457532500) (lf 17114603679) (lf 17114603679)) (node (lf 3244331) (lf 6272640663966070390804) (lf 3244331) (lf 3244331))) (node (node (lf 954846693886673028) (lf 954846689523761176) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356162593) (lf 1116992771199549494) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805726941351) (lf 9372026979807314968678) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244369) (lf 891813891356016662) (lf 3244369) (lf 3244369))) (node (node (lf 1302683) (lf 1026904284635775000) (lf 1302683) (lf 1302683)) (node (lf 1477224663142154248) (lf 1144030862041055290) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1657386792661942320) (lf 891797393312530440) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 3219847) (lf 882806693040783396) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 139647037456436) (lf 2483134469) (lf 2483134469)) (node (lf 128654538793098) (lf 126450683002924) (lf 128654538793098) (lf 128654538793098)) (node (lf 1728595) (lf 1117012562409111624) (lf 1728595) (lf 1728595)) (node (lf 3211529) (lf 7453178237092054122508) (lf 3211529) (lf 3211529))) (node (node (lf 1187857) (lf 1008922871206674443) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 116554004594740) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101206689) (lf 1117012562409111638) (lf 15101206689) (lf 15101206689)) (node (lf 3473717) (lf 855785094202769428) (lf 3473717) (lf 3473717))) (node (node (lf 819738705199775878) (lf 1035911484024455192) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 14161600707) (lf 9150539923744552026166) (lf 14161600707) (lf 14161600707)) (node (lf 61030076604459) (lf 101166210785318) (lf 61030076604459) (lf 61030076604459)) (node (lf 3318163) (lf 6494019610548032061466) (lf 3318163) (lf 3318163))) (node (node (lf 10805780625) (lf 8855473066865280729112) (lf 10805780625) (lf 10805780625)) (node (lf 129207314800843) (lf 1117024657037197370) (lf 129207314800843) (lf 129207314800843)) (node (lf 13651122103079349665842) (lf 101166075904008) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 9060057099) (lf 7305793449980110340134) (lf 9060057099) (lf 9060057099)))) (node (node (node (lf 1237127) (lf 112155286781963) (lf 1237127) (lf 1237127)) (node (lf 4228243499) (lf 1144039658134208556) (lf 4228243499) (lf 4228243499)) (node (lf 12544308434414017740820) (lf 1117021358502264904) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3326223) (lf 828755799320117260) (lf 3326223) (lf 3326223))) (node (node (lf 14027202705) (lf 1080983766665396314) (lf 14027202705) (lf 14027202705)) (node (lf 12416639129) (lf 139646433148980) (lf 12416639129) (lf 12416639129)) (node (lf 8634112179769926238370) (lf 9371954915616207143002) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3350935) (lf 8781559987581718446100) (lf 3350935) (lf 3350935))) (node (node (lf 828750302635278484) (lf 1008889885857628184) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 125908377182403) (lf 8486511180285328752694) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826572574827) (lf 891789696731021320) (lf 69826572574827) (lf 69826572574827)) (node (lf 3359083) (lf 7231862355198526914592) (lf 3359083) (lf 3359083))) (node (node (lf 12013854883) (lf 136347495333932) (lf 12013854883) (lf 12013854883)) (node (lf 114912724033677) (lf 1117009263874179136) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147447) (lf 936842186350477320) (lf 8121147447) (lf 8121147447)) (node (lf 918817895927611416) (lf 891813893100847152) (lf 918817895927611416) (lf 918817895927611416))))) (node (node (node (node (lf 155659) (lf 5771722763) (lf 1071971072872398928) (lf 155659)) (node (lf 10847144907794593103878) (lf 116553870278700) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695943) (lf 1117019159478976576) (lf 1695943) (lf 1695943)) (node (lf 3113076) (lf 909835981346619400) (lf 3113076) (lf 3113076))) (node (node (lf 9887797105876965343236) (lf 123151745286155) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11215908654132681342992) (lf 126450682773556) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136354475966616) (lf 1026937269984608340) (lf 136354475966616) (lf 136354475966616)) (node (lf 3178789) (lf 8781325800401094754324) (lf 3178789) (lf 3178789))) (node (node (lf 29138736029715) (lf 1117019160485757030) (lf 29138736029715) (lf 29138736029715)) (node (lf 34638576148527) (lf 1080992560946430004) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504007367) (lf 8855473108646722584676) (lf 15504007367) (lf 15504007367)) (node (lf 3490121) (lf 7674593214670058078230) (lf 3490121) (lf 3490121))) (node (node (lf 2214846491) (lf 8265060162915189489688) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821735768159698950) (lf 136347495432250) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203773485231) (lf 747680004065902600) (lf 140203773485231) (lf 140203773485231)) (node (lf 3473779) (lf 7453367399271520305184) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1335435) (lf 5771788299) (lf 1335435) (lf 1335435)) (node (lf 1515697) (lf 1117004865827602476) (lf 1515697) (lf 1515697)) (node (lf 123709085573325) (lf 1053958868151468104) (lf 123709085573325) (lf 123709085573325)) (node (lf 3260675) (lf 7453151215494289850380) (lf 3260675) (lf 3260675))) (node (node (lf 1433745) (lf 136348770959432) (lf 1433745) (lf 1433745)) (node (lf 1387172460461703188) (lf 125351037042740) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123159933730974) (lf 8634112170965712289876) (lf 123159933730974) (lf 123159933730974)) (node (lf 3391789) (lf 7305658332095684329492) (lf 3391789) (lf 3391789))) (node (node (lf 47832447000599) (lf 1026904284635430936) (lf 47832447000599) (lf 47832447000599)) (node (lf 1597507) (lf 1026920777310011446) (lf 1597507) (lf 1597507)) (node (lf 16175128805) (lf 9372063014101892137072) (lf 16175128805) (lf 16175128805)) (node (lf 3424597) (lf 7305766419586253045782) (lf 3424597) (lf 3424597))) (node (node (lf 1318945) (lf 8855419023669752184856) (lf 1318945) (lf 1318945)) (node (lf 50032947060803) (lf 1117012562409111610) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507191877809) (lf 747685501624123400) (lf 132507191877809) (lf 132507191877809)) (node (lf 3441021) (lf 7674728330355460833316) (lf 3441021) (lf 3441021)))) (node (node (node (lf 10000375941) (lf 100064618414134) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 1008926169741606956) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151171) (lf 1080987063388209224) (lf 5839151171) (lf 5839151171)) (node (lf 3326217) (lf 828750301761896460) (lf 3326217) (lf 3326217))) (node (node (lf 5435957261) (lf 1117009263874179079) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841255) (lf 1035944469373550644) (lf 105015642841255) (lf 105015642841255)) (node (lf 6778806307) (lf 1144037459110920278) (lf 6778806307) (lf 6778806307)) (node (lf 3424567) (lf 936849887495585812) (lf 3424567) (lf 3424567))) (node (node (lf 18143619768341) (lf 1143997876691959832) (lf 18143619768341) (lf 18143619768341)) (node (lf 8338874188302428700867) (lf 1035927976699150390) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630361895557480490) (lf 909831586185822270) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3490145) (lf 7674611231267590848538) (lf 3490145) (lf 3490145))) (node (node (lf 1008894837821472912) (lf 9150666008041444212760) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8634058124478226456714) (lf 116553870278720) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1859795) (lf 792724797103849480) (lf 1859795) (lf 1859795)) (node (lf 9060401163) (lf 7453376409769309945894) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 9739988966106397196292) (lf 119855827861562) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449600047) (lf 1144040757645852716) (lf 7449600047) (lf 7449600047)) (node (lf 14295802005) (lf 1144050653250650184) (lf 14295802005) (lf 14295802005)) (node (lf 3277077) (lf 7305703363693911605260) (lf 3277077) (lf 3277077))) (node (node (lf 1812111379) (lf 1026943867054456839) (lf 1812111379) (lf 1812111379)) (node (lf 136351858475160) (lf 1080983764853276724) (lf 136351858475160) (lf 136351858475160)) (node (lf 13134604253569890156580) (lf 9371972930014716657754) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3473729) (lf 7674539171474529533974) (lf 3473729) (lf 3473729))) (node (node (lf 10404368998033136959498) (lf 1143997876692008984) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125908377182341) (lf 8855464076158700388406) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438324327) (lf 675621309442588680) (lf 69826438324327) (lf 69826438324327)) (node (lf 3162479) (lf 828753601639006240) (lf 3162479) (lf 3162479))) (node (node (lf 8338730055520019054755) (lf 1116992771199516716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713499443340) (lf 136347495612480) (lf 112713499443340) (lf 112713499443340)) (node (lf 7986798679) (lf 891809487940616200) (lf 7986798679) (lf 7986798679)) (node (lf 1026904286984699928) (lf 7453367408067613327408) (lf 1026904286984699928) (lf 1026904286984699928))))) (node (node (node (node (lf 548883) (lf 131948911886347) (lf 8781541999571487998020) (lf 548883)) (node (lf 12282355879) (lf 125351037042732) (lf 12282355879) (lf 12282355879)) (node (lf 53331750412361) (lf 1144050653250650176) (lf 53331750412361) (lf 53331750412361)) (node (lf 210015244697662) (lf 1071967769371164680) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 918813498284261508) (lf 136348502523968) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16174686353) (lf 116553870213172) (lf 16174686353) (lf 16174686353)) (node (lf 190221619183642) (lf 8486484175180238897236) (lf 190221619183642) (lf 190221619183642)) (node (lf 3162407) (lf 828750302298767380) (lf 3162407) (lf 3162407))) (node (node (lf 46732801122309) (lf 1117024657037197319) (lf 46732801122309) (lf 46732801122309)) (node (lf 140200551833775) (lf 1144046255204073524) (lf 140200551833775) (lf 140200551833775)) (node (lf 16040911015) (lf 9150639028225121796196) (lf 16040911015) (lf 16040911015)) (node (lf 3260747) (lf 7305676347593705472022) (lf 3260747) (lf 3260747))) (node (node (lf 4228112411) (lf 9150503878454858579992) (lf 4228112411) (lf 4228112411)) (node (lf 126457663250566) (lf 125351037042746) (lf 126457663250566) (lf 126457663250566)) (node (lf 9372026984762366017710) (lf 882787994900283400) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3375481) (lf 7674737335355692335136) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597603) (lf 123154631229492) (lf 1597603) (lf 1597603)) (node (lf 32438613270563) (lf 1026937269984591916) (lf 32438613270563) (lf 32438613270563)) (node (lf 132505178579089) (lf 125351037157448) (lf 132505178579089) (lf 132505178579089)) (node (lf 3326211) (lf 6051207673089068548108) (lf 3326211) (lf 3326211))) (node (node (lf 1695883) (lf 1026932874287022156) (lf 1695883) (lf 1695883)) (node (lf 34638307680295) (lf 136347495497780) (lf 34638307680295) (lf 34638307680295)) (node (lf 139652608147614) (lf 8855491114249139077204) (lf 139652608147614) (lf 139652608147614)) (node (lf 3178801) (lf 6494019607249497178132) (lf 3178801) (lf 3178801))) (node (node (lf 84023517438318590189256710) (lf 1143997876691894296) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5570617411) (lf 1116992771199664182) (lf 5570617411) (lf 5570617411)) (node (lf 1974503) (lf 108859503460360) (lf 1974503) (lf 1974503)) (node (lf 3359063) (lf 7453376400973216923670) (lf 3359063) (lf 3359063))) (node (node (lf 53330676293657) (lf 8486511163792654336024) (lf 53330676293657) (lf 53330676293657)) (node (lf 99740291179273090748661770) (lf 1117015860944044090) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 958563) (lf 882793492458504200) (lf 958563) (lf 958563)) (node (lf 3359103) (lf 7231916401692590342182) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221666949) (lf 1116992771199516679) (lf 13221666949) (lf 13221666949)) (node (lf 1351104630041640972) (lf 1117012562409111596) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14295916739) (lf 1080989262411497544) (lf 14295916739) (lf 14295916739)) (node (lf 3260685) (lf 7674566187574735667212) (lf 3260685) (lf 3260685))) (node (node (lf 3288604689) (lf 126452897726550) (lf 3288604689) (lf 3288604689)) (node (lf 135802505322647) (lf 1144030862041055284) (lf 135802505322647) (lf 135802505322647)) (node (lf 15504023779) (lf 1144039658134208598) (lf 15504023779) (lf 15504023779)) (node (lf 3391803) (lf 7305793440084505690132) (lf 3391803) (lf 3391803))) (node (node (lf 88520954929301) (lf 8486322012608304431128) (lf 88520954929301) (lf 88520954929301)) (node (lf 46734412161093) (lf 1144014369366655030) (lf 46734412161093) (lf 46734412161093)) (node (lf 129207851638955) (lf 693631310173929480) (lf 129207851638955) (lf 129207851638955)) (node (lf 3424613) (lf 891813891624452122) (lf 3424613) (lf 3424613))) (node (node (lf 6644080675) (lf 4832264236) (lf 6644080675) (lf 6644080675)) (node (lf 44535388921869) (lf 126450682888256) (lf 44535388921869) (lf 44535388921869)) (node (lf 991349) (lf 891803990382395400) (lf 991349) (lf 991349)) (node (lf 136348502523915) (lf 828759099868315690) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 9740205143287027277830) (lf 126450682773515) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16040468655) (lf 1144046255204073516) (lf 16040468655) (lf 16040468655)) (node (lf 1540295949585891398) (lf 1026932871938097228) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3277079) (lf 909828289194442764) (lf 3277079) (lf 3277079))) (node (node (lf 3422740499) (lf 1035951068658057312) (lf 3422740499) (lf 3422740499)) (node (lf 1414164371814629402) (lf 1035951066443415604) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369543845) (lf 9372063002007264231514) (lf 15369543845) (lf 15369543845)) (node (lf 3178821) (lf 828750302432985110) (lf 3178821) (lf 3178821))) (node (node (lf 14698111123) (lf 1035911484024553496) (lf 14698111123) (lf 14698111123)) (node (lf 1026937276495052932) (lf 8855473083357955145782) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 110621361578709332299202606) (lf 747678904554258440) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3309935) (lf 7305676353091263610912) (lf 3309935) (lf 3309935))) (node (node (lf 29140078338053) (lf 116553870164012) (lf 29140078338053) (lf 29140078338053)) (node (lf 5436465223) (lf 1080983764853276736) (lf 5436465223) (lf 5436465223)) (node (lf 16712130791) (lf 104465953177608) (lf 16712130791) (lf 16712130791)) (node (lf 1080947480969019403) (lf 7674737344151785357360) (lf 1080947480969019403) (lf 1080947480969019403))))) (node (node (node (node (lf 1138821) (lf 139646432804875) (lf 1138821) (lf 1138821)) (node (lf 12416508069) (lf 136347495497772) (lf 12416508069) (lf 12416508069)) (node (lf 62128917192781) (lf 1026932871938015304) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114783935) (lf 6051198665889813790732) (lf 17114783935) (lf 17114783935))) (node (node (lf 385035) (lf 116557292929096) (lf 385035) (lf 385035)) (node (lf 3959857203) (lf 128649974513716) (lf 3959857203) (lf 3959857203)) (node (lf 14698504347) (lf 8412724220483030745172) (lf 14698504347) (lf 14698504347)) (node (lf 3309863) (lf 8781370836397368541204) (lf 3309863) (lf 3309863))) (node (node (lf 14295408787) (lf 1144046255204073483) (lf 14295408787) (lf 14295408787)) (node (lf 139650796011678) (lf 1008906378532044854) (lf 139650796011678) (lf 139650796011678)) (node (lf 131407143526599) (lf 9372063007504822370404) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457357) (lf 7305703369191469744150) (lf 3457357) (lf 3457357))) (node (node (lf 12819112095) (lf 8855392002071987912728) (lf 12819112095) (lf 12819112095)) (node (lf 44535120453641) (lf 1117004865827602490) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974385) (lf 1071939182068416520) (lf 1974385) (lf 1974385)) (node (lf 3473785) (lf 828755800930730020) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1409359877) (lf 131948911951883) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 1144030862041055276) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1080978823360118928) (lf 139646433149000) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3482023) (lf 7305586270103599759372) (lf 3482023) (lf 3482023))) (node (node (lf 1433759) (lf 1117004865827602439) (lf 1433759) (lf 1433759)) (node (lf 65424633159703) (lf 1035940071326974004) (lf 65424633159703) (lf 65424633159703)) (node (lf 193520556703776) (lf 9372026969911710318676) (lf 193520556703776) (lf 193520556703776)) (node (lf 3309873) (lf 7231916391796985692180) (lf 3309873) (lf 3309873))) (node (node (lf 100615985504407) (lf 83568655499288) (lf 100615985504407) (lf 100615985504407)) (node (lf 13624713411) (lf 8412670160794827784246) (lf 13624713411) (lf 13624713411)) (node (lf 2040037) (lf 936830094205911060) (lf 2040037) (lf 2040037)) (node (lf 3490135) (lf 7231844337501482516506) (lf 3490135) (lf 3490135))) (node (node (lf 10625756967207516225552) (lf 8634103130781108699160) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 129206509478091) (lf 1144039658134208570) (lf 129206509478091) (lf 129206509478091)) (node (lf 974899) (lf 1071944679626637320) (lf 974899) (lf 974899)) (node (lf 3473791) (lf 891813892429758502) (lf 3473791) (lf 3473791)))) (node (node (node (lf 73735) (lf 4295442443) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 1144037459110920236) (lf 3288719399) (lf 3288719399)) (node (lf 981901281160872082) (lf 1080990361923141704) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3211535) (lf 7231871351402665394188) (lf 3211535) (lf 3211535))) (node (node (lf 11879456909) (lf 136348502523990) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 126450683002932) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15772475619) (lf 1144050653250650198) (lf 15772475619) (lf 15772475619)) (node (lf 3162431) (lf 7453376399873705295892) (lf 3162431) (lf 3162431))) (node (node (lf 12416393367) (lf 83567179153432) (lf 12416393367) (lf 12416393367)) (node (lf 97926090784102505085681668) (lf 8855419040162426601526) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 129207784521898) (lf 765688905285599240) (lf 129207784521898) (lf 129207784521898)) (node (lf 3359079) (lf 7674737332057157451802) (lf 3359079) (lf 3359079))) (node (node (lf 11476967587) (lf 125351036878892) (lf 11476967587) (lf 11476967587)) (node (lf 1495239061920055308) (lf 1117004865827602496) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023543) (lf 792726996127137800) (lf 2023543) (lf 2023543)) (node (lf 83566776221707) (lf 1071957877793341482) (lf 83566776221707) (lf 83566776221707)))) (node (node (node (lf 352267) (lf 136348502523962) (lf 352267) (lf 352267)) (node (lf 12819226791) (lf 1035927976698888244) (lf 12819226791) (lf 12819226791)) (node (lf 16711950549) (lf 8486529206778466173004) (lf 16711950549) (lf 16711950549)) (node (lf 3244315) (lf 7453340366678639755276) (lf 3244315) (lf 3244315))) (node (node (lf 14161191059) (lf 1117015861950873696) (lf 14161191059) (lf 14161191059)) (node (lf 35738356244535) (lf 1053967664244621364) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029808365607) (lf 9371972933313251541088) (lf 61029808365607) (lf 61029808365607)) (node (lf 3211591) (lf 6125057705276382412822) (lf 3211591) (lf 3211591))) (node (node (lf 10403094669) (lf 918817891968155672) (lf 10403094669) (lf 10403094669)) (node (lf 56629748359235) (lf 9371999931821271629878) (lf 56629748359235) (lf 56629748359235)) (node (lf 132507192090799) (lf 882786895388639240) (lf 132507192090799) (lf 132507192090799)) (node (lf 3441009) (lf 7674638256163890004000) (lf 3441009) (lf 3441009))) (node (node (lf 10773348923200854310916) (lf 136347495383084) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7449731143) (lf 1035951066443415616) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 114361557975048) (lf 16577781943) (lf 16577781943)) (node (lf 100059182366731) (lf 891820490707484740) (lf 100059182366731) (lf 100059182366731)))))) (node (node (node (node (node (lf 286725) (lf 112159246352428) (lf 936857586492899398) (lf 286725)) (node (lf 30239724199971) (lf 136347495432236) (lf 30239724199971) (lf 30239724199971)) (node (lf 13893198023) (lf 1117018059967332416) (lf 13893198023) (lf 13893198023)) (node (lf 25233924212) (lf 936853181466918920) (lf 25233924212) (lf 25233924212))) (node (node (lf 1663115) (lf 4832362507) (lf 1663115) (lf 1663115)) (node (lf 62126769446957) (lf 119852807700532) (lf 62126769446957) (lf 62126769446957)) (node (lf 15034122392) (lf 9150666036628746534988) (lf 15034122392) (lf 15034122392)) (node (lf 3244321) (lf 7305586274501646270484) (lf 3244321) (lf 3244321))) (node (node (lf 14161240211) (lf 1117018060974129252) (lf 14161240211) (lf 14161240211)) (node (lf 35738356211743) (lf 1080990361923141684) (lf 35738356211743) (lf 35738356211743)) (node (lf 13208400242012121219110) (lf 9372026976508780085344) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408201) (lf 7674584207470803320854) (lf 3408201) (lf 3408201))) (node (node (lf 1220749) (lf 1116976278525247512) (lf 1220749) (lf 1220749)) (node (lf 98530627489893313900199942) (lf 123151745286202) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411994831) (lf 693636807732150280) (lf 131407411994831) (lf 131407411994831)) (node (lf 3359091) (lf 1071957877122252832) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1335431) (lf 4832264203) (lf 1335431) (lf 1335431)) (node (lf 12416589989) (lf 1026932871938015276) (lf 12416589989) (lf 12416589989)) (node (lf 101553901283135817486237712) (lf 1008922871206674504) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3195139) (lf 7010429357724455305228) (lf 3195139) (lf 3195139))) (node (node (lf 1187979) (lf 128651921014856) (lf 1187979) (lf 1187979)) (node (lf 100067571941522) (lf 5771952180) (lf 100067571941522) (lf 100067571941522)) (node (lf 17114554575) (lf 8855464092651374805076) (lf 17114554575) (lf 17114554575)) (node (lf 3260715) (lf 6494001592850987663380) (lf 3260715) (lf 3260715))) (node (node (lf 1237015) (lf 83568655433752) (lf 1237015) (lf 1237015)) (node (lf 175926223028272) (lf 954863182198341686) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143297191) (lf 9372063008604333998182) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342673) (lf 909828289865531414) (lf 3342673) (lf 3342673))) (node (node (lf 12819095703) (lf 1080947480969527320) (lf 12819095703) (lf 12819095703)) (node (lf 1477224663142137864) (lf 123151745466426) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 202317723467824) (lf 909811792090447880) (lf 202317723467824) (lf 202317723467824)) (node (lf 3375485) (lf 891813892295540772) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630618117) (lf 139646432870411) (lf 4630618117) (lf 4630618117)) (node (lf 128654337392778) (lf 131948912230444) (lf 128654337392778) (lf 128654337392778)) (node (lf 5839167571) (lf 1144034160575987784) (lf 5839167571) (lf 5839167571)) (node (lf 3227913) (lf 6051252709085342334988) (lf 3227913) (lf 3227913))) (node (node (lf 1140957193) (lf 1026937269984591883) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091735) (lf 981901273039798324) (lf 105015777091735) (lf 105015777091735)) (node (lf 1859683) (lf 1144034160575987798) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 882806691967041556) (lf 3522869) (lf 3522869))) (node (node (lf 819742003801809030) (lf 1053925882802372632) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 15235342531) (lf 9371900852629469298742) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545429098570) (lf 909820591069544490) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3375457) (lf 828755800259641370) (lf 3375457) (lf 3375457))) (node (node (lf 15100813465) (lf 9371981900930087698456) (lf 15100813465) (lf 15100813465)) (node (lf 129207314768067) (lf 1144046255204073530) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023651) (lf 855774093314916360) (lf 2023651) (lf 2023651)) (node (lf 100064618266635) (lf 7453367402570055188518) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 1368199) (lf 116553870163979) (lf 1368199) (lf 1368199)) (node (lf 7449468971) (lf 1053968763756265516) (lf 7449468971) (lf 7449468971)) (node (lf 1531287650685190164) (lf 1144042956669141064) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3178773) (lf 7453250294686092181516) (lf 3178773) (lf 3178773))) (node (node (lf 936845490254913676) (lf 1117012563415990362) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16711622839) (lf 1026940568519524404) (lf 16711622839) (lf 16711622839)) (node (lf 1876069) (lf 8486529214475047567450) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 8781587009179482718228) (lf 3375425) (lf 3375425))) (node (node (lf 1269787) (lf 1026904284635545624) (lf 1269787) (lf 1269787)) (node (lf 125908377247941) (lf 9150593966940080570422) (lf 125908377247941) (lf 125908377247941)) (node (lf 69826572574823) (lf 909804095508938760) (lf 69826572574823) (lf 69826572574823)) (node (lf 3391851) (lf 7305649331493499338784) (lf 3391851) (lf 3391851))) (node (node (lf 15235080355) (lf 139646432870444) (lf 15235080355) (lf 15235080355)) (node (lf 114362968260804) (lf 1144030862041055296) (lf 114362968260804) (lf 114362968260804)) (node (lf 8523800679) (lf 101166881308680) (lf 8523800679) (lf 8523800679)) (node (lf 83571944112152) (lf 936849889374634032) (lf 83571944112152) (lf 83571944112152))))) (node (node (node (node (lf 286731) (lf 123154362794028) (lf 7674737351848366751806) (lf 286731)) (node (lf 10847144912193109417990) (lf 5771952172) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 16040714439) (lf 1144040757645852736) (lf 16040714439) (lf 16040714439)) (node (lf 2089087) (lf 936857579513495560) (lf 2089087) (lf 2089087))) (node (node (lf 81000834017446539126980612) (lf 128649974513675) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124826914795126800) (lf 131948912001076) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1794139) (lf 1080980466318360660) (lf 1794139) (lf 1794139)) (node (lf 3195173) (lf 7305604288900155785236) (lf 3195173) (lf 3195173))) (node (node (lf 46732801122323) (lf 1144040758250029158) (lf 46732801122323) (lf 46732801122323)) (node (lf 69823216705591) (lf 1117021358502264884) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007335) (lf 9150621013826612281444) (lf 15504007335) (lf 15504007335)) (node (lf 3162443) (lf 6494019608349008805910) (lf 3162443) (lf 3162443))) (node (node (lf 2214846487) (lf 8412634115505134338072) (lf 2214846487) (lf 2214846487)) (node (lf 113263053914246) (lf 116553870278714) (lf 113263053914246) (lf 113263053914246)) (node (lf 140203773452495) (lf 765694402843820040) (lf 140203773452495) (lf 140203773452495)) (node (lf 3506547) (lf 7674728328156437577760) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1597579) (lf 119855827861556) (lf 1597579) (lf 1597579)) (node (lf 101166882275492) (lf 116554004594732) (lf 101166882275492) (lf 101166882275492)) (node (lf 132505178595533) (lf 1080980466318344264) (lf 132505178595533) (lf 132505178595533)) (node (lf 3285391) (lf 7674512144379207122956) (lf 3285391) (lf 3285391))) (node (node (lf 1695889) (lf 112159246434380) (lf 1695889) (lf 1695889)) (node (lf 11363716796102272647188) (lf 126450682888244) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 139653010899102) (lf 8855473099850629562452) (lf 139653010899102) (lf 139653010899102)) (node (lf 3440941) (lf 7453232284685629177876) (lf 3440941) (lf 3440941))) (node (node (lf 47832446984211) (lf 1035911484024389656) (lf 47832446984211) (lf 47832446984211)) (node (lf 4765294659) (lf 1035927976698970166) (lf 4765294659) (lf 4765294659)) (node (lf 16711999717) (lf 81371712356360) (lf 16711999717) (lf 16711999717)) (node (lf 3473749) (lf 7305793441184017317910) (lf 3473749) (lf 3473749))) (node (node (lf 35736342749209) (lf 9150566928849641881624) (lf 35736342749209) (lf 35736342749209)) (node (lf 58829979623499) (lf 1144034160575987770) (lf 58829979623499) (lf 58829979623499)) (node (lf 16174948529) (lf 792721498568917000) (lf 16174948529) (lf 16174948529)) (node (lf 3473789) (lf 828755801064947750) (lf 3473789) (lf 3473789)))) (node (node (node (lf 11074117765) (lf 100064618528822) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 1026940568519524396) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151123) (lf 1117015860944044104) (lf 5839151123) (lf 5839151123)) (node (lf 3178765) (lf 7231844329804901122060) (lf 3178765) (lf 3178765))) (node (node (lf 2214731785) (lf 1117009264881107028) (lf 2214731785) (lf 2214731785)) (node (lf 105015642841239) (lf 1053958868151468084) (lf 105015642841239) (lf 105015642841239)) (node (lf 7181492323) (lf 1035953265466703958) (lf 7181492323) (lf 7181492323)) (node (lf 3506487) (lf 1071957876316946452) (lf 3506487) (lf 3506487))) (node (node (lf 13745439023113) (lf 819738698957897752) (lf 13745439023113) (lf 13745439023113)) (node (lf 1613893) (lf 1053942375477067830) (lf 1613893) (lf 1613893)) (node (lf 131407411962059) (lf 936857581996605510) (lf 131407411962059) (lf 131407411962059)) (node (lf 3514795) (lf 8781415875692177211418) (lf 3514795) (lf 3514795))) (node (node (lf 1335331) (lf 9372026936926361485336) (lf 1335331) (lf 1335331)) (node (lf 8634058124478159274122) (lf 5771952192) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1859763) (lf 101166210138120) (lf 1859763) (lf 1859763)) (node (lf 123154362793995) (lf 7674737338654227218470) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 79791760533807327459983364) (lf 119852807700491) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879702699) (lf 1117021358502264876) (lf 11879702699) (lf 11879702699)) (node (lf 117112082825364) (lf 8412670172889455689804) (lf 117112082825364) (lf 117112082825364)) (node (lf 3162391) (lf 855785093665898508) (lf 3162391) (lf 3162391))) (node (node (lf 3422724115) (lf 1026943869403299936) (lf 3422724115) (lf 3422724115)) (node (lf 34638576050203) (lf 1117012562409111604) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603345245796859940) (lf 9371981937213971415130) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3506497) (lf 6051252714582900473878) (lf 3506497) (lf 3506497))) (node (node (lf 10404369013426501148682) (lf 83567716073496) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1026937276964839618) (lf 9150611981338590085174) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 61030076833871) (lf 693635708220506120) (lf 61030076833871) (lf 61030076833871)) (node (lf 3211631) (lf 7231871362397781671968) (lf 3211631) (lf 3211631))) (node (node (lf 1351717) (lf 1144014369366392876) (lf 1351717) (lf 1351717)) (node (lf 114362968211596) (lf 1008926169741606976) (lf 114362968211596) (lf 114362968211596)) (node (lf 7986798647) (lf 909823886718533640) (lf 7986798647) (lf 7986798647)) (node (lf 1026904284635267083) (lf 7674728336952530599984) (lf 1026904284635267083) (lf 1026904284635267083))))) (node (node (node (node (lf 548899) (lf 136347495268359) (lf 8781587036667273412678) (lf 548899)) (node (lf 15503581351) (lf 126450682888236) (lf 15503581351) (lf 15503581351)) (node (lf 62127843434569) (lf 954875276826345544) (lf 62127843434569) (lf 62127843434569)) (node (lf 210015244632126) (lf 5534689831825006821388) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 253969) (lf 136348770959424) (lf 253969) (lf 253969)) (node (lf 131953275027600) (lf 5771886644) (lf 131953275027600) (lf 131953275027600)) (node (lf 1558295504352788506) (lf 8855419056655101018196) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211559) (lf 7305631310497920057364) (lf 3211559) (lf 3211559))) (node (node (lf 10182836929063844724740) (lf 1117024658043895920) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 140200551833759) (lf 1144050653250650164) (lf 140200551833759) (lf 140200551833759)) (node (lf 16577781959) (lf 9371999957110039068772) (lf 16577781959) (lf 16577781959)) (node (lf 3293515) (lf 7674611229068567592982) (lf 3293515) (lf 3293515))) (node (node (lf 4228112407) (lf 9371864807339775852568) (lf 4228112407) (lf 4228112407)) (node (lf 1035941177349128326) (lf 126450682888250) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8855513644349823500462) (lf 891795194289242120) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3408249) (lf 8781541979780278698016) (lf 3408249) (lf 3408249)))) (node (node (node (lf 7158066364012550996100) (lf 125351036878859) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 1035944469373550636) (lf 58827831877675) (lf 58827831877675)) (node (lf 132506252353681) (lf 126450683002952) (lf 132506252353681) (lf 132506252353681)) (node (lf 3350935) (lf 6124994649384040972300) (lf 3350935) (lf 3350935))) (node (node (lf 1302663) (lf 1035940073541779532) (lf 1302663) (lf 1302663)) (node (lf 30239992635415) (lf 139646433034292) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843297) (lf 9150639019429028773972) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 828755799856988180) (lf 3211569) (lf 3211569))) (node (node (lf 84023517546408279848181766) (lf 83567715975192) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 6644359235) (lf 8633995060882726027318) (lf 6644359235) (lf 6644359235)) (node (lf 2040039) (lf 114357061681160) (lf 2040039) (lf 2040039)) (node (lf 3408215) (lf 7674737329858134196246) (lf 3408215) (lf 3408215))) (node (node (lf 53330676293649) (lf 8855446045267516456984) (lf 53330676293649) (lf 53330676293649)) (node (lf 99740291233317385855918090) (lf 1144037459110920250) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 958547) (lf 891800691847462920) (lf 958547) (lf 958547)) (node (lf 3383707) (lf 7305703377987562766374) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221798021) (lf 1116992772206690358) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510409228) (lf 1144034160575987756) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14295916691) (lf 1117018059967332424) (lf 14295916691) (lf 14295916691)) (node (lf 3293453) (lf 828752500785184780) (lf 3293453) (lf 3293453))) (node (node (lf 5436088337) (lf 131950455947350) (lf 5436088337) (lf 5436088337)) (node (lf 135801968320663) (lf 119852807929908) (lf 135801968320663) (lf 135801968320663)) (node (lf 15772459235) (lf 1117019159478976598) (lf 15772459235) (lf 15772459235)) (node (lf 3440955) (lf 7453367392674450538516) (lf 3440955) (lf 3440955))) (node (node (lf 10268893333) (lf 8855256894083166552088) (lf 10268893333) (lf 10268893333)) (node (lf 55530505183301) (lf 8265123229802647207990) (lf 55530505183301) (lf 55530505183301)) (node (lf 130857656139978) (lf 720652908340805640) (lf 130857656139978) (lf 130857656139978)) (node (lf 3457381) (lf 909828290133966874) (lf 3457381) (lf 3457381))) (node (node (lf 2886000675) (lf 112155286732844) (lf 2886000675) (lf 2886000675)) (node (lf 42336231399437) (lf 131948912115776) (lf 42336231399437) (lf 42336231399437)) (node (lf 958565) (lf 909818389160312840) (lf 958565) (lf 958565)) (node (lf 83565836697611) (lf 882806693443436586) (lf 83565836697611) (lf 83565836697611)))) (node (node (node (lf 1138699) (lf 128649974464523) (lf 1138699) (lf 1138699)) (node (lf 11745452199) (lf 1144050653250650156) (lf 11745452199) (lf 11745452199)) (node (lf 1540295949585891350) (lf 1117004865827684428) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3293463) (lf 936849886958714892) (lf 3293463) (lf 3293463))) (node (node (lf 5570224147) (lf 1053965467167572064) (lf 5570224147) (lf 5570224147)) (node (lf 1414164371814563866) (lf 1053965465221333044) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 125909249589412) (lf 8486529217773582450784) (lf 125909249589412) (lf 125909249589412)) (node (lf 3195205) (lf 7231844335302459260950) (lf 3195205) (lf 3195205))) (node (node (lf 981871590588432522) (lf 1080947480969347096) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1026937276964839556) (lf 9150620988537844842550) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 110621361574202983892762670) (lf 792714901499052040) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3342703) (lf 828759099197227040) (lf 3342703) (lf 3342703))) (node (node (lf 55528894341157) (lf 119852807700524) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449747535) (lf 1117012562409111616) (lf 7449747535) (lf 7449747535)) (node (lf 16712130743) (lf 107764488110088) (lf 16712130743) (lf 16712130743)) (node (lf 1116976279532273688) (lf 891817192172601406) (lf 1116976279532273688) (lf 1116976279532273688))))) (node (node (node (node (lf 1204357) (lf 9060171828) (lf 1204357) (lf 1204357)) (node (lf 1368229) (lf 139646433034284) (lf 1368229) (lf 1368229)) (node (lf 62128917192777) (lf 1035940071326974024) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718399) (lf 6124985642184786214924) (lf 17114718399) (lf 17114718399))) (node (node (lf 385055) (lf 9060401224) (lf 385055) (lf 385055)) (node (lf 3557187619) (lf 131948912050228) (lf 3557187619) (lf 3557187619)) (node (lf 120410617757850) (lf 8855446078252865290324) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326247) (lf 828752501322055700) (lf 3326247) (lf 3326247))) (node (node (lf 10268876933) (lf 1144050653854679160) (lf 10268876933) (lf 10268876933)) (node (lf 139650795946142) (lf 1026920777309962294) (lf 139650795946142) (lf 139650795946142)) (node (lf 131407143526567) (lf 9150639029324633423974) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490125) (lf 7674638250666331865110) (lf 3490125) (lf 3490125))) (node (node (lf 1319071) (lf 9150539907251877609496) (lf 1319071) (lf 1319071)) (node (lf 44535120437257) (lf 1008922871206674490) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856716849) (lf 720660604922314760) (lf 62129856716849) (lf 62129856716849)) (node (lf 3506553) (lf 7305676355290286866468) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2483101701) (lf 136348502523956) (lf 2483101701) (lf 2483101701)) (node (lf 129204361715875) (lf 119852807929900) (lf 129204361715875) (lf 129204361715875)) (node (lf 8855446076609906966672) (lf 1026940568519524424) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3547567) (lf 7674521151578461880332) (lf 3547567) (lf 3547567))) (node (node (lf 1695903) (lf 1117004866834595916) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578662) (lf 1080976068271767604) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843409) (lf 9372062998708729348180) (lf 1843409) (lf 1843409)) (node (lf 3375413) (lf 7453277320681902964756) (lf 3375413) (lf 3375413))) (node (node (lf 100615985488019) (lf 981868287690702872) (lf 100615985488019) (lf 100615985488019)) (node (lf 14161584323) (lf 8486457137089800208438) (lf 14161584323) (lf 14161584323)) (node (lf 2040049) (lf 936831193717538838) (lf 2040049) (lf 2040049)) (node (lf 3359067) (lf 7305649328194964455450) (lf 3359067) (lf 3359067))) (node (node (lf 87046201075363972919787536) (lf 8855464059666025971736) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 120410282221763) (lf 1117019159478976570) (lf 120410282221763) (lf 120410282221763)) (node (lf 811091) (lf 747687700647411720) (lf 811091) (lf 811091)) (node (lf 3506559) (lf 909828290939273254) (lf 3506559) (lf 3506559)))) (node (node (node (lf 188423) (lf 9060286522) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 1035953265466703916) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 1117019159478976584) (lf 1744981) (lf 1744981)) (node (lf 3244303) (lf 7305658327697637818380) (lf 3244303) (lf 3244303))) (node (node (lf 14026940557) (lf 136348770959446) (lf 14026940557) (lf 14026940557)) (node (lf 9076626847213796245654) (lf 128649974693940) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504007331) (lf 8486511200076538052698) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 7674737328758622568468) (lf 3244351) (lf 3244351))) (node (node (lf 10805780629) (lf 83567716024344) (lf 10805780629) (lf 10805780629)) (node (lf 97926681079912863791333380) (lf 9150566945342316298294) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1071985919098699946) (lf 792710503452475400) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3408231) (lf 6125057710773940551712) (lf 3408231) (lf 3408231))) (node (node (lf 12013838499) (lf 126450682724396) (lf 12013838499) (lf 12013838499)) (node (lf 114912724082885) (lf 1008922871206674496) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523817079) (lf 101166478606344) (lf 8523817079) (lf 8523817079)) (node (lf 83571943931928) (lf 7305766430581369323562) (lf 83571943931928) (lf 83571943931928)))) (node (node (node (lf 614411) (lf 136347495383051) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 1053942375476805684) (lf 16040452263) (lf 16040452263)) (node (lf 15101239449) (lf 8855464088253328293964) (lf 15101239449) (lf 15101239449)) (node (lf 3277083) (lf 7305793435686459179020) (lf 3277083) (lf 3277083))) (node (node (lf 10403111059) (lf 1144037459110920199) (lf 10403111059) (lf 10403111059)) (node (lf 35738356244527) (lf 1080989262411497524) (lf 35738356244527) (lf 35738356244527)) (node (lf 56631493189671) (lf 8855473106447699329120) (lf 56631493189671) (lf 56631493189671)) (node (lf 3227975) (lf 6272631657866327261206) (lf 3227975) (lf 3227975))) (node (node (lf 1269909) (lf 954846689523990552) (lf 1269909) (lf 1269909)) (node (lf 47834058006599) (lf 9150666024534118629430) (lf 47834058006599) (lf 47834058006599)) (node (lf 140203907735783) (lf 891794094777597960) (lf 140203907735783) (lf 140203907735783)) (node (lf 3457393) (lf 855785095008075808) (lf 3457393) (lf 3457393))) (node (node (lf 15369281699) (lf 139646432919596) (lf 15369281699) (lf 15369281699)) (node (lf 14027448523) (lf 1117015860944044096) (lf 14027448523) (lf 14027448523)) (node (lf 2039929) (lf 130854232637448) (lf 2039929) (lf 2039929)) (node (lf 3892674571) (lf 909834889216999492) (lf 3892674571) (lf 3892674571)))))) (node (node (node (node (node (lf 548869) (lf 116553870049291) (lf 1071965575314260038) (lf 548869)) (node (lf 56628540137507) (lf 139646432968748) (lf 56628540137507) (lf 56628540137507)) (node (lf 1695947) (lf 1144039658134208576) (lf 1695947) (lf 1695947)) (node (lf 2040055) (lf 891820483057057800) (lf 2040055) (lf 2040055))) (node (node (lf 1155085) (lf 119856096297024) (lf 1155085) (lf 1155085)) (node (lf 62125695672337) (lf 123151745237044) (lf 62125695672337) (lf 62125695672337)) (node (lf 16644735128) (lf 9372062994310682837068) (lf 16644735128) (lf 16644735128)) (node (lf 3277089) (lf 7453160227091591118868) (lf 3277089) (lf 3277089))) (node (node (lf 7748434236364146507923) (lf 1117018061242564708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956087) (lf 1117019159478976564) (lf 69823350956087) (lf 69823350956087)) (node (lf 13208400238163494748198) (lf 9372063005305799114848) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3424585) (lf 828753600967917590) (lf 3424585) (lf 3424585))) (node (node (lf 87971266199692) (lf 1143997876692123672) (lf 87971266199692) (lf 87971266199692)) (node (lf 98531217785703672605851654) (lf 125351036977210) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411994799) (lf 720658405899026440) (lf 131407411994799) (lf 131407411994799)) (node (lf 3391859) (lf 7674701306558673305632) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597575) (lf 112159246352436) (lf 1597575) (lf 1597575)) (node (lf 1450149) (lf 1035940071326973996) (lf 1450149) (lf 1450149)) (node (lf 101553901350691461298487312) (lf 1026937269984591944) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3219847) (lf 7231790286609372577804) (lf 3219847) (lf 3219847))) (node (node (lf 1187975) (lf 131950455947336) (lf 1187975) (lf 1187975)) (node (lf 29140480991253) (lf 119852807815220) (lf 29140480991253) (lf 29140480991253)) (node (lf 17114554527) (lf 9150611997831264501844) (lf 17114554527) (lf 17114554527)) (node (lf 3309867) (lf 828753600833699860) (lf 3309867) (lf 3309867))) (node (node (lf 30238650343447) (lf 981868287690637336) (lf 30238650343447) (lf 30238650343447)) (node (lf 175926223028256) (lf 981884780365217846) (lf 175926223028256) (lf 175926223028256)) (node (lf 135805189808295) (lf 9150666053121420951658) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375445) (lf 936849887629803542) (lf 3375445) (lf 3375445))) (node (node (lf 1302679) (lf 1143997876692238360) (lf 1302679) (lf 1302679)) (node (lf 1663051) (lf 136347495612474) (lf 1663051) (lf 1663051)) (node (lf 16175194321) (lf 936833390257324040) (lf 16175194321) (lf 16175194321)) (node (lf 3391869) (lf 936849888569327652) (lf 3391869) (lf 3391869)))) (node (node (node (lf 2483200005) (lf 100059450884107) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 136347495612460) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 1026943867054456904) (lf 6107603027) (lf 6107603027)) (node (lf 3260681) (lf 6125039685380314759180) (lf 3260681) (lf 3260681))) (node (node (lf 2214731789) (lf 1035944471588290644) (lf 2214731789) (lf 2214731789)) (node (lf 135802505339063) (lf 1008922871206674484) (lf 135802505339063) (lf 135802505339063)) (node (lf 6913040483) (lf 1026943867054456918) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 891813891221798932) (lf 3359031) (lf 3359031))) (node (node (lf 819742003734659206) (lf 1080947480969248792) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14161633475) (lf 1008906378532274230) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098538) (lf 101166881873968) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3408225) (lf 7010528444612839030810) (lf 3408225) (lf 3408225))) (node (node (lf 15100813457) (lf 9150638986443679940632) (lf 15100813457) (lf 15100813457)) (node (lf 8043708269824413548682) (lf 1144050653250650170) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023635) (lf 936838887815544840) (lf 2023635) (lf 2023635)) (node (lf 9060286475) (lf 7674728331454972461094) (lf 9060286475) (lf 9060286475)))) (node (node (node (lf 1630343) (lf 9060401210) (lf 1630343) (lf 1630343)) (node (lf 4228243495) (lf 1080990361923141676) (lf 4228243495) (lf 4228243495)) (node (lf 14295916741) (lf 1117024657037197384) (lf 14295916741) (lf 14295916741)) (node (lf 3195157) (lf 828759097855049740) (lf 3195157) (lf 3195157))) (node (node (lf 1204243) (lf 1117012563684425818) (lf 1204243) (lf 1204243)) (node (lf 136901614297241) (lf 1035947767908483124) (lf 136901614297241) (lf 136901614297241)) (node (lf 1603345245797105732) (lf 8855464095949909688410) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3408193) (lf 6272586621870053474326) (lf 3408193) (lf 3408193))) (node (node (lf 50031738740763) (lf 1080947480969297944) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111747289221) (lf 9371954895824997842998) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856897103) (lf 936825693675814920) (lf 62129856897103) (lf 62129856897103)) (node (lf 3441003) (lf 7674584212968361459744) (lf 3441003) (lf 3441003))) (node (node (lf 12013887651) (lf 100059450884140) (lf 12013887651) (lf 12013887651)) (node (lf 936861435992506508) (lf 119852807929920) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523800663) (lf 855780690384781320) (lf 8523800663) (lf 8523800663)) (node (lf 981868290710913048) (lf 1071957878195994672) (lf 981868290710913048) (lf 981868290710913048))))) (node (node (node (node (lf 548875) (lf 123151745122315) (lf 8781541996272953114686) (lf 548875)) (node (lf 88859811120685952352403462) (lf 119852807815212) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1958095) (lf 1117021358502264896) (lf 1958095) (lf 1958095)) (node (lf 210015244697710) (lf 1071965570347876360) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 13758505101) (lf 131950455947328) (lf 13758505101) (lf 13758505101)) (node (lf 11216124835161333678096) (lf 136347495383092) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 50033349713947) (lf 1117009263874195540) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227941) (lf 6272613642368306118676) (lf 3227941) (lf 3227941))) (node (node (lf 29138736029701) (lf 1080992560946429963) (lf 29138736029701) (lf 29138736029701)) (node (lf 96114251527134608588390430) (lf 1144042956669141044) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 16577847527) (lf 9371981942711529554020) (lf 16577847527) (lf 16577847527)) (node (lf 3195211) (lf 828755799991205910) (lf 3195211) (lf 3195211))) (node (node (lf 4228128799) (lf 8486421091800106762264) (lf 4228128799) (lf 4228128799)) (node (lf 1035941177349128326) (lf 5771952186) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203773452463) (lf 792716001010696200) (lf 140203773452463) (lf 140203773452463)) (node (lf 3539315) (lf 8781532972581023940640) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1335443) (lf 119852807651339) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 981901273039798316) (lf 1400875) (lf 1400875)) (node (lf 132506252353741) (lf 1117009263874179144) (lf 132506252353741) (lf 132506252353741)) (node (lf 3293443) (lf 8781316788803793485836) (lf 3293443) (lf 3293443))) (node (node (lf 1302667) (lf 1008918475777507404) (lf 1302667) (lf 1302667)) (node (lf 1387172460461588500) (lf 128649974579252) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1144037465285836958) (lf 9150621005030519259220) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3457325) (lf 7674593213570546450452) (lf 3457325) (lf 3457325))) (node (node (lf 47832447049751) (lf 1080947480969183256) (lf 47832447049751) (lf 47832447049751)) (node (lf 5033730115) (lf 1116992771199598646) (lf 5033730115) (lf 5033730115)) (node (lf 1892581) (lf 87968782221320) (lf 1892581) (lf 1892581)) (node (lf 3490133) (lf 7674728322658879438870) (lf 3490133) (lf 3490133))) (node (node (lf 53330676293663) (lf 9371927857734559154200) (lf 53330676293663) (lf 53330676293663)) (node (lf 58829979639883) (lf 1026943867054456890) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507124760752) (lf 101165807435784) (lf 132507124760752) (lf 132507124760752)) (node (lf 3506557) (lf 8781415882289246978086) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221601413) (lf 1008906381149601846) (lf 13221601413) (lf 13221601413)) (node (lf 1351106279510458404) (lf 1035947767908483116) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6107586627) (lf 1035953265466703944) (lf 6107586627) (lf 6107586627)) (node (lf 3195149) (lf 7305631306099873546252) (lf 3195149) (lf 3195149))) (node (node (lf 3288473609) (lf 1117009265149542484) (lf 3288473609) (lf 3288473609)) (node (lf 100617327796375) (lf 1080980466318344244) (lf 100617327796375) (lf 100617327796375)) (node (lf 6913024067) (lf 1080989262411497558) (lf 6913024067) (lf 6913024067)) (node (lf 3522871) (lf 7305766418486741418004) (lf 3522871) (lf 3522871))) (node (node (lf 18143619768329) (lf 819738699360550936) (lf 18143619768329) (lf 18143619768329)) (node (lf 46734143692867) (lf 1080963973643943990) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407411962027) (lf 666609712007053320) (lf 131407411962027) (lf 131407411962027)) (node (lf 3375461) (lf 828759098794573850) (lf 3375461) (lf 3375461))) (node (node (lf 2617548835) (lf 9372062965723380514840) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 119852807815232) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 855775192826560520) (lf 1728691) (lf 1728691)) (node (lf 126452897726475) (lf 8781541983078813581350) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 9740205138888510980100) (lf 123154631229498) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879702695) (lf 1144042956669141036) (lf 11879702695) (lf 11879702695)) (node (lf 47834326425623) (lf 8486457149184428113996) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211543) (lf 882806691430170636) (lf 3211543) (lf 3211543))) (node (node (lf 5570207763) (lf 1026943867054456843) (lf 5570207763) (lf 5570207763)) (node (lf 32439015923739) (lf 1144034160575987764) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369789637) (lf 9150639022727563657306) (lf 15369789637) (lf 15369789637)) (node (lf 3522881) (lf 6125039690877872898070) (lf 3522881) (lf 3522881))) (node (node (lf 85232590957989897410068490) (lf 1008889885857677336) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 954875284410613892) (lf 9371972910223507357750) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 110620845065368920025317422) (lf 720657306387382280) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3244399) (lf 7305658338692754096160) (lf 3244399) (lf 3244399))) (node (node (lf 29140078338083) (lf 4295442476) (lf 29140078338083) (lf 29140078338083)) (node (lf 1695823) (lf 1026940568519524416) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 936845484885409800) (lf 7986667575) (lf 7986667575)) (node (lf 1035911486239457304) (lf 8781532981377116962864) (lf 1035911486239457304) (lf 1035911486239457304))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348502523948) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503646887) (lf 128649974579244) (lf 15503646887) (lf 15503646887)) (node (lf 53331750395977) (lf 112155958018120) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783983) (lf 5682263784414951669772) (lf 17114783983) (lf 17114783983))) (node (node (lf 647185) (lf 139646432968715) (lf 647185) (lf 647185)) (node (lf 1466419) (lf 125351036977204) (lf 1466419) (lf 1466419)) (node (lf 14698569931) (lf 9150566961834990714964) (lf 14698569931) (lf 14698569931)) (node (lf 3227943) (lf 7453205263087864905748) (lf 3227943) (lf 3227943))) (node (node (lf 10182981044251920580612) (lf 1117024658312331376) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015575691422) (lf 918834384642457654) (lf 105015575691422) (lf 105015575691422)) (node (lf 16577781927) (lf 9150666049822886068324) (lf 16577781927) (lf 16577781927)) (node (lf 3342667) (lf 828759098526138390) (lf 3342667) (lf 3342667))) (node (node (lf 10805829787) (lf 8412670144302153367576) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453701) (lf 131948912115770) (lf 44535120453701) (lf 44535120453701)) (node (lf 9372026984762097385646) (lf 909809593067159560) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3424633) (lf 7674755349754201849888) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1089541) (lf 126450682724363) (lf 1089541) (lf 1089541)) (node (lf 58827831861283) (lf 1080980466318344236) (lf 58827831861283) (lf 58827831861283)) (node (lf 1080987069898670284) (lf 131948912230472) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3416479) (lf 6272568601973985820684) (lf 3416479) (lf 3416479))) (node (node (lf 1433735) (lf 1080976069815566412) (lf 1433735) (lf 1433735)) (node (lf 34638307581975) (lf 112155958018100) (lf 34638307581975) (lf 34638307581975)) (node (lf 23623114832) (lf 9371999948313946046548) (lf 23623114832) (lf 23623114832)) (node (lf 3244337) (lf 7231889370199221420052) (lf 3244337) (lf 3244337))) (node (node (lf 84023517546408279781031942) (lf 918817891967991832) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5570650179) (lf 9150503894947532996662) (lf 5570650179) (lf 5570650179)) (node (lf 16712081637) (lf 666609718516678668) (lf 16712081637) (lf 16712081637)) (node (lf 3424599) (lf 7674755344256643710998) (lf 3424599) (lf 3424599))) (node (node (lf 10625612834976808763408) (lf 9371954879332323426328) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 99740291233317385788735498) (lf 1035953265466703930) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958515) (lf 909815090625380360) (lf 958515) (lf 958515)) (node (lf 3408255) (lf 855785095410728998) (lf 3408255) (lf 3408255)))) (node (node (node (lf 882795696851353733) (lf 1116992772475125814) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1433647) (lf 1080987063388209196) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 1144039658134208584) (lf 14698569923) (lf 14698569923)) (node (lf 3326221) (lf 6494001588452941152268) (lf 3326221) (lf 3326221))) (node (node (lf 5436219409) (lf 131948912230411) (lf 5436219409) (lf 5436219409)) (node (lf 7010591510958326464662) (lf 123151745466420) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15369789635) (lf 1117021358502264918) (lf 15369789635) (lf 15369789635)) (node (lf 3473723) (lf 7674728321559367811092) (lf 3473723) (lf 3473723))) (node (node (lf 101715631349911) (lf 9150404799263056248856) (lf 101715631349911) (lf 101715631349911)) (node (lf 55531042054213) (lf 8486484158687564480566) (lf 55531042054213) (lf 55531042054213)) (node (lf 130857656139946) (lf 738667307118723080) (lf 130857656139946) (lf 130857656139946)) (node (lf 3506533) (lf 936849887898239002) (lf 3506533) (lf 3506533))) (node (node (lf 3422871587) (lf 116553870114860) (lf 3422871587) (lf 3422871587)) (node (lf 44535388872717) (lf 136347495497792) (lf 44535388872717) (lf 44535388872717)) (node (lf 958549) (lf 936839987327189000) (lf 958549) (lf 958549)) (node (lf 83571943833624) (lf 891813892698193962) (lf 83571943833624) (lf 83571943833624)))) (node (node (node (lf 106507) (lf 131948912001035) (lf 106507) (lf 106507)) (node (lf 12819226795) (lf 100059853537332) (lf 12819226795) (lf 12819226795)) (node (lf 12618104419007622332438) (lf 9150566957436944203852) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162395) (lf 1071957875780075532) (lf 3162395) (lf 3162395))) (node (node (lf 10134659219) (lf 1080987064931844192) (lf 10134659219) (lf 10134659219)) (node (lf 1414162721943142426) (lf 1117015860944044084) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1892455) (lf 8855464099248444571744) (lf 1892455) (lf 1892455)) (node (lf 3227973) (lf 7305631311597431685142) (lf 3227973) (lf 3227973))) (node (node (lf 10805797013) (lf 1116976278525181976) (lf 10805797013) (lf 10805797013)) (node (lf 1630279) (lf 9371981917422762115126) (lf 1630279) (lf 1630279)) (node (lf 132507192090855) (lf 101165002031112) (lf 132507192090855) (lf 132507192090855)) (node (lf 3375473) (lf 7231916398394055458848) (lf 3375473) (lf 3375473))) (node (node (lf 55528894275589) (lf 123151745237036) (lf 55528894275589) (lf 55528894275589)) (node (lf 5302214727) (lf 1144034160575987776) (lf 5302214727) (lf 5302214727)) (node (lf 17114783975) (lf 108863999754248) (lf 17114783975) (lf 17114783975)) (node (lf 1143997877296545816) (lf 936853188446388286) (lf 1143997877296545816) (lf 1143997877296545816))))) (node (node (node (node (lf 1335429) (lf 3892740107) (lf 1335429) (lf 1335429)) (node (lf 12416589991) (lf 954875276826345516) (lf 12416589991) (lf 12416589991)) (node (lf 53331750363153) (lf 1080976068271767624) (lf 53331750363153) (lf 53331750363153)) (node (lf 140204243271870) (lf 6272559594774731063308) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 647199) (lf 123154362794056) (lf 647199) (lf 647199)) (node (lf 3959873587) (lf 136347495432244) (lf 3959873587) (lf 3959873587)) (node (lf 17114603739) (lf 9150593983432754987092) (lf 17114603739) (lf 17114603739)) (node (lf 3162411) (lf 7305649324896429572116) (lf 3162411) (lf 3162411))) (node (node (lf 14295441557) (lf 83567715909656) (lf 14295441557) (lf 14295441557)) (node (lf 1144019320927797406) (lf 1035927976698921014) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 127008828350631) (lf 9371999958209550696550) (lf 127008828350631) (lf 127008828350631)) (node (lf 3178833) (lf 855785094336987158) (lf 3178833) (lf 3178833))) (node (node (lf 10671579287) (lf 981868287690981400) (lf 10671579287) (lf 10671579287)) (node (lf 1477224663142154308) (lf 1026937269984591930) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 202317723713616) (lf 101165404733448) (lf 202317723713616) (lf 202317723713616)) (node (lf 3539321) (lf 828759099465662500) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630585349) (lf 136347495333899) (lf 4630585349) (lf 4630585349)) (node (lf 95668988559498) (lf 123151745466412) (lf 95668988559498) (lf 95668988559498)) (node (lf 1080987069898670224) (lf 1053962166686400584) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3383707) (lf 8781325796003048243212) (lf 3383707) (lf 3383707))) (node (node (lf 1695919) (lf 1008922871206674439) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578646) (lf 1117004865827602484) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843361) (lf 1008926169741606998) (lf 1843361) (lf 1843361)) (node (lf 3391797) (lf 7674638249566820237332) (lf 3391797) (lf 3391797))) (node (node (lf 6715326495144419672198) (lf 1008889885857579032) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 15235326147) (lf 8634031089679745056822) (lf 15235326147) (lf 15235326147)) (node (lf 136355549855972) (lf 765696606900404250) (lf 136355549855972) (lf 136355549855972)) (node (lf 3391835) (lf 6272640667264605274138) (lf 3391835) (lf 3391835))) (node (node (lf 10805829785) (lf 9150611964845915668504) (lf 10805829785) (lf 10805829785)) (node (lf 129206375243971) (lf 1144040757645852730) (lf 129206375243971) (lf 129206375243971)) (node (lf 811059) (lf 765702099425329160) (lf 811059) (lf 811059)) (node (lf 3539327) (lf 936849888703545382) (lf 3539327) (lf 3539327)))) (node (node (node (lf 319495) (lf 4832313355) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 1080989262411497516) (lf 7449485359) (lf 7449485359)) (node (lf 1531287650685304900) (lf 1144040757645852744) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3260687) (lf 7453232280287582666764) (lf 3260687) (lf 3260687))) (node (node (lf 11879587985) (lf 139647037456470) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651826838) (lf 131948912230452) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15772442819) (lf 8855446081551400173658) (lf 15772442819) (lf 15772442819)) (node (lf 3277119) (lf 8781541973183208931348) (lf 3277119) (lf 3277119))) (node (node (lf 12416393365) (lf 954846689523875864) (lf 12416393365) (lf 12416393365)) (node (lf 117111747289283) (lf 9371927874227233570870) (lf 117111747289283) (lf 117111747289283)) (node (lf 1957999) (lf 101164465094664) (lf 1957999) (lf 1957999)) (node (lf 3424615) (lf 6493992592248802672672) (lf 3424615) (lf 3424615))) (node (node (lf 15235063971) (lf 128649974415404) (lf 15235063971) (lf 15235063971)) (node (lf 114912724082829) (lf 1026937269984591936) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147495) (lf 882798990016725000) (lf 8121147495) (lf 8121147495)) (node (lf 83567178874891) (lf 7674737340853250474026) (lf 83567178874891) (lf 83567178874891)))) (node (node (node (lf 1155211) (lf 136348770959418) (lf 1155211) (lf 1155211)) (node (lf 16040583343) (lf 1116992771199516724) (lf 16040583343) (lf 16040583343)) (node (lf 16711852185) (lf 9150611993433217990732) (lf 16711852185) (lf 16711852185)) (node (lf 3293467) (lf 6272568606372032331796) (lf 3293467) (lf 3293467))) (node (node (lf 12013723795) (lf 1144037459715145824) (lf 12013723795) (lf 12013723795)) (node (lf 35738356244511) (lf 1117018059967332404) (lf 35738356244511) (lf 35738356244511)) (node (lf 61029808136231) (lf 9371981940512506298464) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260743) (lf 6493992586751244533782) (lf 3260743) (lf 3260743))) (node (node (lf 1269901) (lf 1008889885857742872) (lf 1269901) (lf 1269901)) (node (lf 56630151028807) (lf 9372026953419035902006) (lf 56630151028807) (lf 56630151028807)) (node (lf 140203907735759) (lf 909808493555515400) (lf 140203907735759) (lf 140203907735759)) (node (lf 3482023) (lf 882806692772347936) (lf 3482023) (lf 3482023))) (node (node (lf 15369281669) (lf 4832362540) (lf 15369281669) (lf 15369281669)) (node (lf 14027448519) (lf 1144037459110920256) (lf 14027448519) (lf 14027448519)) (node (lf 206716307161204) (lf 882809985133166600) (lf 206716307161204) (lf 206716307161204)) (node (lf 4295327755) (lf 936856486981271620) (lf 4295327755) (lf 4295327755)))))))
set_option maxRecDepth 524288 in
private def p29955 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45ba818c29b20651a86350823a8cbf020c818448f891e40ca105c05f0415028e32f80a2a2e3038c1ff80c0a2df038c8b6c401018118d631a808ca2d70a44060466b8ee219aa8b4c323036d459e03d9102a2cb1be4320514f80ca453a8a4c3312291436e86d80a2a2bf098485c50dd8df61c3e3d1870e8dfb020c13680c0879702141e5465d8146437409946598146196432e87a10f22190437e915f07090f3604283cca2c7019413780c0a2c30e74211515b832601e48ad515f800e01ba8aec2b72195456e0789159856e440a8abc0390119455627d9032a2a30fc402d833122a1454e02d915187360e1a860d0c10145453e28c83928cc7198c051514d814619643d0864100dd452e02d814f026545262a183b6a28f191439151458cb2028a8a1d0bd04151e1e3d487870b85450604486558caa1a6a89dc05b227544fe32286b6a27b0334039c05b00e544ee01e806aa273053c066825b219544de02d90b6a1cb0c8c14750cb80b643943a1869b0412004400290caa1cb016c324867521c9436e86d820c8dbf1dc436f4627802e028c3138624a26b03dc8985133817e10fa898c063034e050237bc7910ded1c0e37187028cff1d0c33f46358c6a028a32dc65b014518b617680a30c5a05a2897c03b00b603340368667022944b688381b6a257016c062808900da44a63228650a24f03c409851258892124a891c271063944861808324a23f1edc369c7a90da51a963b886a48d4f1a9c32ac7430ca944763cb86e8a2371d0c31746018c021e9e30587950f521e9a39fc7a90e7d1e5e3cc87968cc3198405151198e761d343de47298f521ca288bc5d902960aaa84dc29b05551b46192909b0da1445621785aea2270a6c154c5d9055144462f38612a21f174c2ee8600a21b0a7c18682f28ccf199c3d186428d43028c31386a08d3f1e8434f510b83aa13fc10751098f221a5a883c6850c8b1e4432250fd80be43f2882c14f036d440e02e80a321ba04da359c6b3051d44063da86d0a1ff038426181caa1fb00ec035464f8f46193a819c5c30c1640cc3c250fba142184a858c5d3216143e627490c38b86430c3a750f7a0ba13a287ac7a30d41436e86d8696a1e7017c87450f18316435e051808b0c6b19643d0864c8c631c0c05186350cc5188e349869b0c4618c4320870121ad43be32e80a2a1af435c03750ed8f221bf2875c69b0e861c02874c1d50415439e07890d8a1cb01ac0018130a1c7022414586b58c9e1e8c35a50e1810a0ff406050dfa1ba028a86cd0d9014519c63c88670a1bb19c486dc7910cb9436632f906502611aee31886baa1af001c1c3466d8f4219b286ac05d007a03340a790b780d6028c85b8640a1a71dc433e50c7a18e1a4a868c1910261433e3d086928cf31e8c33c46f98f421be2316c6790c4f1e8c32d400982d619e433e86270c5a196c38980a300120ec2866c6810371430686086608ce719cc3b88698a19704c403590c98cda431e3d08640a18b1e8c33350c38f6a1e1285dc083217541560429054a183082485fc6310d35427e84f87628ecb1ea43b250bd8d36028c3188660a17709dc1214175810205d285cc1d5041105d607e8174a16f1e8432c477d8b4218ee31d877c8c7f177431f8610a16b42843085025810205d218dc5dd20490c6618d80bb063142ce05e831c8d9f15f430f463d8c7a1b3a848d0910da107960f181e50ba11ece84e84b68c7f1ecc31f87930bfd42c68509038a15f023c1f650ad811e0d341f650ab8bbe17fa81cc5dd0c251afe3d486be8c731e5c31c86e906491eae3d59038a153175c2228460a14f17ac1c08472a14b06a418e90a3817e12c2850c7b3213f18fc3d2c7a50c15427631b8746a13718fc37250998bd2184a84bc6e50d8f1ed4363472b8e5618e484ac7ab0c151b0636083270c721ba2849c7b321231ed435e508f8556416e305905b0d81423619386e70c6f18dc3d3860aa02b15941c09014a11704ac15f47898f12170a844c7990e55421e2f8861ea10b1c9c39ec7b50e791b2e31c86cb057d420e2e187410f321e22840c4730e4e1cce3da8732a0ff41ec2e8507d8f321b0283dc02f0062138a83cc1e904f2090283bc277047d06c614481b1065141d61b283e4a0e70f041f250718c1e167c3d987b50eed41be25b84418f2e1e643a44437886e02b4220506d8bae111422f506b83b608fa822c341208941a6042840506820f32833c0a9015a12aa36dc7a10db50e36033838ca0cb1dc43395063871e142e28585150ba1418605980b90069417e2ea84ed20bb182c3a9905b8f321eaa82cc1dd03be174282bc067080a0e3282ac4070799414e20780c0a0a31004827c19d095541361f88426a0971304824c401087d411e2f885f70a7d41160428405078d40fe042833b207d12b60338339071d12a625680bd0951410e1ff843ea08306742608401095d40fe1ee83fd078d40f61ff838ca077182c19287a70f521b9a81cc5d30c1540de1d690358922182c39e90338f6a1e92818c279048507860f0823ea05f0eb42a4502d8ba61804274902b8f2a1d463d48750a053093c813c60b0d5e1dfc3d650258c0218443c990238f6a1eca301c5d30bc2180a22ac45308aa00d2810c2850b49407e14f82fb05e140760f082750431406e2248490a0330a1412745ff8ba617fa63cc419083a31e280bc381073d) (ReplayFast.packedGroup 6 0x1552916c72924571d1c25b52298e5e1e742ff522780f201f490384470e8248968448460a4470484236522189b2135c01a521f882212da90ec5810181486e2f085ff223a0c9a90cc28504a1485e35786d690e70d341f2483790e6485c2ec8836a42f01e403d87a522020bdc14d8836a42b1764909c7a50536440417b521185360bda907c5d3241b176c300520b880210d406052098992152a903c4470929481602f870121da42fc901d0ef2403003410551ff80fa0fe43a651fd80fe036406047858ec21e128fdc2ed062147e61e583cd06760fb28b2c38722ca01ba8b6c19d01c245b28fbc4db0aa947d601f8399070e47ce8b2806ca3e347c46db80c51ca147c606680c71ac947be2d48294a36f02248db81b8a1a30c8c0c790d0a3db065415b8130a237446c10550c180f2017c1338193218147ae0cc81caa3d306940a0518789c2461a8f3c48d0955148620084b08a37146c29085d0a3cb09c414a51e3868a0d0c2e851e180f6098c31646a180f6098c17686a0a18f431c10551dfa2720dba8eec4470921476e0ad9130a3b3073c89d91d7a18e08228eac063034a03028e9c039073a0f5c03691d1a252022a8e7c59b0add47362bc8558a3970f3c04551c9898e13aa8e3c0c5007201aa8e2c0bf0871470e0d48316a38309c40d4916ea0a706a482946a383a208e435181faa37f0cb41c251bd828246ee018838ca37306e404591b78c9e1a0a8dad13906e5469e20791a6a3670b4c16685d0a0a709fc82951b188160e4a8d7c4d50ab519a63348650a35b03dc0aa8140a357441c0dc51a98672102c1c651a78c3a463a353c24b0d4d469614d82f0a3470ffc8ca51a187ae022a0abc1570289467e3328681022a06dc8cec2a90d7e1b9c192519b87fe10e28ccc29f05e6465e88087a4a32b0ce41c6519380660dc28c8c609090d43363a690cca31f09fc2cb466ba0b60aa2315c1170cd618aa8c6c20923170ac418b51898c8a01ba8bac61d063945c61968386a2c302fc18b515f81ee04fa8adc61d04fe0c7a8abd05d09d5454e2798372a29f1cec3c5514b8c8a01aa8a4c63d0b85451606e83e30125450e279833906e50af615e86370d911a9e02181d101121a9c11c5141a19201aa89cc33f067a1742897c06b2192426a351c68f0d4544b63a584b6a1c70324021824d21c544ae0708438a2171c743c750fd81ee050216fd10904110b5e16b85c905bd002603e8008a1c701dc87150f180ee450231ac0770c6943a602f9142a1b7017c86d50e5818e43c2831c06720c5188e0308622a1ab063486a47b581a245823d8c25d21c91ebe03e91488f5b099c8ad47a980c2442a3d1c0eb225d1e8603b912a8f3306348ba479180ce45c23c4c18d22951dfe0c691388eeb0fcc8a9477380ee455a037c05b00dd01ae02d806a80e3016c038406d80b601b2275c5d509d505a603c81688413017c104408d80ee023211cc07b047105ae03c816a82df01e40b7438780c20e1a044c07701110ece03e83b2870b01841c2438b80c20e2a1c4c061071105b603c816c841f017c107420d80be083209bc05d026d04ce02e8132826b017409a413180ba04c21d8c07d07610ed603e83b4811701dc045477188360f62156c5d905590aae2ec82aa855f176415744658bae1192231c5d708c511862eb8460847701ec11d43b780fa0eda302c5d30c09117e2eb845e89db175427644e78baa139a274c5d509d11dae3cc87888ebf1e643af47378f321cda383c7990e0d1d4e3cc87528e331ea438c46ab8f521aaa314c7910c511a3e3c8868e8cd31e44334474d8f424512310c7a10c411c363d0876a8de31e8438646ef8de21bba36cc6f10db11b1637886c48d631bc4358474b8e9a1d2a39dc74d0e751cbe3a6872e8e3b1d3438e470b8e9a1c2a3b4c77f0ed11d863bf87608e371dfc38d47098efe1c223aac77f0ea918ce3da86328ec71ed43b1475b8f6a1d6a371c6e30ee91c9637187248e871d0c3b946918e861a42343c7710d0d18963d186248deb1e8c37a468d8f461a32305c7b10c151e3e3d7860a8f1b1eb430545c38f1e170a3c5c78d0b851e163c585c28c671e142e140178c66005a317c62f002d18ae31580168c5318a400b46258c4a005a310c621002d4346066805b225942e602f915ea13703c402e90d0a0f3062c8c4507787fe453a835c5d92135415e0419078a097020c83b503d810641aa80ec06720791a4e070904a878f02141e3409380fe024a1e4c085079108660328218847f020c11f424181060902121c0830485078604181e0848b020c122413f80c604fa0a3c063028d050603181408723019c1c8439380ce0e4a33bc34120ad113e032901c85df034c0c581d500f2096c02f80eb02a200ec87e86410f42188433b8693002e46240b590e92172133c22782ef0bda40ca896d12d00d5462603c80eb02d1461e26f80348287018c0a151858d861abe3bf86aea307033c87e5181833205160318144a24f064c02f82b7224d41462609050a2ff13cc1b8438f804600c41c7517d898610fa1cac067072945ee070843e8dc3182424446a5897e0674258467d8d4a19f234dc7430dc119fe33f869a8d2f0c4434b87910db91c5e3718716a2f31e8433b50bda17a083a8a0c25b019242e41249140a2ef01dc064824d0086022288dc01722361a6a8bac0e9029604c28b9c0810346)) (q (ReplayFast.packedGroup 6 0xe24360847f03961e041cd83971bea11ac9b593750a621fba3c0c47f0c124d749bd46c180ce009c00c86c11bee4d6c9bb46c1804e00641cd83971da518c69bb8df68973222420e888e8713182445983890fc2227c23f889b113a12e43ab8781113e104401380190a6a14f429d88a706e6106c45288988713182405a80a700ca018c0a481cb26d604241c482d705f22174441936110461b048354389816a029c0a481cb0c1222cc033806500c601643e3936110963e047b58daf1de60fcc15b80d1024e04ac7be915b1f0a09a43188388a2cb005400291648973018c397874b215212e408481ab02c54dfe26384e6a6fb111485348a5914202e405a8065114649a40f6822d050216842b088a520e612aa9bdc53d26ea1f82769d35b1be935ee0338d7b07360e747694d7b80ce35f41cb8d7aa6d7018c9b553798bce43ea9bbc39b073a3fea9bac7e9083a1fc28cec299233947d619691f4a6e7492493453718dea0d6a9b7c5e520e31594838536b9d064dac6bb806326db052c6c8536b80c63a0c6d75369804600640914e83a6d2053c0a88e82a6d33a4c0a68ef28ce7083c3398136a6cf02d405381caa25b184c89687bca6cb0c949b1c6ef0f7d22ce30488b2a6c3227c3f081b311054d7e0a781511d11199e08b866700d54d6696b906a916722cc05c80b5014e019c29a853d087e40149ac87eea6bb019c0318f231bee053c7c047ef8fde1f841c087e4a6b3072c0318f271bf6053c7c148b388fe0ba405c80b50956029c013801926b214f421f88b326b714ec1b948b39bf6019c80280b9016e3ffc1cc889b0a6a14ec45188b309fe41cc2ca900aa6b302e405380651f7e14f421f5357a48e48aa9aac5eb229e429a9a9c4b70e661d1297dc0b9014e4bea9a8c11121514d3e32386ff07360e14003806ca69b096c87446238c46082a84bd097064d4d2e0e7934984d2082a8c4d1890e454d1e8308394a68b10341ca53439ede0e6c7b85341815a02ac99fc61d0b314cf61f0933b86760f1a99cc5f90c3d4cde12f80c921dd4cd624c9024a6670ecc2b787430e294cc61a485d0a65f029c052833b00a600d20a9c15302814cb624d9044a6570984107532986d6014427a5327881215341a483c8a64b47e41f453238ec61af292ac35724aa118c2de85c109d64b9c15552558e5a1cc43aa86c524a94c862df82aca63f0d5c98ec4c909cd4c6e1aa84e6a633066c93c524786ae491a98bc3c107d51c6e26384e707b21c743ab43db8f1a1c6c1ed510ba2161dc298ac431011e0fa2989c307064d4c468008dfd0732401a970c5d925c14c3e6e68fb907323eea986cfad1f7a150c7e0530b8ea61dea984c4c909d249269248758a18f431c0375307810a01fc1f453058bda133481946cf8bee1b3a981c2f90c3d4c061268e629a931d1c6a48636a5ff10642cf52fd898e175481952fb8b4e10fa97cc41b0f65427684e84b88e571cac85452f7a046184297ac35909cd4bce3c592f18e5e117a977c55f0c214bb62ff92eba55a1e52974c4e925cf1d5436152e585320aaa971c3f90ae61d0c33046b3a3fe1aca1d5d07d22250ea61d483ab0c4d4b8682d9112a5bf021403f842f07d14b761d68490a5ab021404092d4a11717bc84552db899208d41d6854aa5b30aac96bc6c50e614b56228849c8a1314242e852d38f1a18ec2cf52d1846a0bdc2a392cf8ed21b5a966c77d0f194b2e3c692c98eaa139a963c7690a8d427e84f85468b471e3431d85a2a58b021404191cca587132427452bf8bc64afa960c6d30d911b2e36587b8a5671b1495952bf857e17fc31e879ea57b0a6c84752bb85f6423295cc63b0f1948969129094a56f1cac22f52b58af216ba959c79f0bfd4ac60278092a55f16e42de8472a55b176431b52ab846a1e9488082f0a553079c0f485d0a1bb0fdc198838b21ba0eda953c05f039e1882952c3f9066213fc1c5438989fe0e22951c0f10cb94a8606480d31aa94a7e06d8092a53b1504120529b8bca184294cc0df0336030294bc0df252b06740605293881a0e4a948c5ad07fe10ea1c1c0f10322017432d90ef220618948848383041d40ae276902b0bfd4a3e26484eaa51b01548da48b3a51a22641ab88b2a51b0d641a988a0a5170a1481d52898b4218ec3cd51f3a3e60e12943c0e101b238b2942c25b04be3ac2941c03907a6022a353c5430d4d4a062a183b28ca7434c329808aa4ff06440788168a4fb452c328527ba25202228e5c0c5007213048e58438a4f3020c13b80c0a4ef040c81252758c4a190a32ec05d0cb949ce02a8034a4e30cbc1968ff0847309640e8824704711ad635a828ca4df1674147525b833e03f40a350df880a496a09ac18d21be04d2936c1a104ee0c5a374d07d0dd149ae811860ea4d3131c27452678eb61d3a87cc4c721f149962b18610a4c717643d252618602182c36c82f4a4bf09e481e525d881e165a21ec0dd0879496e1a08394a4b3175c3c652578e56119292ac2ad0b7e13aa1bac5d90f190db61b6802106e9494e142841d24a31e3431d85a4a49f0374049524d809e0f8419d836ea4970a64924c6c50551491e394875109ce16f422f5245888a1ca422f524388a211b2920c30105e948fe03b807b243148f61b2846ca4771e943b18548a4730d9427a52378daa41f483552358bba48ce2e98600a463158c2a4522f89aa) (ReplayFast.packedGroup 6 0x1d4475685d10a520a5c30e87871af2076413382b721793ab61a684c509de139c4764e7f8c1a018c6b5818d00ca35cc05c80a700b210fc21c859b0afa0f741f18d831afe353c13480c725c51dbe05c80b5014e019c032806300b212d4209876f071239fc6c08d7d1aee35ac21f8439079e12240b08d6f031a120c255848d08a211b41ee83e31afe353c03e83f706620ec406385ad25f61c5c6ba92850cc539fe25a83890ede019c73f8ea9a70a37da6e3c2291b8d39fe9c7838908261dbc05c80a700ca057c6fd8dcd087e4bec73f8dfc9d4b18143fa4e7f89fe14cc73f4d398c0a0e943cec70b0f3923261158dee8edf1dbc4648d389d4701e4872448b807a0e240af848b271201940318ea51d464bec2d693671f1e3db47bb8ef507f609a40e780cf030a34c40be8e4d05623cec03b83829d4b02e4053843f1d473a1c7c64e9b8e1e1a5274bc26722b93a3e299843e9d1718743fb4e7f9d9e242a69cc4131cfe019c69c87b29cff1dbc20983990caa204640882291d41204640880651d5e096c06781cf00c63a2405a8e871d324d7c0c6877f2276457415886411da2433c8ad820b09fe3b92408c22b1d7d195605c80a7087210fc97d881100ca3aa476c84ff04d20fec1e7859b016e009432a8ed506624ccc2a0854304823ada32ac0651d5216b475d80cf1db209a41e780b7004a0f7c713823f1d6e092487986550ee520461e785ad0b360f741f188111cfe3a1e0b09366902301947528e1d00ca3ac475680b7004a08fc2ac8ea30492150c4084e7f80c6016473f8e8b1d823a6c7718e2f019e096c0a7818d00fa0fdc01c90b69cff018c02c83fb1cfe47c474b8e871d7a38ac0a7818d00ee00e475a4e7f89fe09a41fd80b700c60164012807d06624ccc2a08543048239fc70f8eb31d1e00e4062814f031a3ad60358645266d1dbe20980b9016e029c0338065004a1dbc7658ec71d4e10fc21c83990b360f3c76283dd25f63b2476683f7066209a427f93330a82150c1208eb48edf1dbc0ae93668edf0e24031876f02924d741cc848b08d63b6e790814f1efd3b3e83786048edf0e24241846b00ce104c74692fb262202e4053843f0b3610e405a806500c601647678ffb1f723c847bf83fb09fe12c413480cd031a18342b9876f0dc6442490086629d9f0f3c033806500c601641cc803f1f763c8c7c08269019a063403586410c8647fc327900307be022c7384e8da00a24761cc8ffe883f009c00c915288270e24033812d082637dc9bb841f1d8e15c62358482883f104c033812d1bee018c791841f0712053401d80e90ae224563218903a18a22f608b882788ba120a402c03b011515c60338df70076018c791814d00d5104e0968413082e107c05c80b500ce018c2b888c9271e05244138e85007612ac402848d002603ac774849b12063cca413c41f082e04b42b888c9271e05840a48413017202d403388270956123445e8013000603c4746849b1db6240e1d8914b0e2122f60338e95117a44ec1148e9e917b12340c6806500ce3aac05a80590c8219b48bc91ed026205ac76782b11d1a456c24d8edf1db609a48ff48ad8072218693e808a904f03a4402c57100760e2420b812d11924e3c24181610292104405c80b50956117402c8903117a22b43e486050bc21e543c986bf0e6611cc2258117100a21844138665222607bc310490388a211b49b0849b07c2061a464c15f271d22de2e085bb08e522660a78f889073019c0318ef7029a3a523e8c3c10aa904d615b8267026915c620e8417025a019c3e88d3300ca374c0318d950826107c1c480b9016a0164013938f0292057c0b08d7d1b6a03a40c68839090612ac258848d08a21834236885121b243bc32d8663056a0adc38786e31c02187470785710ae61504266820726aa112c31483b10082382c6b183e10791214603280671ba609a41338e0f0c3a380241cc06700c636540c680e900ca374c05b80b50cba09a41338e0f22ea38023e8c06700fa01e47058da30973126c9bd412d883a0e241cb891d122a18143ca8729025a232483688d4825b226420b841d123a22dc22e8389122a0e6c031938f02be058446a87d106ca08ac17184b9107221440968d8f05324afc1918d86825b247420e838906f2245430287950d7e04b23e8c0b9016a18ae2368451095504b60a4841d0fa2016448182e31072214414c812d05560aa402381f10c554e3e1c48488a71b073c9a6538b8712120a9c4c15f08d6122a9c3c161039524761cb839b071202e405a891d1bea120c255838908a211b49c2c15f09114e0e19883b0a70313fc2b952a383224a8a9bdc0b5004640929b0c49d02fe0fa248ec0270032247429c8372a6b702dc05a831ea5d708ac2d74d31823e0baa48ec899073610441c4822b045214cc29c85af123a34c47c2c5d31da71e9c3024d31902e20f40fa8904923b009405b823f1b7e01946de855f1a621e543db860510f6242c40b82350a0224443078579123934c66988636916b22b41c088b4914f0adc86c48a5a5d6181244fc1f509d922661cb839b1bea11ac20b841f0712226444dc0b5014e05240e5936a9133018c6c88d7701d2117424481630306357c0208669811619a408b488f80ee01f43e48d5f07c237e23c0c0631b2206440c68d9f02f236ba360c26904b637f42d48de4871302d405388b30c12))) (q (q (ReplayFast.packedGroup 6 0x8c25988510f5a1f4c3fa88e5107a04ac22488550bf2409443d8da320d60a6c36186bd0ed2440439992af214e242c3eb855f07ea187c19982f903aa0bc23ebc0671c1e18742c18e0112220bb42a347ad8bc217fc3ca87930d7e1ccc2398449105a41ac43541bb81e615c40338df70c12122c0ec815f03761dbe15882ea8377019c25f8db501aa018c6ca818d017202d40dd8e010966019c0318d95016a008c428861d0f96383c1fa9025220603c46d141bb80ce12fc6da80d500ca374c0318d95016e02d4011802505f206ec426933910ce40946d187ad05da0fc46f08e0b0cab154412041bb817202d425940f38ae2019c6fb8609091612fc6da80d500c636540c680651ba634cc02c849f0caa06ec46d88df0bba443c3ca87932046184c3078267056e0fd488190ef002203cc07a91090f0e13ec10741bb8ae2019c6fb848b097e36d4304849f016e02d40dd8893045637ac191831d1c0106ee2b8806700c636540328dd303b237dc0af848b097e36d40c680d50c12127c31f85e10bfe1e543cd87930d7e1d848118733255e22dc03380651ba637dc0dd825b045637aa0ddc06700c63654245849f0376184c88b88428377019c0318d9502561954245849f01aa06343b7805903761f5c05186df062241ac42147d787ea105428189190a6624320ddc65501aa183c1fa81ba8cab019c03e80791c16126c6d141bb80ce018c6ca818d00b21d34340806700c636540c681bb06020aac40e463f80b21f043fa87e50fee1784887879320461ccc309860f08e6099c15b83f5089a43622b8c48b03b2019c03280630ae20e741cc863f08fa11ec25e8fcd1e6a12fc7c980cd029e06343fa87e50bc217fc3c990230e6611cc22487e7093e1fdc74b86128c7f0e741a684bd00ce008c00c88111d1915c624581d90ede019c032806300b215c425e84bf0caa03343eb815f08fa23d40be863f200a3c9c7ab8fbf00f203c420f8fa7007a073c89d86410cda18841bc87888c7f0334033806307363c8c0c6841f0c7e3e9247ad3771ffd1f5e0ec848b0ae24da423d87e50fea17843eb87d911a74acc835465580ce230432a88c79f060e6c7c048c19f120e6c7c6489988d64da232ac46b0ca920460af81228cab057c9b44571804600640a4857108d6048a2b8c06700c615c41cd8f2d097e22622b8c4bd1e5e12fc0a78f8c8a0312f47ff448b8ede1404245865511e5122e1c481d90ae21dbc0ec8501091602e405388111bea0e5c7478dfa90230e249c281d88917009c00c848b08d60cd2245c399073602e4053806700c614cc21f8e8d1e5e057c3f4814f091608a47d547c5869a019c03287950f361d443848ead074a14a42e8857d0b060a5c47b88f50f0e106426488af06ca23b232ac38111a114063e281d90caa1dbc1c488fb0172029c033806500c64e3c0af815d26ee3a347dd8f231f022344418843f0b5a17847f185ff0a021dfa3e2c1d90712019c754465583b211ac9c545018f2a1afc97241d98ede019c013801903b2140476e8d7b0caa1f144578371083220423e2c65503b2019c6be80631d0a1dbc3e287e9029e4d9c74a47c58ede07640338d7d0a023b7476386090caa23ec3e6839d01a235ec0328eab00b20524460836511a21f1447648c18c12120a408c53911ed19560ec80671afa140476e839d01a235ec0318e850ede12fc74a818d029e1954408847d083e18fc74f481180ce35f40318e85097e3a540a78ec70c12019475587f5090e1f0402c83650fca1fac3e2c5e10bfe1e543c987510e664abc23984eb0896113401e81cf24ea44ea32acd7b004e00641b7837108fa1f8c20c85390fe1140625e876f03b2104405c80a7087e14e429988ed11e60e2447d85df0bfe1e6c3c987090e660e7c1a68357118211b422190a711a107660ec83990ede14043e280b9014e019421f92fb0caa3b3475384ff0a6623ca3e2c39b10223b2a280c1d907320e6c3b78063097a3a247658ed70c1212fc74c80cd031a4d7c280847d083e3a8431fd1ab2275140669d80651d5e018c74487e50f821fd41c0846f08e20df42ff879303ae0ccc13482671dca3b4431f8e8a866b14bc1b9431ba1921e220ecc7c5271e01946b980631ad635dc05c84bf1ade063425e8d811af60fcc1cb80d50c120c6c1c0846f08e2076419a833300ee01f403c8d4f1afe35b424d933c866b01946b9825b045635d20eccd770c1201946b98d2d039e07640eb8d710e9e1e4c27984eb0bfe2412199c18d21d1075e0ec81d70c650c6e0328d7300c635ac69680590f96236c199831b04ce0adc877910321da004c07980f50716140427e88c68637360c696831a866713fc13490ef21da0e2c00983350666440c15d82b5118f17fc31987928f8b35dc3e281611add1f160328d7300c635ac0338059004e00640c68e7f097a120423e8d811af60fcc1cb80d506e6107c2778d71039e234c6c184ff04d2231c29485f70bf64d6c6bc82b70f8a42f2469c063097a36046bd847d004e00641b980d5072e0fcc24081491ad6234c1c0852f118d234e2af80651ae6018c6b58d2d00b21f2c46d8135063735e418d861d11bd231e48588c711a611bc238922908c539fe0318d6b031a01946b98d2d0ede02e405a806700b20e243e688d1096212ac47d8483070211bc238837d08a223cc23685f71cfe360406a85ff0f2a) (ReplayFast.packedGroup 6 0x199a486c02700320dcc29d8482915b4474302489980ce02e405388311ce2031403586430c9e472a41cc63f06dd20c600c91448edf073c12d87dd0ca244243b782088fbb093404447d99a5a05a23e4c28506510d3e0b084c326cd05a603381691f020d3c1158f78869f03cc03381691f020e8c03380631dee03a4084883900ca3dbc8c186410c861a34862864f019e00ec08b845d0fb23e4c3ee8f8906a60d3c0458e4f04523d94953807d0f920f7c7c847dd80ce009c00c836f079e0f8c0458e4e8fb301940338f6f016e009c00c802508220e74460841f06e63d9427281cf03f6091c11f8f728c7f117408b42ef896a104a112c0cd0076016485b416985de05a425a83a301e6033401d806700c608944478f34844b0e8c079815102d20bbc11284b5019a00ec0338063073a18fc03586470d0e06e40c6818b1dd118fe033806500c6009c00c937b02fe127c24d8e5d1c7639c473e83e9031a0dbc304847d0c7d08961778169074603cc0a88109016a009c0118019010e061c812849f09360fa4112839d10620dbc23d847d0fb21f743fa87f711130c04858483182a20334033901107a622b2112c06700c6243479a416985de34ec11283a301e60544066803b016e02d4033806500c6016403586410cda05a47e68f351eb61e64893889882d30e8c0798151019a00ec035864122f2019c03184130fd20b8c17488891062213c47d82991a823ba495f818b01d60bec0b44d41819a00ec447c18d111d34ee17783a301e60544084806700c640140b184130fd10896079817f044a0e8c01d87b10826243603280671f9a06340a880cd016e02d4012823f1fbe09848ae90cb1133462c80647b1831a2262112c06700c63c8c79a8e3b082602dc0338063004a08fc4068f130492092c78d82251e050bbe1d180f3017202dc05a80a700ce018c177818d0316063c7748f2b26f60c7424f817f087210fc1e787b090ab34c4894918285df02e4053885508720f3c21f83a301e60bbc3d8c5ad0b360544066803b016e02d4033806300b201ac32086430c9219b432786bb1a6238ec73587990f620ac418b8e7885df02e40538855087e10e41d180f302a2033401d8019004a0f8c1ef806b0c82191c32486870d7606dc177853904010bbe2d6859b019a00ec033806500b2169c48682ef1f963f3c12f91fe85df02dc012817f047e0bba486c0671fe201f448642ef82a20334033832304b60a3469d8f3d1a820bbc7ce4d3b84b602dc05a8067048e47648c58fdc921b019c03280631f6a3c6c7f48fa101d249c49534855874603cc0a880cd007621548a5868490ab12d41d180f302a203340dc43a380ce03cc05b80a7003237dc6968db5074624347068855018e034c6b18deb249e10bc14a4855896a019c0318d9502962152486c4b500ce018c6ca814b12190e8e03380631b2a03cc6fb83a31a5a36d40c680e9029604cc33886850cde34ec70680d5082606e269dc0b9014e10e41e7864f00ce018c6ca8db501d201946e980b700b200946998d6307c60f7c7038e0b00920cbc69d823f1bc134ee03d81d50c4934ce0208d31818e022a696c1610f3b12fc9b343a380ce1e7407980631b2a0e8c0a584bf1b690e8e1d180670f3a37dc8c8847b0fea17840338d330c010e8e0338df702c203cc033879d096a36d41d18e0d121b035442ac06700c636540c680e900ca374c05b80b500b206e434286710f3247b4158890c8747019c3ce84c3074636d2384c0c70cd10e8e079806700c636540a584111bee18241d187090f3618143fa82e300ce18240318d9500ca21546e94919816e02d418b49118d0a06e23cec0671bee4e3c3ce84110c120e8c384879b0c0a0b8c03280671ba6018c6ca8855816e02d442a82b7121b0c5c700490b8b9611b23cec0671c1a03cc08480b9016a0e2420984ab090623ec22885e108da0d342ff879d074124160338db31b720e5c6da48f5872e375a472cd67072e358246fcde9072e37ba45bc0631b260e5c6cc4899819a223a449c2b70efd223e0a791ab00d521ee320806a811b0934046486b8e121fd43cd860490cf08ac7f648518562436a426c4c31efd210e0328dd701aa36aa41ec1cf041120b611a901e903b159428148119aee3b1c1cd8eca8fcf13fc9a547d783aa43a23e9c1f5055e1eb697384ec8ae30984879448b849a49f43b9437f84b6073c1268635011a0dfc328910904150766032825b04b237220ddc0b7004a08fc0dd8d57048e356a0ddc249049a36fa079c48b097a0764245857101e602dc053806500c612fc0dd83970f5a05240af847d1b9a36446d7817d1b3e03c43e9826904b637f48f78de48fa70e5c6fa802700320dbc1e7888f00ca373420f8dc3039e03540318d91031a0fcc32e838121d11eb63e987ad113237d23e9c065113237423d6c3f30f5a0004002889900c601646c98db30c12063406a93690fa6098469890ef05620b7a3d6c6090f5a1f4e05b802526d211ac11f8dde8f5b1f4c11587ac8fa70fcc06b81d504c201ec03180230032048c2358d9302fa34c46d082b107051eb644c8de8837707642b880b700ca01640128dd71bf618240dd846b1c1234c40c2823f0562359c6f18045045643c46f741bb8c12057c24340f38ae2019c70681bb01e615c40338df70c12122c25f8db501aa07640af80651ba6018c6ca80b9016a)) (q (ReplayFast.packedGroup 6 0x644334484d80ee01ec05b8025109a08fc6ad484d80f201f400c817f249e0f7c6d24827813a05a4413807700f223940bf8da7072e3682413c169013a089436088df04b604b40b0890501a606340a480f301d2016424582b5109a04b40b0809d120a1b040b488df01a606340a482ef104e06f2426c0591c120cb40248625039e371a15ac66f056a196a413c09d0d8205a446f812d02c22414191822504b6034c0c6814901e6209c1cb82ef1bfe06e40c680e900b21a14245867100f601e43cc8ddf1b420ac4936482782c224141918e050f0302dc05a82e3062d19a6074884c89171a1434086710e9a0ad61be8132844b019447a8dd0813b04b40b0814902d203cc1cc8781044a027441882b504563dda15ac06510623db405c80a700b2033c8c1825b0c8212f421c92fb07be3e3c7c5817f23fe064479d409d844a1e040b4839901e600ec09681610292019404e8f6d1c8e08a440280c51eba0f3c115848b1ed10276096822b044a1e04096816102d203cc15a809d018a033c724409d900a0f741e78161029219a404e48058172029c0138019087211f41b7409d807603a402c8e49013a08a47af4669807603a48c186410cd23944114807d06624a9c7224669a306190c3278804856b08940b4839901e600ec0968161029203a402c8e4d018a02741148f62844b03343c08169073203cc01d81490172029c02c8225109e12f421f86690b5a02e4053843907be20c40c680f301d205a402c8feb25f601f41fb83311fde09a486c865b0e9a0adc15a8625039e467a334c0cd0076450405c80a708720f3c21f8059109e03a43cc878923da0ac41bc837d0fb216b448c8e68844b1e040b4839901e6052409684bd031a033401d888f113202e4053843907ba0f3c21f818d019a00ec07480650c124bec2d688bd044a395c4138668844b019445980cd0076226c11248bd87f60fdc7e848b380ee01f472f489b816e01940138019004a097c12c8e611f5e19a422e8241245e0dca44cc0b9014e10e41e7843f00ca016472d92fb0b5a01dc6988fc91f6619341fd825f0e99223e05c80a708720634066803b01d2019402c83e307be3f1430492fb045601f41fb8fc91f66097c426c9030cb51e060b480f3025a05840a48781109a18fa427c18d019a03a48c1825b0c82191433690cf0f120e041be9202909b1824066803b01d22454035409d80ee027231fc399073600ec074806700ca01644608f710c7e394c03b80c504523d9c04ec1cf013a44ec1bc92748c7f18fc1148f668c7f01947b8803b00b2073c31f83e104563e5c7bd807d066249d48c1409d839e01dc062913b0c8219b486792a702660dec04e820a8f0312d41cd81610f0208ac01d87b11ef51e060a48161045203a4067803b00d6190433690cf096a019c0328781111e4d0a3c0c0cf0736096c8f6878112320ac43bf91d91ecd1e061cd8f871f521e240e7838104151c3622d85d08ddb04240c346c1845604b21d1c32909761d2c376412d825a03cc084936b097e226a15dc47d0fc904b638683a302d21b046fd83971bea01946e6806700c612fc096838911f60aec42782d705f242c447f861d0c3637f416e84ff0b9a14a447942bb871223ec0318d9100ca373403382b7057637cc85885ff11fe1e5430e861b0ea237f427f88f31d5a14a2386c3a30d8237ec0b483f301e6018c6c880e9021201640b18daf0f82063406a82ef0e1a19c43cc813306f243343e080631b2203a40328dcd00b2096c1028de50c52011c1138dc28e1b018c6c8818d12211b0605c80a7109a130c21c816900ce1c341d1884d09864bec98883fb0172029c21f85ad1bca01946e686c101e637d40248059079e060c6af807701921e0486b484d81e6018c0848163107312f49c7470d8746016407980651b9a018c6c888311abe1c341e7816907ba37e41fb83310fb236bc25e841111664144241845102f212723ecc04100ee03a40c68d31018e194432686710c521d3410281308e1b02e40538691897a10e21d1c3a3019e03140b4839b07321a447f28fe11062399a348c3a3019a03140b483990172029c34885ad087610fc38683e310991c362618e4a8d230e8c06680c502d20e6c0338e750306231a31fc0a70032024a280c69103f50e8e079803b00d6190c1d185010c7e03cc0b4839b00c63c9c07490c50c9e00ec013801910720f3c1f0808b1ce918fe07981690736018c79380e900ca3efc32190c50c8200ec804807d06624a9c7d3863f083d14061d185010c821c340b480b9016e029c0328063004a1f6478384c3087210fc97d83dd0b3616b47948f251e2e0fec27f825f0ade150c2a082411e1d1f6632190c5098603cc0748169073600ec45988bc8a031f64079810900c6058c3e086410cda190c0b4839b0076019402c8f831e4e3efc3cc818d01d204cc1bc837d0a0218923ecc0f30212018c0b18169073612f43f488b320de3a92280c2050e990e8e0b4839b073214040b4839900ca3ee41cd8fff0c821c3486780b9016e029c0338025087e4bec2cd85ad26223f841fd84ff04be43cc2b7929d1fa905a607980b9014e019c0328063074600ec0b487d91f763c8c0a6889926ee40142618439087e0f3c2d68fe3019e460c321864f0116060c738489982d212fc3ec83a301e6018c0338f23029a03a401d816911324014068890d08ba) (ReplayFast.packedGroup 6 0x1c8411481d0840b01946d580590a7e13dc11487811b5104d60b48135004e006410283710a7214bc45a841911aa0e044844205810e10441f4413581e605a40968017019601041cd8065026a08141e793671b5608ac1148dad1b52096c16f824d011a166c35a42df873601946d580cb00b24dd404ec09d1165081609a802701e605a40968017008203a400c837109ca01dc1cd806526ce36ac279822b1b5236b40e7825b049a07ec34590cf254e0dec1054135897e03cc04384b90dd902760e7825b011a0dfc328812705bd005e0b480f3025a02743158635040a10440b08065002e210c6ea82ef00fa04d41c4c22b1b9504d603281611b56052405b80b50916097412f8dcf22ea376200bc0f302d204b404e862b0c6a08140b0814901d201641c4847d026a36dc00b807d0662107c11583811b5236b402381cf04b6446a09ac62b004e00641c4847d06de03cc0b4812d013a18d4102841107d212d40a481350c7201f403c817f1b4918e606a848b831a03a402c884c826b05a407980e9029204b404e862b0c6a08141f983890902009c00c847d06de04d423880d5031a12d41a6825b04d2122c34481b8891705a406a83cf096a0fcc3928427091623342d092450ef1122e94485fe826b03540c684b500b21f2c46d81330ce204d432e868504b606f4209c6390c09005e013801906de0f3c1f980e9017202dc02c8db700fa0cc420f822b1b5236b402381cf01ae096c00b865d0e061c5c0ca92a507160ecc6d88dbb09ee150499f438982d203cc096809d0c5618d41028389082618ac0968161013a05a4304848308ce34bc05c80b511a223ec1c0847108de17fc47984b10bee1f121c4c0f302d204b404e862b0c6a0814013801905de23441c0847108de23cc1c4848309160f3c20c83710a5623da245c16901e604b404e862b0c6a0814177838911f617fc3cf86ef08ce23cc3e680d5031a0fcc208834d029203a402c88af20ea23b4360848b056a4e34815448b871223ec2ff85d304ce096c13490b11be223fc28787c4856b03540c683f3091643640de82b7064908160b08149004e0064102837306e211f41e786690e121db47088db9056a034c4644781839e446a15ac0e91192063419883f700fa02e405a805905691db60a48161040a009c00c837308fa19a43848371079e03a405c80b500b220c46b28d5500fa0fdc198822b031a357406982b584b60ad438791e707611c260328dd710623562334c019004e0dc41e7837308ba03a403280410cd21c246d546698082021c00c802706e20f3c05c80b5014e01643e78db91b6e10fc1fb859b0cd208ac6d692a1111e06546d884b1104e183430e876d270236ea334c25b04d236b42d58dba840b05840a480e900ca016401380190f0201dc02088051c22375c6dc83f70662063406387cf079e0dbc22e847d08fe045c33486650cda18841028798900b20141b284bd2715223e02c804100ee03a415a88278c9e022a3e7c04100ee03a40c680c70f9e34c23c0c161029203a405c80b500ca01643c08831100a35946aa8d59079e01f41fb8331031a08ac6ae80d304b60ad438783b10fb312f48f3478182c236e46b388c9031a384403e80651bae0524074805901a6096c2458781096a06e23c0c0b9016a12ac1c4848308ce05fc24e46358c5602740968161029203cc05c80a7004e00643c0863506de0dc41e3845d08fa209c3ec80931acd209e0b48827082622ba413c4170832234447b83810a5623ca3ecc041091a03a46dc818d022e19948bc816b0936369a31ac6c10c691f3e328864f0ce20ad409980a106f21f6231ac62b07c21e0404e8169004e006431a80771ace0bbc3e6847d06e61f2c1c0852f0f9d18d631583e1079e1e0404e812d02c205a407988271b7236b46aa83f301ae18d40c884b91b3918d602080651b56096c02c8635049a22ca413c62b07c20f3c3c0809d029203cc074816900ca01640c688271ace35646ae80d505de096c426c48b0371209e0c6809d029203cc074816900ca016402080c71a6646e432782ef056a375c12d8dee8f030f74402462b813a04b40b0814901e603a40b480b9014e019402c86c1104e21343158781031a12f421c83cf07be223c6e88de91ac2096c0698d330c9e0ad2447c0b9014e10e41ef83cf031a03a402c832d00920e2444780a1012e0fec15a864f1a624bec6b4488f8172029c21c83df031a019402c888f1ab2357412d80d30cd1223e05c80a708720f3c0c6806500b2031c3ec86691b96097c97d8dd88f0336cc02484bd0172029c21c92fb07be36ec1fd84b9111d18ae0b4809d104e2134360812d02c2052407980e900ca01643c0889b07ee0cc43158dd11b6637a46ff825b031a034c453462b81d2019402c80490c5636ac6d891ed0cde18940e788b3845236a2315c04901d2019402c862b1bce372c8f6866f0c4a073c1148dc08c57063402480e9021202e405a806500b2034c4598dcf0c120c8c12e848b037a12d431584829167034c0c680e900b2096c87790d90c520adc0e782291b89226e03280591b6e37546f68e03031a034c12d8323056e122c0de90d9096a0fec97d8e128f031e0409641d180ca016438786250766150444d88b303aa07446de48b380ca37240e78dbe913702dc012824091330634069865c911f019402c8dab1b5a3674950825b0c12)))) (q (q (q (ReplayFast.packedGroup 6 0x1e8e1c085028f431dac3b3854a8f3f0d5c836479d871a14a20b4c16918c11cae2eb872a8f37408c3c0479980aa0fb2155c5bf05551e4e2e985d715a11e062b2929a8ee70da41f6476f8da6407a3b6c00910451c862ef86008e37416c15747098d8a41aa376d11f0c211b8602a917e8d83031c8db46b583264782350c1930d411a362f2881c8d1703449a7468980ee4cda334c3550e35197606b926e8c7f098c8fd463981be47aa046c043011918d606591a08c57038c948462384e24a622c9c0cb23a516461fb87ae84cb09943d4452b82a21e8a265c0390f4102e61f880b880b3068c02c41538332054a25cc307213112be0d4915a891703143b94135834604d2220c2772079109e2a7905683c309d40f0441f89fe07ea1d2c07900f648421c4c40f070709e4060437f883612da1bdd027247d0d3e0fa82528667178491942efa04e094216fc75309d10aee17c9338856b173c16e422582a200ec8684205881209e42a8859483f7459431141d983aa4caa0e8c5eb0bc2179c69241bb82d2317c2b08c6482d315942b18c58813b00e404e4135820a4cd2096c1cf04ce0822079c5d12272137401a40b9865e0f441d840b58a224d1204ec0c524f601aa02cc407093612ba013c4df077e1552012c591017e164a00cc2992065005e27f93488013009c00b812d02d203cc05c80b5014e019403180591d0e00641a68399009222dc6c58d87037610fc21c822b25f6166c1e78d8f1b36034c12d83fb09fe00940bf83df1b0a365c075818b00124b8c246860d095d009603180651b1608ac6c7825b1b0e0f3c0dd80591aa20fac87284b91b09006609680271d0e018c00b816901e602e405b80a700ca0164012809d1b16361c0dd8d930032366421c8831079e0f746a88d9700820fdc1988d310c9a1bc41d883b3091a15049bd8d8521ca09841208d8c8033005c03180651b1604b40b480f307e603541148d89008e073c1158d8f04b604d400c8d50826b0bbc126880c813b3a1c031810900760e6c04e82291e0a3be49af80cd22761904321864f03a2433c03180651e16073c12d820b06f61f7471e817f1dd601e407592a6813b00ec03180b9014e019421f8439069e166c1e7809d106204d47778e31045608a40628ef11dda093412d86b5011904d641880b9014e10e41e7822b04524bec09a8151019a00ec032806300d6190432190cf0c9e34c471a87e71c7d04d60a8803b00ca018c7198efb10aa3bfa04ec063069e02dc0328ef51e12054411592fb1e323cc412d918309fe190486790f326963c4481e8f00804f12f400b802702d202740318d99025a1824079822b1b1e01946c582291b12073c0dd804701ae096c1f98059003235441268817026a202200cc1bb014e018c02c801902fe024c6c283e1030603ac6cb8d870662062c31341bb816e018c012807b047e363209ac25b07020de42f0820b0bfe1a543c986250e6603bc23a402782d2005c04e8063025a03cc08480b700ca009c00c802500760e6c7858609026a3be49af80cd037611f41b9836f083e13941e78f05039e44ec32086430de2193c3468d3103f638f4115924d1e3a3cdc12383f706620ecc94e8f148377005c0b48063073604b43fa81bb03a308ac78e41bb8f82005c0318169073601947858d3d01e600ec096805904b6460c3208229219e3c140e791d90416178c1bd84fd0bfe18843ca80ef01da1e1a09ac60900c608a4782822b1e3a033c03180651e1605840c1876f1c79027603188b707320e6c797401782d2019c04e8135073206ec00b81d1097e23020e8c12d02d204d41cc839b013a06ec0328fc701e6053402c884f10cd005e00b938e8377005c41c4135813a005c079812d026a052c37084bd097e241209ac017271e005c09681350c121fd209ac4b5002e1f0404e816901e6042403380650bfa1f943f7848708e211b42ff85c70b961e6c3c985290c76408c2af860f0fee15f43f8859f0b4210441cb822503a212fc6d9409d802e04b4079834d026a182404e814b0fea34e40968609002e122404e80cd01e600ec0968609002e052c3fa87c1069a03a40b4805903760aec3f7837908e217fc3ca875100d614bc32087eb0c42132c27341bb825a182400b8486813b04b4304801701e605a409a81d9013a0d340dd886b074906ee0798169025a04d40ec809d0c7e12f40798169025a005c09a81d9013a18240dd84411d49076600b879c83af111c22f41bb89761fa204ec0b9014e019402c814d1b5636e4418822b1aaa36b402092a1097a10e41e7809c826b005c0b480f3004e006409a814b03760dc43f187ef083214ac3f841d18296096c31c41bb825a182400b81bb06ca121a0ddc0f3026a052c00b812d0c121fd42e982ef0fd21f0406a818d02d20fcc1cd80e900b2009c00c837305760e041bc847108de17fc3c9879f0dde08a40dd804703a2075c95382b50d02099c19281bc83af01941c441d1829602dc012848b047e07620ddc0651b7a08ac0eb8dc104b60cca09ac017025a1b8409a81690736005c09680f303a208a430483f300ca08ac0c181791ab2355c6ae82eb0376354c02381cf01ae096c15887c3070507461cd80a700323554049839b03a2011c45941d1873635541f08db706620f3c30483f3082203a40e89075090d074603e80651b5608ac6d6825b01ae12d4102859b084e) (ReplayFast.packedGroup 6 0x163c30f4b3580a60dba39fc7290e7e127c5ac81d709220d341a983a707ca2cd2788c2851c1e227a787c5d30e4115fe2bf921c9e1709cc94b4f09809e014c0c34f058aae07842944f03860235a2780c07f010a0faa170c2db04360b82163c2c70ba1363e09c82dc89b305440a58d8e83d713640fe8211054207aa77dc5cd0b8a0b6a77cc6790c85177605784b083a317740e845238a4617424a6c3011299245648a88f29def06a418e47c181561f02091c05302453afe75f8c129deb08d4909457b8af63b7c2d7424f846a093a741ce831b5e4db46bb4eefa646151a776c38119b53bae12383249b2f06ac6cb4ee986c6114c2364ee5848e4692771cfd326023e6a767c0851d9d279e183830113cd3b7e13682730aad3b76136823e9db308d41784dbd815236f276bc19f028118d602286349dab076c1224ed1833e03f409f4ecf867600d2099c0e902653ab675689e29d930d1c1e34e9585ba47a416c4e5f8c26426474a4e49815239223c9c5d90f2507460e88e5e9d8309fc2cc4eab9d5629d275fcbc705f62e0275ec301064d231e4638dae9d77366c24e491598b6245275bcc5b122a325a750c5fb1d521742745ce8b1d413ad614d92aa9d670b74758c1010ba13abe05580a906393ab6547823516193aae6948235178d3aa615082a300693a9620084389d432e2c1868b2e9d3f0c04309911f05e93a6622490a68ddb0c0437682f49d2b17945ba4e8d86020bc24b5c2fb12d52c965c1830d16493a2e1838301164505c60b8849c81f717d440440f981f203ec2e84e4d8bba3932744c0ad017a072a743c1050ba1202615182d88387070c404419b83360c72742c2e705b139fe14d829916351a860ea86a09cfb0c043c04e7988324942735c04d01250abe0fa82ae87730fa48fc83b920a939a614c81f50f5b1eb41544e61849a027272fc5e519a90c7e05580a9063d397653481f5160d396e0f6822c9caf084416e4e5386720e422a2c4c90a8939161ac8e448f4715843d14e5194e207d45884df19be20952727c2851ad139362f385e916a118469b186109c9302b42594e47860e42843c04e4586ae308271fc5d503ea43da62dc44718b510ae218842b018138f62ea909c8cd717543354d419a8213a271dc35f08d90b7e2df82de9c6b49249474e31a18649a26ffcdff2031384e2ea8ed28f1717bc14c878a8eef4bdc3bb4e1182224952707c7590ea21bbc3bc83251b661682706cdd3095531860fa8c609c170a642f7876a9c131c2c3ab4e078c6e381637387c89c071edc700c5d50c6d1f36264854684a707d43e682529bff4b0c6f8c6b10eb137be2ec8de09bdb07d49844deb8bb207d46f4d09520fa1d4c6f3c2a90b7e13a21d1c1b30745378e14290211b8b37141924de1850a4a2c6efc63705f21de46eccd61210d375e20e93569bab1e3426492c69ba7103c8434dd1880e12aa6e7c40911920f32335c1f50cd5372e39987a4910717544414dc98fe213b26e3c11125b10f6620c83d89b0f361c24e4dc58c761baa6dec0bd087136ee20784aa9b7304040a14db5850a36d26dbc5f70c3d36d62d1903b1b67157c17c908690e70e9c4394db1850a4b322d1c2850b4536ae0d9909c9b5348b48364da78836105c6164da586a623ca6d1c5e5186936862b08d589b3b02b425846158c6e1edc30a4d9b880e0f226ccc1b30651365e0b281869b2b007c019836e8ee702443b94d9389fe4d326c6c44511e51f8600487e09b17050416b4d89899a15842a34d87880e12c26c2c22902c5360e14c8d3c9b0310748104d7f875a209a6bec3eb01ba10fa6bdc34b006935e605f84aa9ae70cec1e44827904e406a6b8c05d21cd35be850860e9adb089c27a4d6b8bce41c26b4d3650c21359e2b192d29acb106480a4d63810e09423e6c7cd0d5935862af85a09ab30a142d04d558f4a17942b2926a9aa711cc39b87409aa30a140fa919c9a8316ec9244d3d8bb2423a45ec5d5117934ee18391109a7311b408f84889a6317ec26ec4dd0ba113ae83e8753055a34b42754d2f870204ac7914d2d869a042423642afa5d20aba079c5fb01e532ae028846c916f176445b4c61a0fa233262dc449191d246648c931c98b30d5c98f8919a5e21d5a48ac445198524462eb8636921b07d482f490980aa0dca482c5df25d9240e22388f291ff1d4c93448fb853217b431948f78bfe1e5435f82a90b7e40b247ad2e7055d1186222846125c923ce2eb92b691db0a0481d48e5852645aa46fd2e91199236e0fa8299261123562ec81f5110523460fa88cd85320aa2464c347266123060fa82ae917b132496548b7a496182a45ac1f506b2417a459c409018122be0f682a8914f0ff41e4489b86b241b21a0c341080a0f22447c30721f5220e26490f690d717cc2944867883a3e0a42ac0bd063d213e1b39222909b174c2ea8afe9087002445448398012220a418c1a10639209e39f922a903b00c40108122902f1d8c3bb480d8bd20c1c3084809837e0302402d09123491fde2ec92bc8feb118c3f8c72f0ead1fbe2fb85288fd7157c15d4461a5ae11823f4c1ed069a13d23f3c4c700311f9626392ca8fc718246d747dd8bca159430747cf9966159465547cda0fa0aba3e5c5630ad6316a3e2c5630ad632b222fc447240e421422f47c3865244742ff47c18176072a3d7d2112122444a3d4c5611961)) (q (ReplayFast.packedGroup 6 0x43fa8f7d0bf03b147b60688d4ea37f0e5c8df41978026353a0c4cd4f031206a47124189a3da47bc8618e1d056e099c0c481971c32033444991d923f5062633a90bf2186387415b81891d2e04b406791fb9c36089c71045ab8b5610fa8fcd2a9048147ce0678d4ea3e3465471441978332065c70a909b1c2d44168828e24a3df47bc0ce8e18a3df053c8f6c1a71c2947ae1fd83f91c5219dc71551e9829e353a8f0c25f2339474e89d8e1aa397087c71151b9a32a389a1a3c557068d06960d28146a2ff00f48bf51b784ba09ac7108e2f01c6100c8b151ab829204c40c681611c3146861718e22a33f0fc419783b2a33b088471051939c4246461158e22841f0bb40b74011832a017415b867321de440c8848011041d19ce005800d0ce5462e13d90f31c393ac607f8eb0a31338ac86f8e28a30705240a7813f1c2945fe711821b1c3545ae27b85a90b2d45961cd84bd1c593ebe0c7825d0e9908161028faf0b4e03928aec07b04c643ba8adc4030c3a12f42585153a50e45361f983f107ea38a47158e2f0a22437a8a2c1592261450689c9272a27f091c70f5127a50e353c88b803d223544760a38e14a237034403751178736353a146c24705190b261648e22a20f101c1a351058586388a82cc6771c511f5e03d87d6970f01540c4818f031a062c7128e151c2e100425e8063010203f425884ab24b6186c24c82cd20b22e1a87bc20d21b6433c000887aa1e709a46a750f1802a005a134c0d704d20e6c20f4d7387ba35ca220c25b21d24e340ea8e1b0882387a863c001001a431a875c18921d638940c981951c2e385424d8174a1d706248ba50e782ae388a872c21b1c45438e710825f01ae0e6c20f90d99c3a430e1118e229dff069475fc1451713056c711415783122e240ab8e189713062c92d8e16970f44e401a4b1f802e38a258ec4ff065a0fec1c5450fa46e3ca2284c50f0a11281e5c48bbf05f62dda4fecb6f180e0bec5dd49ef93de2cac1868b8693df0c1c1808b1c93db2e241838301163d279e4f389e913de0c3450349e793ce27b417d89fc92d725344b58978929b25344ac4b859d163afa594cb29061a2e1271cc0cd220938ce719824b048e38e2719ce3304923bfa770d0c31dc20f5471650c387ae0f4471550bd81a246247b250b1931a2ae60888ab8a14309848ec4f6587a23d924a6c94d129d2f96180830716352e8e5a28ba305f62f926d1c5e71b45052e0a58462a11f12042545085803e00cc1b950818dde4482838c29f05f64aaa837c2850da13c061b28f009f2f3e5c25c4ddb846a1b426e0cf7d029e3c7a057c0b3015e4b5423d84aa9abb176481d4d5b8bb24a2a6abcd5b1b82355c1238d5c9b8309241258dc09b7f11ac1b945dd816617726adcd5b1b7e09346ed42a5806600c4152490b86ca242c91c44dd8bee137282bc6091de53af60418085235d184618086111d793cae1808f2b1d7940ce894848aa05b2b7c20e8aa4a057126c8275027a186139a80ac1f526e540461f1836c8d170344345500d929207d44df46cb860e1b2a17bc23505ed3fc626d85569fdf136c2c185569fdb0bec81d4feb859617426ffc2351bfd0d1e1a3849707993fa624b84aa9fbf0b6416e81a51d6605027eec5d520b93f562af930291ef07d447b4fd3803e464a7e8c0cf22753c2e2078f0a9f9f103c20391f681e73aa40794fcd86460974871428b851644ea7e5d1c1210d3f268368fc7888a42027e2c30d053e0bc27dac44925b93ece2eb85d912713ebe2d482049f5710bc1f245778aee47da5c4cc0d17120c34596441f87f6107a7d4c0c500dd3e860c780d50cc53e7620785949f370ffc1c946d1a03e0bec3684f97a6c64c4a7c9c907103207d44204f91807a01b2044c03901113e3e0a481409f1b4aa411f4f8b880e126c99d4f89880e4cea7c3c4f31ec53dee954904a851744fc1454f7986620fdc1c34f73807201b26b9c3fd1ae53a0600e8f7285e70a7c17949e193c241ac4fc4d75834e051226cce8109b235d2720c07b00f239027bbc4f11ec53dce01883709edf00cc01882a522713db6021808a9daf03f476b400f801e00548744f698676366a7b3c59f01721512225c6710c52112c0994d418782127247bc8f70b7235027b2c3f108493d8e02a82008693172c24e83491b353d7e11785589ebb101c1e34f5b8b3e4c2c27347858f0a140a79ec7610f753cee0f991129e6f0154767443d87be10f26eac5d51ba91b2e2f486cb21313cd602d914c8a331464256438587ee0cc41c2424381d6062c0b541e9848608fc0f485549d0305440a78e809e6713542ab4f2b9e561b9a72dc5790aad1ca61408e5a8e0b1ca43824f31819e01ba469c5e111a53cbe17e8324889b03a422684749e5b0e9c2aa43c98aa20f22795c6d31e530a6c1794f258abe140a790c44508e53c7606681b7220e01b278dc5cd0b8a0b72319c29b0c653c666e684ff1bed197612f865c8c7f064c31f408d81920232426c5d91099054e07b81528033176400c43a980fa0ea278ac05d21b1371e13991ee96e313fc95290eb04191a2e1ce803f00d9004e0a7868b073641943c48013000647ca5acc07925452d362eb92568e7f2d3439f8f14967f4d4414d8dc69663023c1dc473f969a127c5ac8449097a11ec5988b3f0e7e1cd4853853516e13c5e37185749e2b0ccc5bc4f138bee) (ReplayFast.packedGroup 6 0x141c5812b216d149e1648e2907f6017c70a819104c201e48618e1d09fe436a28fc02300520624293451b880212f4255448f80be385403c819101ce098402e862c872b09c413b8e211c3e47cc3eb438f9c4a49e470f432180be38540118029031247040718e2522c60adc70e42c9881646ea10ac21500dd0ae67988215800a08220e4c67b221207540abc2b70411017e01882151c5e0ae435c8e2302b6055c10a8e2f04fa387402f82791c3e42e415881890289017e0ab82151c5e09f470e805f01fa385c13f8e2504f2387c17681d504e638848f981c9017e01e413080e700621a5488490f50cf243bc11d816f07ee150416442b982ae0854717827d1c3a09e470f81d504e638848f9827f1c4a02fc07e8e17020203fc13084f70a3638a415c867f041508560ab82151c4209b41378e1f1c3a0c8434a838f09ee15c21c7c3210d2a055c10a8e2104de38741368e1f03aa2c7c0ab80bf071d0c8607e8e1702ae085471082711c4a09b470f82ed04de38740ea81c9017e0984073803121ea19e411d816f0a82150c164c48d079a38aa10ac3211c520b2470e8157017e00c410a839486430b2470e8d4f00b603f470b815704f6389413a8e1f23e6039c1fd86b4859300c428f91f3039203f470b807904c2055c05f803103120e3471484ff21b60ac475f41c982ae02fc05580fd1c2e040407f8031004600a40c4818b0326386471290530c4609ec7178d4f1c4238748318e2904d247ec7164157820203fc01881570392418c714420f9c5613dc86f41c9841e38bc01480230312055c06080c3039238941648e1d01fa385c13084ff07f60c8470c818b0b310c860619287051f445c20f8d4e841f00a4011818902ae030406181c91c4a0b2470e805f01fa385c03c810101fe0984018848f0c7e15043508e2b0c32083c34c85d10a9e0c8470f82b103aa42e434a910921ea1c3c877823b02ce0a3a107c1890392083c7124619831203fc08081c91c4a18fc3508e2b09ee146c30c8e288d43153410785d08c7f123c0ab81c91c4a040407f85091d81186601480230312055c06080c3039238941648e1d01fa385c13083f70b32062c70c9287222e07ec6a7459980f2436c1588efe891f072430e8e24851f150426d9188841f1864169832082af055c2058e2882af100471682c91c3a083c0ab8e1f051e0ace2078e2e851f075400b84ff0d3a1c0c1478331080e38aa107cd4f019e464a0abc1c91c4a083c71182c502ad083e1f782c91c3a017c07e8e1700f2098433090ef217e43b42078e2f041e10141fe8e291c5a13fc878828f8eea353a107c0fd1c2e0b2470e840f005e09047158e2f07de01e4130805f0cc61c5c87790ed0cc21d0c2a0840b080238a471684ff066215bc1c38419076507260e4840f051e434c0e4885101fa385c1648e1d020203fc0178189041e13dc28d8e2905720acc70f42b983260984073803103aa0bb43eb857102de0fdc34a848d1c5643d41e6854104750ace120854f0aa2174424e91b6841f00a4011818901820a3c86981c910a203f470b81930592387408080ff01ce00c40178699056638ac7e7824120aa387c246820e856700c40e493451c52214407e8e1700f209840c982c91c3a017c07f81010052008c0c480c10d32198c38b828f0dbe434c073802f1a6e0cc435082410b32387c306861705da18fc2e8816f05720acc262848e8d43017c0c48541076e12348db85d10a9e1a828dbc617096546261db83310d713f3e02f85410aa21a863508e1e8d734d14714469983124d1471483f31c5a1a641fb8e2a8d33462421984351b3615e4258428f8392214407e8e1703260b2470e805f00f2040407f826101460a3c1f983f11c5238ac28d90de851f00c407f8101039203f470b819300f209841648e1d00be21440518029004606241f780c10d721a640178e2d250e45bc70c8e2106460a3c2cd8fcf1c520fdc715918909ee15c432a8e1ea31316542cb854d0c2e17427e7c51b2689214601180290312030c8f680c1080638b20e4c023005206240e48527818647b406084011c59072671781c90a4e00c41c88e291c4621440ad8d7490a30b2470e84ff01fa385c03c826103262142293c3fb07f246220e4ce2f0592387402f80fd0062062427b91b70bee17ec0a285270a3e150427b8e2f1c2e064c03c82610cc2028c3a190d30d0e15d47e781490326039c01180290312030425984b1091a12d40e4816f1c320c040de452781fa385c0c982c91c3a09840178526a36f13dc71780fd1c2e064c1648e1d020203fc130802f0ba2136c293c2411c3e1f5c018851f87ea0fec716901d1c510b26164851e8a47438c6a7451f820203fc01782190a4638a428f85270ba1148e08080ff005e086428e8e2f0a46353c2008e2d21c7088487145239a9e00a401181890182030c08080ff005e086428e8e2f07f6018407e8e1700f2098429191b722fe42da8dbc02900460624060818b1c324a1c3c8d29721c5148e0c481490289098612b85231c5e00bc13087910a260862882c189026212c425f91e91c311e4613091cb1c4209748824523a3c2098228ec51d0a45098670e82671c4a098470f802f20951b761fa83fb07f238b47148e2b010a1e42161c60d1c32063415880c3014a38840c4814f01ca388c1618e25236e0c8c18786dd0c8a086c8e951fb82b2))) (q (q (ReplayFast.packedGroup 6 0xfbc1fd83f707e638bc7158e2d09360f341e3854d0ba2185c82080591c3210ac13e827304fe38747108e251126353a003c0151c2e017c70a826101ce008c0148189014600440078e2f0392103c06080071c5a4a1c8b98e191c42353c0a78898800f004428f80a3059238a402f8e15000e065c70c40078022003c71781c90a3e028c0038e1d059238a402f8e1500ba098401180291e16445c6a78e210cb204dc3808703217e192c15c812700e504de1648e29222e003c7178d4f00be3854130805d0146004428f81c90cb20e148758e2a801f004401180151c2e003c71091731c5a0b2471480071c3a147c130828e801f0b2471480071c3a13fc008851f0146017c70a8261004600a4007818d1c3245b46a782691c59004605180071c3a0b24714805f1c2a09840de813703b238bc27f80111c4a09c413b8e211c3e462c2b88e2d0d3a1c0c9528b1d1c5640fc7134137817e028c0038e1d059238a402f8e1501ce02548f691f31c5a3884190827304da04dc7178e1f0cea13fc8f741d98146001c70e805f1c2a0984073827f04f2389470f8195056e459a0dec0a3000e387400a8e1700be385413080e7093638ac03e81bd03b238bc13f8e25032a45620ecc1bd002a385c24d8e2b091a028c0038e1d059238a402f8e1504c213fc00890dd1c4a150c13b8e1e837b02fc051805f1c2a039c04a91ed23e638b4710832104e609b409b8e2f1c3e19bc387821e8147001c70e82c91c52062405191ed23e6147c7168e21017e12f4190827304da12ac7178e1f09fe076474d821e81470b24714805f1c2a001c70e80151c2e039c0118029014606340ca812f1c32389425f85271a9e123c7178e2b09fe0cc40de916d1c5a09a43ba8e210dfe4a5c8328e892356388a0dec4bf017e05cc82740a3800e38741648e29042a3894051827104ee09fc7108e1f1c5e01ec0ea8d928147028c0e481bd1c5d028e02f8e15014604ac10a8e25059238a402e826121de191413780071c3a098401787d72096387a137c38100e6353a051c2151c4a008c0148189014609bc71781c9081e456c293861d20a609d48b580e4842b0b24714805f1c2a001c70e805d04c20adc051826f1c5e07248778645221209d41c082151a9d09d6130800721b63872137c0a3000e38741648e2904c213fc86d81bd859238a40038e1d09fe157c00a8e170062008c014818900f601f441b8e1f1c56101c24d83cd018239242a987ee8147001c70e80151c2e0b247148031031202fc051807b00fa387c715827909360f3471784b30aa613fc3f788368147001c70e805f1c2a017413090ef2212028c71782792172387a051c2c91c52098427f820c800f001c13a8e1f04fa38bc03d826104de38848f9805f1c2a017413d8e25032a198c38b821f0e9a1a04330869b21de19c405f80e70312028c70c8323037a1e246a741bd832a12ac25984b50c1a06f4095830e843f005470b82c91c52123424d85911c55028e00382751c3e01ec130826f1c4247cc02f8e1500ba09ec71281950cc61c5c13e8e2f017e005470b82c91c5212fc247904f1c5612342c84007802a385c082810300be385413080e7005e062428f8007014638bc28e81c904320ac4881819522ea3892051c38b1a9e0b248718e28800f0e2c1648e29000e148c717400780be3854003812902560e2c208851f002a385c0828103059238a402e826101ce008c014802f031214740e4840f04321d3405180c10c824194882861d0bf20b8416d8e1b043e449c07240079a9e0b24714805f1c2a0e2c28f826101ce00bc1ca8007031a065470c8e250b3202b40cd84bf002a385c0828103005e062430d85d10a1a08648d081ca8b330b2471485271c5e008c01487908a4f103c30e86a4891f101c8154395859238a41cd80151c2e00c40c4807d000238ac036840709360f1c32584ab079e1c9425a8422800f017478a8663226e0ac43818007043213dc3ba438b8a3e005470b82c91c52017c70a805d04c200c40118029031238b48b684011c3206346a7814f097a12ac246849b1c5601f4198865b226e1c3c01f803d0762389c70d83cf0dc10726017807b00fa387c32a8e2a82df13fc007d205001e0e2a00ac16f002a38bc8618e1d00be38540c88079059238a413080e7004600a40c4827310a2072406080df01c6353c70c8e2d029e0fcc78a82b1056e09962578e2483930054159416f9c42017c70a90c31c3a072415b8e25056205bc0c48316839338840e48e25002a38bc01180290312103c829861d22b61a9407241c982de47cc00a8e2f2186387402f8e15032201e41648e2900ba09840118029005e06240e4865b0cc2123c387869b1c3e103c12080c10a8215447158331076e123472484ab0c1a12fc18783231c3107261648e2900be3854011802903120fbc1f980c1250e353c4498e1882df47cc00a8e2f2186387402f8e1503220b24714826101ce00c40c480bf04fe09e47128e1f05da0724247816f07ee123471583cd0b1612ca00ad0c31c3a017c70a8191059238a413084ff07f600541328e2123e6149c15b83951c49099600a80bf059238a48618e1d00be38540c880e7031209b41388e1f1c4a0bb415b82650a4e1a548f686791c5a1f640b740158a3e0b2471483fb2186387427f805f1c2a064403c805d04c2198433190bf0e06149c00b8d4f002a) (ReplayFast.packedGroup 6 0x1904867918c8017001c70d8d4f007a028470a8005018602b4035814f1c324a1c00a813723e2389a003c2291c4500060508e15000a030c6a78e25032a000471080df1c32053c008919d000300140618d4f00b6028470a8e25032a000487791090e9a1a04320800b015a003471380071c3a0adc74b90db057201bc27b8069026e12b471440079a9e45fc00580a11c2a38940ca8d4f00b6001406180010e9a19040068e27000e062485b91831c32388c10d80671c3500366a7803f020900060058e250142385400280a7000e01ec03e8001001a387c71580e71c36076c79b8e27020a1904867815721ca3872082c0050186353c0038189002a01ac943810481cf01f471580a11c2a389400280e71c32430c70e82b7025a433c320912720b1039e6a78001014238540a790d08017002c86c4067800a02b403340738262432489d406f814238540ca80051a9e38b494380e31c3238841918e3880cf449c28c8e288017028470a8e25032a00140618d4f1d2e0ac40508e151c4a065400280c3015a353c0a78e19250e037c710800b1c4e4654714839b00e6000400691d71e61002e01f8015073a3cd4320800d219e0822002c06f1c52102c0378e292326430c70e80e7000a38540ca8e250312064470b808100ce414c717800b1c5a167493c8e1f04b647cc0b786490d760a3471182291c3500160058e2d02b601bc71480672326430c70e825b1a9e001c0c48147056205bc32090cf217208241068e1f000a13dc04190df095a03047158e2704f2049c717416f801638b40378e291a9e00548dc40e7801638b40ad806f1c52464c8618e1d04b6353c8f980e71c4e00fc1ce8f35218e01f410740e780de38a419c806f1c520e340ad806f1c52464c8618e1d23e61014715807d072213dc07384411c49005601f839d2235002e005806f1c5207240b78e2b1c5e01bc71483ff0312019c0ec81bd24f2387c2a190c31c3a07540ad919304b6001c2b886950d3a43d438786e3047615bc2cd843b079e0ed42468167002907660b78e2b00fa01bc71483ff02b6019c8c990c31c3a096c8f9818903b21f5c073838e83b301bc71481c989ee3e6a073c15b2326430c70e825b1a9e47cc02d8007031243a486d800505620adc85b80e71c2906f671283ff0312063c70c91b10d26130436784b082df01bc82c415ba3d638bc0378e290253144494940a1800e0624050406f800e0624037809f02de02865c4814080df001c0c480a1056244740e48d4f2326430c70e825b00de38b40de91f303f606240c68e191c4645949c340a1839201bc7168d4f232647cc8618e1d04b606f40058e2f03f60e64713820d0d3a1b8c0ec80a116e238ac1fe8d7302b615048e740a18292001c0c48129014107668618e1d00de38b40de8d4f2326096c106869d0dc607248f9800b1c5e07ec1cc8e2723b2386c5c38e1908021a4c352859b0c1a15ca0e4d0c31c3a01bc71681bd2326096c6a791f3000e06240b7814702820ac40a490f6837b13fc0de416f80de38b40b781bd801638ba0b7c16f09ee353c8c990c31c3a01bc716825b23e6062420f83fb00121f5c70f84bd0802412425892790d9d05be70a91932186387412d8d4f23e6016c0de8e2f09fe0fec0b7883721d2436c3a68005025621ea0dec06f001638b2037c3772326430c70e825b1a9e47cc0c4826900de0e6c1f98e2f037a387c04182790182018c70a81d90f8e01ce02d874d21de3cd432c864122120014039812b041106f68618e1d1a9e464c1348e2f06ee01bc00381bd1c4a09fc0e481d91c2a47540408e170316451470c41d98322063470b81791c3107268618e1d03aa01ec1f98d4f0736464c12d91f300b6001c0c4874d21de1964320910900e608240a4812b014106f68618e1d03aa01ec1f98d4f0736464c12d91f300b6001c0c481bd0e9a43bc320910900e608240a482b7014106f66a7839b2326430c70e825b23e6001c0c481951c2a06f410490cf0c823e3c03941bd832a385415890e6832f0964146415b87ba10ea09fc7430ae504de1cd911a824f10441ce8ee1217a0cbc88d85610c821bc41d94105a3063862073c149027d028e12f90ee812f0fcc1cb917080df38a470e90f30565017e0f182cf043100ae26a84f4801746447108e2300be088c70e82291a9e386c01e825b0156008c70c91f30b4e100c00381890c12025c0738e290146002c27b806f0b2a19042a0869f005608e470a8e1f21aa081403e8e2a81cf144425680b50a7e0d1427a400b84b647cc003818901460e040158e15029e435489d800b0635028e0e7825b23e6001c0c4820b219e190489d8149029e02860a08e14812f001c00791db1c29017e2d38403097a10fa015c15b0281008e07085a7080645f200ad0251c2d003e70c8d4f029e025c04f80a1001e019470e80151c4a12bc15890ca802b025c04f806500233a5c70e400f80220624007827322dd0046003802b003600b40428e2b07ee38a42889346801f38646a78e21001e0fbc0c480c10022387400a80230586017c90585130b2d017e1f781890961008e71283231a9e053c04b80a121ca386c289828b089e44fa00ace191a9e004470e83ef0312003c30e84b10312482c28991a680231dfc44982b104c9003e13e827f1c3a224c7124007831200a4011803100be38541648e29002a385c0818105000e)) (q (ReplayFast.packedGroup 6 0x2448288a89073176484a40638c12018a411c0091f0a14d445447e185f63bac80f47c38ac21642394c55f1ab1029e2638018812b02540364065898e4b22031c76d00c6029c42187c30212002444e88d310b9018e03180650e520b5c17c81ab1072029c3f088428e5306ac0538843001220e4394884a8fc3002490d889c8f87018c0b18e830fc11ca63b685e30bfe1e5435f806505320aa439487c2814f20e405385f500c6019416e829700120b5c17c853b0a6a228441188a30baa4dcc0f688ed045902de263838109ce499c34640a78a6a14ec29e80b7014e0194004884b114622845b8829504592dc60f692690eb21b14466876c963f17543f24b1d98a24aac5094b0f8aaa156c13c8f8c8eef09dc3bb4b0d9b660c92585c6b1049d2c0e1238e5495f701dc03e8e4295eb01e46b84ae9892e101c7644add8ac6321a566c45508d9116622c8457006912ce30f84b2955f0fd42ce842881bf037c14a4a9b886a16ba53ec2431df222ca4fec4bd086d0f2620483c88713020c1c449ef983a31bc1ab8c7a93bf02a405e843e92d7487c839495b83ea4b8208cc119030d25364978933125a24946b28920858f3aa416349459e16187a459c03b019a0544035425980f60964877452781c610fa292c5270a49229e2ea860a8e8b1d1425b4899898e4c6a449c3c123ed21ee1898f1290a311249aa47098e121d62406c41b0b491f661d387d78b0647da1e3c409078d1f1e2ec905a8f5b08bc7f8479d80aa450a3cdcf5f24290bce17d82f28f23099c1318fac8f1327bc4fe477f86023ca23bbc5c90b9e47e20d2c0ff03491d0e1869098827339342f78b8081e704e4079467f831619fa28ec5e50a391ce60d4915a82af099c0ab460f8bce183a380c0c71ed91b861fb93828dbf0f448cf451f81c6147a36ec3f3237d077e0ef8f768d7303147b946b580723ea221ec3fd0879074630681d08d4301dc7204175833e05d234fc5d725e51a7681c8e5e8d370a8c75945f38be61e7234cc5d91c151a561508d30881b19dc8d183e8870715542ad840d07051a062e985d915d9062624d81888cff031c0dc40898492022233cc04f06760f841b842b58b8e0ad2318c631200919d62e285cd047515ce26385728cdf0a0c2b485a08b232b7423a85908cc717549284475955e11d429d8afb0baa2bd454d86370ef214f4585841d2042277a32cc2fb0ca5195631b841d245516e62b292d28b230ccc58645738b2241b22b8c165093911d656e8aaf0ae22c342dc86590ae62c3c24f8ae90892195458185eb070214ec57d85d5098e12044a2847526aa429c53e82970e720b943b082dd0406141a23acaaf160617ac2248571161a04ac23a847b0e6a491c56646558ae214d458645738ae22c3429a8aaf0ae22c342b98655161519665578571161a15cc58585f10be62c3c32acb030702144c29d8afa8ca70a7c845462d8bce0c0489093630c2516e62b88b0d034e18b407f81010b7118b624081408b7315c4586847b159a2b7431685b90bb617ac2e88b0309a62abc57d83570c7f16443cf462d8ae22c3423d8acd15ba11142eb81251b9611d230cc213042e16522e1c30126f112be2b285e5095d16ae2b284ae8b331754263905d263516463f884e68ae714f4586857186662b722b7c3132671154e7ed8e7704923f9a293c5271a4215ac69345278ac6159468e45259a4a34ac2b08d288a4737046f9451f880616aa28ec4cd0ad6141228cc5d50bae309a289c4c70fba3cf434644c18ab6155413c8596895f1ddc2cf44ad8aca049a145c46b0515123e261912a8883014c6df427f84fe38cc71b441f81be072a156c29b055910164e981090fee27c21f7cf6b1e0e053c6e643cd845a0e5613d8218871f1e6c3a7438b8c7635821bbc5d721390d1631d86c286430fcc212431b948e14f4522430f8bb237a2104c1f504110b860fa87510d7e379a164c4c50b724bbc2ab42c38602444215cc12108d635ea009c3f300250ace0c681b8851f131c2f585c2851b0a6c3d6400d87f20032145c053103a0dca13fc0871c663bf41268f0c84eb021c1248ee284df478c1c6426d84f6470a134c0532369099611a8d8884c3151c96782f08477478c1c8421f9d162e0210dd02d15ad0856019823f048a09e4013420f87824732106c045018e194c0b5420b9be213a2104c7510d7e4c8427442058af2187a0fdc8cd212620320f1c36708d907666e285a083ab0214032827d116507260428407252906f67938ecb029a37ea0c4c1a31ba105be0d1902482b7176477a412d87023f5a093c4c71eb504168c282a881cf15842cf40a38abe3cca050c1a90961027e1e0855a80df00d422a8e3a80d317342e282d880cf034c0514011929a25ac183830d12b5003e1ef924f0042229a006c32f2501002e0278ece800f00942cb84090ab500161f092b080034364711800104b608ac7104001800a00048a98001001a001407280071c56002c82c4007814238541fc8006801b003c000809f0142385400280c30156353c0c480e301be1b747168e191c5e00340a78e1d095e3a5c712400f80020ac40078e1d229a028470a80051a9e38b494380e31c321dfc710400f801638a400690771c5900360058e2907ea38bc29291b08017028470a800507e60fec7169287000f003c7174001a1b206240038e1b039e001405580010016) (ReplayFast.packedGroup 6 0x2c862b18d0e940f0a6459049ed93da281a2f1c5df0bc2178c5a54c5186a63202625c0bb1af131260568294988f128406045818626160499c44d386c6134a621c1ff03fa00d2269c4d306d630a2620c13b05ad30fe1b58a16886710cc21680c0987b157c99c41e983d21562618c0a91b3930ae22885d09853115450c4c27a48a1eda60fc31301813056793814f1bf524161998ade8dd30a8c6c7458fa2261ba4890458d8b1e16340604009823600222c3c905182916162c2858701811ec601e87b086a30d448fb41f983f214f460f4571874e15c2612c2350f41307e60f8c551566220e4418b9898474b845cc4c1f83f2174c31b8795215614cc68e4c1b846a1f325c4c2051712212a60cc58309b61f5c2fb8d30982f0d3458f4bcf9f3a187a3f5c7eb1b612f2e11a92089793041c0f18034971b2e645eb82fb16652a9e14d8dec9423284455383d307a239ba553cffd07ae39ca508ce7520120f547ff48ff954e319a390c8ff212907e60fc872108fe28425b8c1f5051928465c68d4f16e22e34508898318962c762ea8daa94231c845c68b7117922f2c14d8a110baa4b846d581f5123d284650881f526e62c7240bc2350ac2362440b8d5897972dc45c685d5155224d40d98e0713a52f262ea895d1b562e425b8cb710e412e36390898117a22aac5b88c470366176484e4b7188f607e2329c2fb0366425c3294acd97322f5c6338b3318de286a004c00915990e26004838888b3002422c494580122512163c009058d03ce00480f2870700241c148e58012239215cc0090571072600481c896170024870400b8012002a551c00922812a0e0048f3680df00240374a1980123a8250bc0092441283e0048fca8aff00242bf41c38012070a506c0091d9d10ae004842a94170024754489b80124c6237ec0090df9200e00492968def002493c46238012188a347c00923f918a6004920a8c07002482940c18012030201ac0090069115600484548a33089c2d744e986b225ea153d28b143507e60fc853d054d12de22285eb098e1a7a23ad09111a10a9e50782a6841f15e41e0820f0fa207a42e2837784ee08121a8c6770a5107e60fc8c2711360a9c3018519185a2f2c505828506a230ac55181f516150d4650583c10fae308c6148aa3098e0a6c0fa823709d2110c3a893610ef20836208902083f32864541889b054e180c28c8b8d1a9e146430182a71506226c5b88b8d091a07e46188377035e283414283cf0f4a182c3c691010d621b143aa8db10abe421c17c8aa503ea3ca444f8255055a03ac1064237898e17ac71841f996e22a0c28c82a71136180c5c68445244a23cc024834d06a207e42af908705f2182c35886370e8e08dc1428db5082241cc1f6808704a2095411a81f508e908de50884b70b3a40ea0fcc34d0a321e3c397878d0eaa1e943b186370ef20f3c24692d31b621044401880120e6285c29a8dd51ece285411b87110d1e1bdc0fc8628971b2f4450982851b6a182c3c784110d621cbc6198a1320da0d3483983ed18a2021c11a825096e3127c3014b1d8a6a312244dc519163a2dc46168c1f212a422444d8c3696e3180c28c849f0c6e1d1c5b88c1506fe30925b8c519163a42548448b711792226c5e64b7195062c74301849f0a32425484486370ef21d1c5c68c17183242745b882f9064637625c6c89b06fe30c25b8d28b212a422444d8a08963b180c28c8c53183618dc3a3849f06fe311a541c2a70c0614645418d3718ce30bc5eb849f189a18dc84a860b0e8e42243588c39096e41b4208834d07da41cc0438c63143608d490c4ab18abe36c2553d2330bc230da541c51915063b4c6174a83989e1464769851918424254844889b18710a9e5c98c43171a146484a875321122a0c29a8b8f172a111485492690bd60a9c97e46038e4214f430147218e42283e6278e131566220e4ad8a1a8e432e647098b928c07180c3908b8d184e2a8c14d8a0b03ea4dcc5b847218c0614643908ab1187a31045e78aa7141e07d46d8878d11aa157c4418c3e95632c7450ccc53143237ac5584d318cee3c1258ec447163a34c46a7c9ff1bd62a42698cde1088e274c14d8535142a4bf42f58a0c963b2f445098aab206a36c414d87a5074e157c880908705f22c747af91a498df0bec9454b0b96164b0a390cb930f1a1d5454189f10a6a07d49348b948c07180c39048838d5e1d5480c84e9045e13142ab4721985e48cc2f08c228c07146439086031a6e318c698888290e721cc2a2460398aa18dc3ca86031865317611a9018989f3e1462a4c438a32313a390c721183b3e146214721888e146460e87211a6e31bc62e4d378a323b4a68ec33318691c8662784470e42347497e85eb187134c655981f51435347614d8ab298df1f5c1d39034989f3b4c5cc4c1d987a307462787d7074e111c81a4c1d9e1e3152585cb0b0eb12e2613b81e9170f2ba47bd484ba39a212c72d4b718a6a30a2482cda7184923b629f87ef9fde136c2c181e10fdd234e26d85830ab922a61b5932908d9228e76f80db052922866178e4518a92276004918690bb356470087789087210c3e4484b89be3d72051c22f0145210e375863b1ab101ce067807283f30d741ad9269215204340fc48239d6205023d1c4cd0f451db6196835a8c7f3f74934406386ae131c31f400990460024451876d00c6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x80216ac2d51b1522f62ea88bc9d37176475a4e97880e03026dfc5f909de36fa4a6c94d123d1f7688c87dc9d2b437c7cd8e5307c93a461a681ed00553a2e266909e9cef13543e84c3f987e285a6dbc4ef142d0d9e1b38efb1b6e3c6a655c5f50b8e39541008f63195510ce21983ec86d30d841b48a0a9a2b159468a4e5f8bae176456442bba202157c15d91a49b17208c83d81408c2707443094d419df6382a07dc0fb1b15020e04f8d4102e6020a6ffc1f51bfd39562fa85cb0b9e3f7a1b3ced7034e0d9a22cd24308a2213c08d845900691fd622287f526fd3926228809f1a82173476b90a505b5391e2f38d6e871f0e3c9bf4e458baa355211bc1f5046d31662228c58984f309c3074d87888a17ac34f4d6183ea3582206c677081a0faa6b8c41d1ad5319e5d18b249307260c6818d7118cd027e3e8809f1a8230c40d18388991f323c6924a658bf22e2245ec8bd20be1f942c881f514c90d9e2288d8680af0d9c02b4d2d8baa43e2028c05104012cc61dd81e8886b10d459842098ea20824696889e9c87091c178406981b6228c8f280689c830c542194c41862a31022e3c02f0542084474a43778b8e172c1bb479981221e626dacdb507c9041e27085cd0b9602440bf8185020e0852469c8d30aa90efe1df80348b0b44a435a40d788a20f044278d4102e622743e88617161d033e06b80cf1bf510f621e855b1be2155411e84030b0a165a1bbc3771cb538fe224878496f7131c47d48738abe21ca39fc73f16f5387e2af91f6940f0a6c5034c1f8626084c99c82730459160e2518e1f2672128460f43518bf2160c10b83509c7712348224d1d845e3a324c6c4c71a3926262638e3e930326344cb8353130113a64c484e898433af461043478b960d1a5e4c44b179138e62ea90268573046c15c40f580ba03d211bc5d5046d2bd60c88af49c6f179c8964e33a63a4dfc68f4e318eca151a717cdc307323e92716c2a5119136fe1b58363141636fa715d2ff07b2157c7964e29888a18ca713cae90aa9389605f90b2942f172c50b846c9013202489882d69c4740cc8e34c2d995a32341c08c2c94430e9c7114a0994420e045044e238abe48ba710c315183d15662ac8e1f8b1616240604e1da5563f5484f4cd599aa2d442f58b7499ab17b42f78cd49a8f0a146a34e1b8af247342aa85c506ed38668a486589c2f11ec1b94caf8ac2427a22cc459077a12740b8817b0a420fa2647ceed18d531be2bc92c5086631ba54dc29315350dde6d683771c0d22866478caf070230ba1aac355114138562ea91569c1708441098dca9c0f470c10240b18162344a26fc5cb09be0dc42364d37a3ca421a1cac219072a34da6f4c2fb13f51dbe3b786c89bcf29b445e8a609b5b197c85d861e93170c5c5e744d989b23a446d6814d1de125fe4c5897e826f00f409b470da2721c326dfc4670ba136de1098ef6842b227410a803485b317e4189821305b12f963ad87a491a7103c26045298aca356213bc5f70b06136c6db8be5094614a418b867704ee234a5f2c1e11fdd2e262bc8b8896cf10bc9754b2996ce2f945944c5198a22bea6c9c5d71b61244648886e69ae717547234d57a572368265bc0e3196d320e05f821895bb2b74641427f84fe05346ab435189b60d424becdb113d513a64be84e91301020e2708082996f3b7c14a40b1977208d45304083913a02c40418d92989b36bc6f38f7e90ab02fc42a47cf9d121a923e2ccb51ae62e823d4c7a90f8a1f3a5dac4df042b08546264b67976a2ffc17d8b66974702ac05685968163009444e854f016236fa592c27305291ea665d87a9196d0d561aa8de9194d2c665d18b2506020c1c58c4df18ab636742aa4de986a60d5c63f435586aa0d5c638498398f2260a5c2cf851709379e1cc8f809bb314f42444c49817e31226e8c0bb01520a52331c2850cc5372e11f8da69b93159485a4dc59c9a43ea6dfc4df1b2641842cb4c4d877e156a590c56116410f9e03f8085014a02cc1f34c2189aa0e0a4dac03106e5260e6338c21083631324bfc98312f6106c4bf498b9b7e26d420c898a9b8319dc949922e9b6736cc6e647cb829a3c8a0b4c7cb02d136fe20b841d132136d633b86309b673eec1cd8fbe9b4f001c2ab45118cee14449174d9d84f208fa6c9c5570ab2021444e4d8f80a60dca6b2cf991cb2092c7d645159fc63f841cc8de484df1454137491d807600e400047cb83761f2a318c6311aca24746fd4543a01640242a18fd89b130d9421b4d7b846a427a6bcc53b03f11f2e3e58c689ae708d451c4d71882e32126b2d377072e37d26b0c3571b921e7a632c3570b7b175c3c688f30eaa16f4273416982d23192439c7510eca21cc98e4c5788a2315c19d849c9a9f09ec69bc27d0c3d34c618687809a3b112447d412f860a04bc15f4c6f91ca16ba62bc4511d75242e0f6810912152abe7688e82942f048408d8a169447107451146338bb218ca09cc0d7155d026e2f08138811303140444099813602621a3c407068d004e066801281bf09c406f4afb83f2315a229c07915f5069616681a48897114c71d42b988d20ae207ac0f5089519ce2ea9094851f17541474275850209d204cc0990ce531560698fae91f7176447d47a38bd61e8a4c4c35706aa26225a5c4030875015e048805687cf10fc1f342f7850a448214fc29f05ed) (ReplayFast.packedGroup 6 0x19040ef8fb901c63ec412f8dcd00b6037472c803900ee03847b580c30d121d340c68f0701160f547de849b02e91a2605480ab014a0fec1fc8fbb1f7a4cb424d842b20cd077e8d18fbb07f6038c7d8825f1b9a016c06e8e59007201dc0708f6b018602a40ef86890c8a44dc459814907de146e87e8ea683bf03847b580e30152063c0c5818d1f6e3d04783851b24b612648d981df04591e662f891c30c3d1e0e1e088d28757093c1d586ac8e532c9469b471d8bea3a12259c19d03950e2637b838909651c6e2668cae8e173e1430746a79f0a303c5bc82fb1781183e5de8b070c1e343472e92e08c1f14e43078d2514d22c1c2ec8c0b1a424a2c31b82f905f61de45ba87292671183e58386a70c1e444a353cc0b06021a9c8d2910124c51a9e353824714d11a9e60583011ab9183e3e38b0683a3074485a45ff819a43322dfc02504fa113c6d3459789e60db22bbc49b1eb9048e23581228abb175472f45539532250c0d98af28a33119c1b945159bfa13fc1108dcc89db123425444df806a282c72b44598bc2101222ac42d11fd10f6402906a885b10146bc8c69085a44443db853b1c02314a216cb971af231a41808bd4880b1014552441f846a3bbc8354405880a30d420f8f0f1871107e20f853b1865107e2028c3509ca07e461d8da3171e2f34216841f186d10b618085d91b91107e27281f918762e3c5e688890a7a30e2202c535187214bc0fc8c3b221e1e549568aa4843f0e6c10f44038baa1764555427f8942128c43d80c084b717fc887825a84f331ac5eb83011731096e2ef8c5e843f2474036420980c201f41fb90ee82e3096c41e404da4be089c2d7804d02e203ec81e404d82e23b540ed853901ae01540268799085a4c5c11f80bb095505c60ed823f04f212f428c40d783b60802041c9eb01ae2d941e0808316fa15dc5ba853916da131c1a58e011c2a1d1c1a6896a81af0f040418b7d0aee2dd47d58b5119aa27ac1a6820914fe2d0c59184450a722db416a84c70c661d3a041c21f080a020c1a68b6d0baa0f043eb87e516e9020e2028b6d0782215c4f5834b164629fc14d80830fae035c5ba8cd516a22d0c2228d2c8107166c20f83c116ca4c5c047809120e6215c5c0827f080605c404184db0879107e2028b6d078227ac1a59073082208245a88b4316660d5c27687570ea21c2c3bc90170b3e387c5ba4405965e29fc2ec8e770abe25f2201c45116862d443078c270f7a0d343a5896a859316fc68e82c8843f29fc2ec8b81043e37121afd0810f050d2e0fa8a7e864310bc43985ae85ab07d48e442ad83da4b8214ac6370f1e1de438e8e2a84ff157c2b1856516f2224c5ba42178bb21c6a104c21708fa08244ab84b507da27ac53f834d06ca09fc3e98b6c8413085c4ab8209098611ac0c382eb155d08264f5895709860a5453f8b23021210bc5be841110ae08245b68a17247207b415686c30c760b52104c42f16fa255c20884c3052a11a453f82090ef20b568108b2e852b11b41758db91d05085e10b847d12ad085e0a482eb042d09fe0a482eb04fe085e0a48d75042d09fe53f8b65021227ac13f81871646130c1f6834d06ca2dc45b6427f82920bac0848ed102f23a0a10bc18503063a0a108c0ab01520c5a0d0c3f107a21ed20b4c397064104f601f806d0d1603347b84121803a26d2083ce8922f503ee05591c481bf09c48434073803a0a8c8da4069930e27141c089a6801b003429a8488801b01cc03484890bf2171c006853d1caa46c407d848505160c54090811b21fa00d478d834b080e07e4318852700a208b2037c51f141d01a6039800d09123954242846d01f60c4c18a91b10bf2171c0fc80691d02050429e84371b6632ac21b82b1045a107c741904b12fe0a546fd8fa71fb2030c850406981f6395429e85f90b8e112c0f1806f1956282c754822d05ba01a406f8ed7030d03ee2fc880880e7003424484850a7a32ac1168dd1224603ea006cdd90019015e6d78e231c950036242821704260844110821d0a7e05a40fc91b1001a10dc3188e810516204489880571d1208fc82784a70d1e01cc0de827f020e105c20c8a56820f288c5144073886e25fc6fd8fe51cea09d404e4057886e204415888c71d0625fc6fd8fe51f4e3c9c074818d00e500368d881f90bea0f3c02b8455047e041c23686310a2a046c4ef8215006a0b5487f8bcf189a0b2c06988c90a36127430e817b2622097c0d0800d027a3b6c0a783991e4506867178fa2801b097c0068fd1027b357c6ee86a71bf1003632086430de2193c8bb8e731cde0034731410780ae11542fa835f051600d450584030ba2035c09e810717920b6c0d081790a360fa40728e96827b0b4409e8e0c88072f3c2718fea82d305a422884a880af048402b43678806165a0b4c217043a08841098211047e116421b8367004a12a48d884df051618c42028169030a154a26fd1b1004a11b462b817902fe061c4278ed71d050d9e10b84df06ce382a26fc21709be048408d889d1c15137e1098211047e085c2368e81129a20c4958800b009e2e8c26f855c9063085c10981871dae20c46a0494d9d12066c8a2859726763bec2ae484f886e25fc4a68fe504ea39d222cc211042e14fc2fa884f1c923aa401a835f08b212a2754c2a320fd392610b853f0bea39242544ea1a01a24c26c5c02f003a)) (q (ReplayFast.packedGroup 6 0xdb4195833b1f7a01f41fb81031f7e36cc009847108de14dc2c384650e4e1cf42cb86071f32477c01e8f91052e1904321869f0df21bc40e987750c4a13340788493076d040e29b84368127181c27780f88097024c1e7804a8127040c7df846b1f721ce422e800b1b9a00fc34586430dea1db41ad8fbb065e038a025c46b1f72040c7df845d0016012c7dd86771b9a3ef41ce803f0d160f441978092809711ac7dc81031f7e0e5c08f804a81274dc4321404b8016001c4bd83d71cb2012c0494103800e3a941e7845d08d604e40c08fb91b9a001c7b58103261e0ffc21f84890a623e6a09cc46b1f72373422e800702ba3dac081930f07fe04de7478f9a8207033401f800b00da190c37a876d06b63eec195901c809b09241268fad009a3e62005c00b1f7e040c7b58149002b130c24484c30a7a041a005c00b0206060c7b5400b80163c1c0818f6b1b9a05340c08ea68017002c00a8fb902063dac0a48137097e122209bc199028200c400e81450c0e1a6c31c84ef1c2d039607b8122801700547dc822d09e601546e6800b1cb204dc1e783d301ca0dc209bc0392236190c32780cb0115002e20881031ed637346d9822d06721e74233846b1d4e0534783800b026d005672c8dcd002a190c3278634826f142c1c8410383560fea071c6771f79002e07f9144800f040c7a0800b1f72001c09c8f6b01b2146c0718fbf018637340b6813d007e164c32086471e3a39648bc868701b606e47d884b50646419c7db848d034a05ac0788f068207002c7dc800702723dac06c85c90b9e146c0718fbf018602ac6e6816d00b604f42c986451cb2036c0ef808f1f623e349968fad1f7a0fc412c400b80163732072c33b1f7903660c7818d1f6e0694783400b82723dac1378f07031a05b402d800701c63efc06191a91f760fcc07280db1f62036432282591f5a079c09b807d00f23ef47a08103001504de00381391ed646a47dd80e501b63ec402d826f1e0e06340718fbf07e6030c0b680d90c8a09647d681e7026e412c7db413782723dac8d48fbb01ca036c7d880e31f7e0fcc0b6805b18aa190409b426f82da016c09c8f6b000e146c0718fbf018602a40d280ff028e3edc150826f1d4e00ec8d4806d1f7619041f980e501b6002c7d88fbd00fa3152137c00701fe07760aa913082db04e400385cd0b9202a40a4882307dd04e600385cd0b9202a46e6816d1f7204e40a488231e0e053425f8ea708d6121209cc0a5015a02ac4018fb101521a3c72c8dcd0a3604e4265416d815202ac056868f1cb2373405288031f62001c0b6824d04923e647d681dd047d05b60718fbf07ae122a09cc0070b92173c05582491f1a3eb209bcdcd01b3146c89e400781b239640718fbf04de3eec28d80ad015602946e680e51ed6200c003813702da04e47dc416d81c63efc1f9851b01860cb435a80390c86192c37a872506ba38f421141379f623e6409b9129011904e627981f90d49001e06c8dcd1cb2146c3bb83cf01b239640718fbf07a63ef41eb8fb91ed2029405680ab04de3eec0728f6b10063ec428d8723000e106c35292b508a9001e1e780d91cb2038c7df83d31f7a2ba41378fbb07e6146c06180ab085204e42cd8fc1264e0f2428485d10c2e001a072ce591b9a00e40718fbf07e6146c06181ab0d1203941fd86510cf61a1439182810d72190427b8fb902da108c33f83cf07a606de7a08f8b1f7905b603b80e31f7e0fcc03080c31a8612d4833848d0b0a0f4c7de849b1e82062c0db816d0e9a0bf481d45858186022a27bc6b90c861bd432086f900720f5c36e8d330e561db206cc51b01b237347b583fb227a038c7df826f1f7603641fd81df1f720fcc28d80c30c82192432586bb0e4a13dc21484b501b23dac06d8fb101c63efc1f980610a36030c22a85851f6e16547e0865d1f7a14e433c465d84be01848ff81af0cb9165630e8c3089ef1be413780d907f6077c7dc8f6b01b63ec46e680e31f7e3eec1f980610a36166c2ce8fc10b0a3edc8d384f70a124544233924d1f791616191888518a9077e06c8f6b01b63ec46e680e31f7e3eec1f980610a36030c05680ab007e47d403684f70c82192c32286f10e4a077c2cd859d1f82469c2ca8fb70a82063c8ae86df1f5a15447de41df81c63efc06c8f6b01b63ec41f980610a36030c7b284291f7a12d40c48f4100f2062c62a806704b23edc7e081df1f590fee7b583fb1b9909be056826f2361035e02a80d68917146c2c2848a87930f3c1eb83c906763ee2344c1ab0a3602a432286888f6b123499d41379b9a04dc7cc47778c8a1ad228dc51b015a1ddc8ca8fb88eef038c7df8739873a373228dc0e31b65077e2a88777220e14249a040e381ba39646e681df01c6471a06bc4f301ad05d606b8fac81c705d47e080e11ed6038c0c7851a81c7191c34381df02ea3f040708f6b01c63ec4061873922d23eda28dc7391f6d077e6e680e11ed602a428d41759b9a037472c803901c23dac06181df0f6a4c3c0ba806d07f705241f78151226a3a9a0bac7b51f760fec0718fb104be373402d80dd1cb201dc0708f6b018619040ba874d03163d023dac1df1f72038c7d8825f1b9a016c06e8e59007203847b587b50cee3ef41fc83d51d463d040ba91c68f6b038405680a9029246f41f746898d72146e0a483ef02a2146a0bac6430c9e) (ReplayFast.packedGroup 6 0x3edc07e925b0c060b4c7e0913909f200d40e6862101da03bc8a7844c813f01fc00e8fbd07ee0cc437c838700c201f4003874d04ae027c0608fb1081e3f042b4816d0849025e00e8fbd00963eec19883f71f7202d41c380f101e6025c06680d31f62147c28a4097803a3ef40258fbb07ee0cc47dc80f1012e190c0098ea70092002c0368dcc81e700747de804b1f760fdc1988fb901e2025c32181ab001604f46e640f19f7200747de800b096a12f47df80891b9902d600e8fbd00963eec19883f70df643b43918097096a12f47df80d507a2108a04bc6f50e1e004c7538049003a3ef4003809d1f7e100421c83cf012e0ec204ec6f50e1e0f4405c809786ba123427281f90951012e0038013012e46a4205838d0686012c8d8853508160e341a18013235211b42414097881612f409b401d8cee007472c80131d4e010404e8fb90092002c07b83cf1b9a4c3c09c401d81e6004c753801d1ed605fc7a0818b01d601e420380b507be3efc1e7809d1f72021400580071a86025c12b80c103523edc13587911f82154432f4097872e0fcc196806101aa01243a690ef0c4e199437990ed022a0d7404b81f10e4102d620380f31b9a03dc7df83f3013a3ee41968061016a00747b580d500263a9c02483a70016350c34591f50c821be48bc86dd0bd603c425a81891e8201e4075818b0a5605ac83c86212036112414d84d1210503c600580f71f7e02747dc868b0c8e1a1c1f98061003a3dac06a8085000e03c4060825702063d0424d8577006205ba081c079031617fa05ac09d1f720e5c079401d8206396400e83fd07be123a00ecfbf01e6002c04e8fb91b9a1a2c32587250c821be432280d100b6040c72c8007012e054c783914502b202d40cc8145003a3d0403c816903263edc20381c906261a920b4c3f3013a3ee4042800721de095c06084091f8215a412f81691f6205b61e7929e82a70fcc005809d1f723734345864501a2016c00384bf031207247a0825700f206448774103813a040c33b930e8207004c04e8ea71b9a3ee4024800b02720f3c0b640f38cee3eea04ec09d1cb2060402040b581fa451204ec0070009012e23680b4808b0314430404180963ec46e681a5008201540098ea7008a03ac7a080e91e0e002c279809d099609240ba409d80aa02046d983390f3a0e4476b925b08ce03ca025c227008301046e6800b013901060d08dcd00263a9c02280e91e0e03ac7a0819f1f7e032c02080870016001c6b286fd00d6190c3279283080e3ef2022cfbf0196004c7538041001637340228fbd24fa4a0a022cdcd034a054c7df80cb00263a9c0208087001619dc7dd8db3043e04e4320864322f2431408b81031ed606dc009800b0196021c33b8fbb043e192c39283f30676021425f804b03120112081cfbf00263a9c0d2834d020612d40c4890304863d020dbc41b08a906967df800b1f72164c6e64045891a01147a041538b363efc06580131d4e01040058dcd0b263ee40a986b90272190432583cf07a645e43928fbd010a19dc7dd83f3085212d40c48f891e82123412180451ed5054e7df800b1b9a164c0a98fb8834337347cc800b1cc23ec20c0c3dd01ed01160098ea701d6190432191790c9e01140b5416d9b9a002c7dc85931f7e0ff42474045800e064c7db84071136188c022415d800e072a07bc3fd000e1a42071cd331cb102d67df80e3067219dc7de80f71b9a03440098ea7007612d400580b5209a452c39140b581c63efc19c86771f7a03dc05a8fc11ca60e3425080bd000e0574206836d18423e142968adc82bb0ce4027833481ef0f3c1e9836f009e3962078c00b034e067478382b31ed5038e7dc84b51f7e002c6e680e301131a2c8a381a08097101c7ae933d079e396406584228027012c00980f6808b3eb40448fb0802703c47b58dcd008a3ee400984b5001619fc34286450d72054c25e801282a746a46d940f1802605dc0e08f4101e2130c6e680c500b601dc7df815d02a60fcc1f880e31f7505767df8dcd018a002c326864125061ae47de86771b65054e0c8800b0cda45e43a6909b24fe095c18582b1062e3eda07bc17d1e8101367e0825f1f61011602280c51b99011600980f71e0e01141a684b50016001c6e685931f7e130c7b5818d05661b0434286830c8a193c35c808b261e0f3c1ff843b0c5601347d840f781ee077209cc6b9018a4742081c0d5001600e435c86430c8e193c343808b250619fc1e781b681e3054c783409f800e019c12e8fc10c063eda025c1851cb1004e02580131ed6057424240139b9a004c7dc800b013e3efc0c285931cb1027e6e680cd030a004c7dc8dcd007e03c400580071cb2040c04586510c8a1ae4987809f0a62466c86f83ea8207001c1e783d51b7a03ec5858fbc81e3012c241409f80263ee40038739261e410c7df40138096004c00384830a7a4122009c013079e012c242815d1ed60554783818d1b9a033424191a91f763efc6d983f301e2363c0fc833d067e0cec8478fbd091a127404f86e103461bc4258871f081e10947e0886b037503c67dd8fbf07e60334241800b0a6e10b4279852d1f323e4432086430c8a1be4378864f01e23ef492687011cb103c619882091ef20ecc12b85690a823e747e040139b9a012c242815d1ed603340aa8f07090646a47dd806100a60d34084800b166a))) (q (q (ReplayFast.packedGroup 6 0x8a401541df88a2490c33c849c83bb15fc060861f04e216ba06fc27301bd074e793810720ad073626a852d0f05072e0e981b70396257c84a9089037625843cf81cc8397072c07b847b0375074e2ec806c839706ec0e581cd8a7625920e5c1cb12ce175432a81b6839714f40dd41c991aa01b20ddc9690666258209fc13f0f0106e649281b708f6248c0dc87570e5e1e7a0dcc35726fe14d449641b7836e06e422a41b7837606da0e0c53b02a506ee4b6891f050a01b46bc895d130e247c4b6858f03ea05720dcc53d036f261422c9232834b18dc3db84b8834323d416a419f867a1462069c5df01a506462f18cd483172414588412f8bde04ba0c0cf33045e40620bac301059105b6745860e82bb05740a9416b97ae0a1450d415d8a7617640ae852f0f4e096a0aec53908aa17645eb8279054d054e627853d17a2100c57d845517260c049458a12827f131c2b287b70f721eec3a8875f0c764dfc34683970b3d04f62f6856502a504e6554816b027e2bcc56b813d15ee11fc0ae813882d704f457b8833026e04f457b813f23622bcc56b838100da29e46ba816982561824791415d80c600720a9c3071c9d04fe09e853515ed028e80c80a31ab104f691985e115ad04e629d8af0826f14ec099c2e5001901260fa84c9053608d488987af1c6a1b0c35e80490d5e1da4880834f049e151c2a591a501920f5413583f90326435a08ec23520d6107c15d86bc822b306c7ea8ed88207267448189ac81fb0b8c24440f781ee2ecc4528a8681ef14ec5d780f71c262eca07bc53517222ebc07b82e510de03f423f800c81fb2ec400e8063174903de29a80fd150e182407b40fd8a762ebc5c88bb1150e2c6c07e835708fe007207ed37f0eb21b1446889f681ef258c07e8ba5163605240958d75020603dc8434103974a2c6c09581491aea2ca478f40fd9cfe258c58d8ba502560be484586cd0e7603f207bcb91025203dc79140fd96362e942f78479172203de1c08535176103be6958301182103b64f58de91409039608e815509bd027e3e18b10812b027c4f540719c060b0a036c06d012a2502036c0e50a762522030c06d00c2252c49a8071128e03b449f841d1ad624ea076c06d08f624d44a5893901de24dc07b894106b201c44a38419095a03b207bc53b129648d44a440ef9f66252c49d85e701de18044a440ef926a03dc077894081ef24d4296894301fa182407b40fd927601c44a3894b127a1f7474c40f7926a24ec03891b101ee13543c140f792860e044a58071128e1594012900681e71e7c3f8889881e318247c0409581ca02544a440ef98ca24e2076c94301ca14d44a44095926a018404a85d501da195449f40ed9276018c23d893881cb17f403640e38532361a06ccf950646403a06bc4a30b0218a2069c5e50bd6336a062c4d709e902e64fd8a750602281205ac15501c9027e1a58b6c813b1e4c84f408381062d7204bc431215d025629e8946811316042d78e41267101c629e89491c2614e44a0406d92760ccc4a440618a6a250a026c5cb09e211b2025c03300420802020cf191bf9008e3be8374803b28c45ee8b9d004622fc4618041193a0a1400e8c9f0ba648cc4569235082636c492885df0f920bf41fa8f171f41007656392e103ea0072020c53d193e2b1c47b85391935008e64480230666327a011cac711aa007629d8c9a80270c042b185e71ad1002e32c92c11059001e0058fbf0046012c1c68343072601840208f6b0026001c261843f08da0132005c01d1f7a01847dc832f00263a9c6e6803b00160e7434580890c8612d404e406180460ce41c6804b8816008e0208f6b004606640ac84bf008205747b540239e0e3eec00e8fbd00263a9c0058dcd0076008c02580950709012e01180711b9a3c1c00e8fbd1f760fdc6d980411ed6002c00380970d260f8c0258e59018a2d640bc8f40804701c46e68061003a3ef47dd83f700823dac0ce84bf00da36cc1c0869320a214842cd848d0c1a008c02586e11f8204fc38a406d80823dac25f819d00263a9c01d801d1f7a3eec19883f70016027c7df80d100da190432586f90de21c947bc86e1076602d4212409f9f7601047b5801d1f7a002c828809f091a0f8c3708e590e22191435c407180263a9c6e6803b00c200747de8fbb00823dac0058fb9261e12fc05c8fbf20a2123437087110c8a01c205cc0411ed6067400e8fbd07ee002c34580d10c82192c8fa86f10e4a1b7c05c8f65016b15842468dbb1f81025637f870320ca192c04a813280c301847df83cf013f01047b58007012f130c7524061879e00747de800707a60f4472c92b11f7101362988482809716b42d3804c8083012c0208db30082012c9878401097a001c21c843f079e00747de804b1f760cc41fb80131d4e0f8c72c8d330c9a1bc41d9801d0b5a169c0d080d7261901060098ea70016001c04b8dcd0076033403686430c9e010420084bd08720f3c1f180e28083002c0098ea71b9a00ec066806d0c961c9432091790cda191404b801d1f7a012c7dd83f700c201f47df80411cb2013c05a8f0701d20634098874d013e068c0d48f411f6e0c2c83c40b5812e010472c804f00fe3efc202804b1f7600747de83f70662002c0098ea71b9a00ec066806d0c821be41c385eb0c961c94322806100fa001c6a181a7013e062c06c818f1e82) (ReplayFast.packedGroup 6 0x94c64a41d583a606ec0ea425398ca07220eac13703aa094c4ec8285026e07241ab8e0f26fe079a129c1c9026e07541ab825304da1d5c397906d147909b60e4835726fe14d4527425383920d5c788813683ab2b141298a2e83a706ec5f981d3158a28bc29a89891925074e0e481d304da075429a8ae700c62b520eac1c903aa3842136c26d039107560e481f50a6a293c0318a3c83a707246eb81d3090207546b08a4a84db14d44cf8063135107560e48dd7090232fa0e9c1c9158a375c24081388377074c0dd847f03aa249a129c28505c221743738b0c83ab07d42ea85350e4226a20e9c1d508f6074a0f3c53515cd074e09c81c90baa19520ddc14903920754304847b04a609b46ba85352362074c0dd8be7164e34bc5f841d3997e2d546978cdc837707540e4860908f6094c13681491aea14d48d8841d036606ec0e9828504e2079c51e4271a00a09be0838f8084db0524272800c84a705240e480a50166221c47084b3087e06cc43341e782560e045ab41d589ca238c23d847f026611fc4d58cc108f62d6c66f8ba90ca62fca082c1052031072609b8d79183904de09b8c44837710741d141379f0a33cc0e48f8519e614d46768f8519e604dc23f8cc500c6326209bc1371f0a33ca09bc137193206ec0e4c53b19d504de474847b026e11ec6718bf7135e33145af8653175906ee5778c4506ae417c0fa8a54836f3b8c13a824b1f3d012600780488207099403e40f78536176484a907d115e026620d802b069a442c51092d280f725dc07b89cb00f602644e381c9126103de04c89c700da03dc4988ea1050a0eac0dd40f7926202644e3806d0bb214bc6ab860e813306ec03680f709aa02644c9806d0bb209bc0f6802b069a06dc14a81d48133072c03680f70396026403681e725c207b4015834d0205079e26a806d055a48e20eac5391395026604c89cf093e12220e6c5d9206102660dd806d0132272c29c80f79d424b8204cc93100da0a14890858f0dca3a848118e7d00fb14bc307407b8a7226fa03bc5d70c15003e007807680f30b7413d82da801f1e5c3d5800e80ef18140074075a03611242f583811aa5003e15381cd001e01d4172807900fa01dc739817f1ea9003e03a800f00f201f403b8319013201ec4408847060e03da03dc00f00ea026418c807900fa01dc03d885905f603de7ac817f1cf501ee007807501320c6403e83011a9601e403d9260813301e442d80f7112d01d603c826d00ea026442d80f79092443488f8742813309b403a8099001e0c6402c807903aa03dc42383071f2e3d440d982e90fb5075603c807b24823a7c36c85e50f7e20dc29881d4813301e403d82530ff901d6007809900ea09ca04cc85b0542208203ac00f00ea09b404c81e1001e016403c82710dce1edc29e81d510ee0a141928d9905f21f6c173871d1e9e079c76e41d586020b0c0ea427180f201dc03d86ab0da64864920853d10ed09b600788971036220403b807b0a7a246c90c86a922020e944224099801e016403c807b0132225c44082710632216417d8f468133003c02c807900f60264136885b00f201ec18c8849061a3d1a04cc00f00b201e403d809904e20c6442383071e8d026603c807b1d3e0c042f285e90bce3d1c18c81a9063a09ec7a28f3f058a0264773427380f201ec3ff87fd10363a7c2f3880a83ab01e403d82f50dae1abc03b921911ad01d60ea853711de175403a41d580f201dc03d888b120203dc40788f92482485c90c407580f201ec445890124c203da007c2b70566101c2f8807900f60aec00790871e8e0754136807483ab01ec03c8f470d4208142a6818311463ce47a1832310b6485441040759c5a157c03c807b1a7e1a8403a82a5094e366c0c1808f1e7203042c681d504e620dc86f8f3f1e863d2419184fd213e2232152cdcf054a4152138c07b00f209b61728f44801f01e403d82b705660aec35082c9001e3d2c30e8f4d03520be469f84070be201d4255826d0692023c06081dd04e20c4c7a1859d1026243c41d8a07255621da136c34700f201ec2e8826d05823d12136c07b00f23d34152826d1e7e17cc41b90df09fe3d22164c2b3056e0aec30e807b00f23d342ab807900f6136c41b90df1e9213fc79f82231e890aee20385f11b5a154484381a91fd23dea15bc18905670acc0bf807d00f218247aa42b38be201f403b807b1cca114c6d682b3210e04d42138b0e856701dc03e807b1cca114c93682e51ce50a362eb919684a71fec2f48e9e839b120423d81cd051a20a20e6c07900fa01ec0e68821104a20ac3fc881f04a620ec29c883506ae117c417849f108a179c74f42538bae0dea0e6c07d00ee01ec15b8111244e0acc43687fd10d2217c42d849f04a61114440853910ee48646d286a910c61d8c0e6923110e90ade03b807b0fbe1f543ed83a50dae1abc1a792190fda14e43f9428d80f201ec40388650f5e07d4146425380ee01ec088825310e20ace91b83a4854f20fc43e82a180f201ec90a428d8a762312140c0bf166102461f283ed01220a020aec15d15650a0604283be84f3155c1e3855a84df4b8403642679fc63fd41918f808137393404d8cda84bb0a340e5425b815644ca12ccba31695095e1c883930066320a124c7d31a1502de1ab80b682af099c0ca82b70d2e055a10fc6231289082611586308403)) (q (ReplayFast.packedGroup 6 0x15ac2b08d1882d334245908d0a82a73454688407d838a054c5e98153172a285403e81c102e201f40b481f50b1e14f4142845482e301f40a9853b0a6a07e462f416982a60714556415382d2054c15082f502e2262450e417182a60c3440082e70baa01f431b878d0ef21edc0d2853d08aa09d42b285a10f0219bc1448171061242fc15241a58baa0692186c15313120bd617382a1156a274c700877900fa14f4294845485cf27fc0b4815313122a4216ecddf20750a866bc807c84eb144c1f9936e83ff0a1478141fd8aca21720e2c53500f905ae222869882d314ec03e415d8cee0e0c26d867480fb3e1403e8ab2812317640d2407d80fa220c0a9407d9436024422a8c2303da05745eb807d18c6040c5cc415d9732057463581f90a5e183c0b58c6325c207b40b44009a4720d940ff81fd0012310a0b5ca1b0bb2024422a82350e3505a60ae8c6b02d22e342fc81f911561354015923906d230bc2e8844305e905a604884551436356c5eb415d81222f5c22a860d143605ac2c781f502b9040e2ec878d0ed2040a048ca1b156614e40a981f5184501ce0398f85194e071429e8ca480e73e1465384810a6a14f46528ca11f0a329c2cd81f902d20b9464591b1070201cc636841913fa4012039cf85194e07e4645838105ca010c2e382c1093e166c25e807302de2e7c5198285102e3f8c651872901b602440e3828b030d01ce0fc804300e618c20b4cb3b03f2265c6508f85194e322c8d88d75070205a20e2c01d03f2157432a40f381e600747c28cb5038a14f465941c58baa139432a81f881e7139463281f881c7162459840a78946127c02184d51d7a160c0e3808f012e0da424382e70e19027e2c084a3093e31bc21a406389a2133c28082a08087029c04f83230be21e4c18e85f10bee183c0218aff15c2018c55940438be214e454f92b90316278c559878d00861abc16e40a7863a185c053809f0a7217c40718cd9148e09d45f540e3814e027c91783a70b8a155c11783130a7217c42fb860f0646127c3c985f901c62d746788a5317ea41bc5d540e3a3ba1d0439b937d1599029e04f83130b8a411c2bc8555014e10bc1dd857b094631ba053c5f10626127c2fb809f208e17142bc855521be17e472d844f014e3adc307832303f20d541b683811f8641b480984fb0e4e23ec07180f3166d029e2f88313093e3adc2fb860f0bf2176c5a880a719a1038e5b680e319a1027e2f885f70bf20c4c191849f1f0a3adc04f81c50c1e0c5c3c985db0c1a07e418683571c720a6439f8c5916a10c365b68cd105324d520e2cf8515c20c3457f41258d7a233204fc5390be217dc307809f1a4e13342f883130a72127c66c818b064617dc3078eb70bf22df447d872726a201ec3c9878b0e760a642ed85c508aa0e046c390a908ee0d34084812509ea07146c2409f8be2027c18c89e3062617c424f8eb70bee183c2fc89eb099a1e4c2ed82990f0e1d7452387a314350c662f88a6c813f17c42fb860f0a721e4c18c809f1b622a7a18cc3130be217dc30787930bf2183418c873f0ac236c4597431985320c4c24f85f11d6e17dc3078793063217c42fb860f0f2617e41978561181e1a9c945432f862617dc14c849f0be23adc30787930bb60cbc1c08db10f0a1334607432f85324c146314323864614e42f8831d197228e42fc8b430f260b141428fed17410cb60a6847686470c4c24f85f10f2617e42fb85db241e183c75b8ad116861f9c653431d8be21e4c9064319a60a335a18bc4c7099a344a189c5f109050c362c88c5915650bd697087e911e5020e0418b7885d32ee40fa8a8e836f3b8c0db8b031ccd0b9e08c92771d0d0946207861e814723348898b1680fb00ac142859b00fa028c6d892510abe48bc297860f0aca31ac17a898281471764559407d80560d3402182e700fa16dc2ec8abf083240843bc86d30e320f641d391af045e3a34547407d80860b9c6d8856500f9010e015834d050a135417483cf24721e4c6d886370f1a49442af87790d5e0fd479987d1014608bc12880430f261e3435782850abe3ccc1178251245e0e9c84a90891d6e0c34836827515c10c363c987a50e7a18dc37388cb192e4a2c3e4849504d63a8a174c02b050a0ba46d892510abe31e491782f5893e3e22174c02b069a13542d885b30bb22afc20c90210ef21dec38c875f07b20e9c3eb85550c1e157c281838115c10b9e14282e7190e39e42ec8b1485cf00ac1a684d5247232f42eb8db10abe1f444818cf285bb07b405142db8bd638a216ac5ad0b4e0222169c2e508f60032164cadb14860b246f58ccc859314ec56d88a50c1d0b1616282c1858214d45f042c1858a0b045498b8305360b220b8c5e50aca131c3aa876124d205c428242c9a02a2802162cf8517c50476024811c858314ec5ef42bb86c6031215bcc6513e1003e00790cc80cf003c03342b3801e3e8207ac00f01e90ab60078626854f003c32d42a5801e1982150c00f0c5d0a56207861d014109ee25083888303291c66c818119a209d600782851aba176430586ef0f92063c3c6863b0d5e236420285a51b6239e406a84150abe09ac32d8f330c9e08bc80c870105dd060652381f525c22e9a04cc41b0b461e3404c855f0d5e07b40c0427383ea237a138c6090c6109b6306853d0375094e0dd81d58a76339a0ddc1d50376) (ReplayFast.packedGroup 6 0x2de20efcf8517821644536800b03ea444c83e88390b2103f60ef8f850b22176424f8d0114da14e407e8d2683bf3e145e081e303be0be468085910bb229b429c8d27050a18dc3738d9900f60b8c2fc933904a2186462084aa83c73e142c885d9093e14e404b8a6d1a4e0a1494587f70c6e498c30581090dce1cf435887c903c606ac0b282ed1ac6061a0f1cf85224a335a0efc59103be3e142c892e114da14e40fa800a83bf3e142ec8d27251629b20eecf8514e229b42b18a7483533e1458a81dd031505a61b48d6c818b0d84062415382a605a20b6c451012d0586180928a81af4b7c06b40b1a486025a04fc2831e5d023e250887b0946127c13f842b011d022622892d52486112c0f1834d1416094c2734021a486129c0c28432803f007c010823f04f1008e1a9807c8017002c0ef8d1a80172ee4058809f0016072429f400b813e345c0588cd114c20224011807b180a241c689800b16da17e40b0831d094209fc218808f811e4c920b0cc0514c20a1442682752075027e0448097016233442248a61004601ec602884d120e0584689800b16da128c2c084a1018240dc04f8c7e82c302c40ad8089180a2bfc4268a6516da0bec13e415b8af2445414884a301c631ba058c02300f633e442682708047008c0b68bb88047241c058849f08fa010c18680228163022405840fda4a601f2058c09719f202c4307807d109a1ecc299841d1a2d02c666884490162213484a40b199a21cdc853807c8113077c0448bb902da346c10780228113077c68d8023180a077c5dc8aff016205b468d84a7094a0a6c24f8cd1109a241c29988e50c1e0e4c03e831707024d542228ca702b60bec5b680890cbe03f47eb415b83be0a845dc8d1b093e2bfc21e8ff5021212240b0815b03510a8617c8aff17723014426827d853640ec970926322020bc41238a6083bf077c5dc416d94c2301413e81df109a2bfc68d860b05364b8436c816d1c8640ea0b6c5f905f209d468b8c3d02d909f66028b6d109a2bfc13bc6370c164b8437386d90fc109d617c8c7f109a2984602861f0abe0bd42d1416d909a08143678d13016205b2011ca611a2e008c5dc42719b563012129c4c51855077e602830119a2062642693788047301457f884d050a4a2c7f682f916da4ce42af802282b72bfc5dc81651a36127c0ad857903121e6a0adca611772056c68941a983be061a09ac50d0a2e174207cc0f9097a09d403e40f981f211ec13b40f981f212f403e83e50cee09c207cc5f1026a02ac23d84bd260e128424080f9009e14ec1b98f6f1c4215bc13e82e5101103e624084bf026a02ac23d84bd260e127c2f883e907720cec2c5858301f206a4129413588f612f498384bf0942128c240849f0be2030404790af07d20ee419d80f9030e094c93b813509aa174207ccd8f0246135407c427b893e128c13d42778a760db213ac27104db14d48d841b9837224aa129c18702de11ec09041a98942421c0d48f3304221bda0d0c1f5034107e654a81f917d237ac50141f98a762fac3028795255a2a520f3c49f012d075600f802109c5074e2888dc082e344841238e8c826f193c0b840b78c6201f204bc09700fa04dc13a8bf10a7a2fcc5f381d3058214ec05b8bee83a704dc5f380970a7a2fcc13a8bf100fa11ec5f68d7103a504fe1b1836b141504de0ea813704a62b9209bc1d5012e079c0ea80970a7a2bac136813703f204fc03e41f983aa0c0454241dd8ac616420eac1dd1bd607520eec253149a07e413a8a4f03ba294403e813f060227d20fcc097026e09b40eac253149a17640fc813703aa094c13a8d5519c909d629a809684a714ec04b41d583ba075404b41f9812e07743068def04a5077629e809681af128c06b84a1013e17e40ee41c986a209da053c64f054d025e7c28aed012e07e467440978a7233c404b8c7705ea294c29c8cf117ea0a14053813717560d7c81040a794a614e46788bf5050a025c63b860d039210643409250812f029c13a8ce9054a0a8404b836519de294c5d58c970bae158c5fa8301255616ec72742a1812e0a94677856304ea33a452988e70542131450b8c971756175c6bd42a1975609d41508ce8854b2eac13a8ce909aa0a94150c4f503da294c04b82a115d90a9613a8ce906ca325c1a6891485432fd4142858e812f025c053c2a119e1025e5298097054a33a204bc09719c22eac0538aed0392239c1b28a1714a613d45fa81ed1b020d1488940979756029c09b8aed11ce11f4529807b063233c41918365142e13d404b8bf503da0c241428b5d0756160c6774323975604dc5298aed053633a480a8ded0c1e30646774319826e294c6618aed11ce14e467481f517ea444c36186bd0eaa1b1c93486590c1e2d74250809f04fd029e05381c919c20a84678841d0d021eca053c1370086239c0538cf1061b10bc25084a303ba02ac21a809f1c0d029e09b8bab14a6325c57681c9061a2d745fa831919d2029c677852f063b205c307431986ae2dc2186cbab14a62bb45fa8309850a0bec6ed86d11aa20c94677822f19d21bac1c58f3285eb106403e42e786ae01f20ddd0890ce502de05b81ba854b37ac57641d383a614ec5f742a197560a8429c8ce88543294c4ad8aec84eb2bb40fccdeb14a507162cc807c8383319403e41a5978e2f0c2b18bc082e30f3c699415382a6)))) (q (q (q (ReplayFast.packedGroup 6 0x4e432a807c8147028c0c580fd0ac21c2c09c818b06de0a1403e841d01924942051c41301fa062c09c807d083a4b4c2cf85b31c621de2044c0fd06d6028c04440f5883e002a051c0fd082614bc05140c98a5e2132044c541035209f40c5870b0bca07fc1b7407583ea21742af8ff1045e406408282df0d5901963b587b924c9001629e85330e1614e4005800500430b9c58f40058a661c2c29c800b00ca0d8460b80f500fa00141f982d50b0214cc38583e500420e9c03a809680cb03d40028539001614cc385811507fa07d416a82f106ae0224084818520d60fb4361834d00c902260028539001604540fa82f1053601f407a85330e16131c42685f9023a02240648096823b14e4426905c822b14cc1ae870a81eb14e400585330e1603d407dc38913120e2a07ac539001614cc076c1c50e1501d603a83c68193214413840a39baa002a013c0fd00160d0c15080a307e5007e7b78372803307941ca40058a7a007c096801901fa4b14002820f004e171410284a5094e239495a82111d49009e107801f1cb6009c76e823f01f64ad2013c5790aaa0f0c72d820f258a14e400f81db004e08147138313094e23947e9815e804f396c11e85790aaa083c30d8ae91f19001600c80fd0af200145c485c51cb6155401380331eb9009e00f8c4b047d001600c80fd0af2009c9628539003e386c1dd80ed0b5e0a4c14888e51c0e171472d823f005e03240b780050882061c0df848881db006407e8e1b207e032600c80fd06ee007c69c80431896381a051c1f522261b0c35e876922020a6c08a4019841214e4005811d0536006433582788033082408e8539109a002c299870b099a007c2cd80c901da0d241a585ed05360494051801925c218dc3058fed2576081c0fb86c90db206d40d981af057e407c0cb80f50d6d032614d884d0016133411a822307aa03240218e1c8193002c26682bd012e318411181f5046a0a6c35686d50ece0d3c127829f1db21f345e580c902ce0c2c35942bd83ea0a6c22884eb0daa1d9c14f85711795088e23a882c823b14e4426811c84130dac178830d11b60b020afc48908da057c116415b85360a64160412d841201f411185330e16113c0ad8413078e095c09642098a66113c72d85c509c20e520adc539001614cc3858203109a262413c85ed024b0bc414d827901da0af208ec36906d6094c838836e8147094c6c18278803f127c00f8125085e0ee4051801f25be036c14884a3188d028e07c80a3023a0f1a051c49f012e007c07c80a304e21124092842f01fa14e4005811d0b5201f40ad834d263a1d3c3ab87330e5e075c1ab847d08d601ec5b3853304421c2c74a80410bd60e04196881082b701f400f842f024a127c7d590690411047600f812501f214e400580fd09920c8488a875d0abe15f438585eb0a06035e1c0807c814703e429c800b024a03f455380a3024a03e407e85390016236c07c82c08147035c00fc0f90a72002c09280fd0992007c24f809706f60e241c5838706120474184844903ea13241d185ef0c661af40514125803e127c04b80f90a72002c0ad8389070e29941c58449074607d45c480f90bee1c2c5bd8124803f127c04b80f90a72002c00f855f0afa15e438580fd075a15143b38753113201f200fc0f906e2007c07e4371893e025c07c84a1094614cc38583ad0a72002c03e8669113210443a785af0e7a3ed41ef88e4803f15e41e7849f003e010c4258a9b04f5007e1e7849f17120f3c24f8a650af214e400585c50bee155438583a708fa4114175807d0cd210442bd86310676007c1b8435f8bde38621aec5390c7e002a1a3c41700f90c3629c800a82e705cc04b41e3860e38da07ec34706be03f40f1830d060203f40f1842706ba14e4005859103ea444c35e90230a66184a213c0fd03c60d7c14283250dca408c3c0870b0b22163c212c1f5084714bc005441f8a5e1c2a005cf85001506967c281a481073e1404142e99f0a0ba2081cf85020506067c2818080f73e1403d409b9f0a026a077cf8501dd02567c2809481db3e1407640b99f0a02e220ccf85191d104e7c28eac881b3e14450440b9f0a3942204cf851bcd10167c2898286ab3e141aa44039f0a1f1218dcf8506350ffe7c2852487fb3e147c943fb9f0a3aaa1fccf8518b50fce7c2884087df3e1442943e39f0a20521efcf8511b90f767c288ce87b33e1448b43d79f0a244a1eacf8511210f4e7c2889487a33e1466c43c99f0a2e9a1e3cf8515c10efe7c28b8a876f3e145fe43ab9f0a30421d2cf8518e10e8e7c28b3687173e1451543899f0a2afa1c3cf8518e90e167c28bda87073e14642437b9f0a22ea1b7cf85153d0dae7c28a8e86d33e1453f43619f0a2b421afcf85181d0d767c28d2686b73e1459743599f0a2d0a1abcf8514710d4e7c28a7086973e1452c43499f0a28121a3cf8514d90d167c28a7486873e1440c433d9f0a340a19ccf8518250cd67c28d2a86673e14643432f9f0a2f1a191cf8519b50c767c28d0686333e145c043179f0a32f2186cf8517810c267c28b9a85e33e144fd42e59f0a2f0a160cf8516450a967c28ba085433e1443f427f9f0a21e213ecf85162909e67c289ea84eb3e145be42719f0a291a129cf8513c5078e7c28d2883bf3e1465c40fd9f0a303c7c281df0a72349c53685911782176414280fd1fda) (ReplayFast.packedGroup 6 0x10dc05883a70cee030c3a3837e8187106c38c86370ee235341078d348163030c02483bd096a02fc07b80fb078e040c0b6836f07e6025c0b2837f25f21d1c3a485b10b6a2134369873709120bcc239811f06d2035c058813f0e161374269410388364be46bf8449104e16c407e837f074e1d243eb87370e16035c23940fb809203dc05f85d925f103de02484b5000a10141c485d90f65039e06b829081871e4c3c7874b01860e241b083970525030e3c98049096a02fc0028405018603f497c8793074a03ec3c6863b01ce107a061c3bd0f26425483e80c3074a444c0f680f701f7002c1aa85bc81ef001407ac793212a4224076c02b069a41b40c040c3809202fc1de80f7009200143c980bf06aa442c3ec853e817f012425a80050316176420287b2810f021c0c54049800a03b41e88353067a079c0c58383077a02fc12583ab00f6042c087804901fa03d411780c304ea196436486bf11a2233400581ed00563ccc8d785890f69030e1de800501da0d4c119823107560cf40f384490706062c1eb83d90b06030c07d86bd0e7a44040818f2902ce0ea4248410385fe0bb41e040f581da00141d5818b0bb20ef407a827520b603ee076800506a60cf40f38449031617641c183d9077a444c0f6840b0422002a07ac76f0cb101261e88449053617641eb83ad046a012413d80f4817f001407683d1067a079c1de818b070641ac35e873d017e3ed407e40bf817e03b400283d101f61c2c00280ed03160ef483586bd067a079c22485eb0c66035c00280ed077a062c83586bd0e664aba07dc5110fdd02fe00280ed07a20d4c19e81e708920ef40c5829b0706002c46086c30d8a1da414780bf0e1503b607680fd077a064409c834b01f6040c005419181fa079c0e285d903220e2c1d687a50e7a406c1384191838a079c07e83bd046a17641ba92ad242a3a6c30586af0ed21b9c17c86c5032240bc2a4837b070a0ebc17e92190f923cec75141c586de079c07e8389075a0ef4209825320de0da42fc8dad038a07946a241c5a4764a2c17c81918abe15841c6861e81f704e4553834a81470014051836e81db03b409c83bd000a0dbc129828503921c2c15f902124a2378c3bd85b10b660be417d875f06d2060499c80d71e4903b607683b706960a142ec800506e103b607d83bd000a06440768384832303ec0e282851d7a17641de92e11fda07b416a8191074507161de8005071603b607683750c760bd42cf40fb8016072438581c501f50f16468800a8787176416a43c1875212521dec36b0bb20c24178800505ca0efc16ac28505a90d461a8870a84a3479c12884ec877708243e58ec6847b08f46fa82091ff508f611e82071bed0c361868ec48773366c04b43a18b721c2a1cfc353040a0d2a1a7cf7d1be6148c0a8915f1d850c4e385802507fe0874189804086873ffc6fd820f2009092e12581e705ca03bc1d5847d03160d4c0ef807725c2357436c8ee484970e5c23e81de810f021c0058deb06a5021e1d5835306860b9404392e1255a1fdc126824b0dce042490a8d9706510d1e4ad800a86870b9419e83830bb20d1c9708e9107b509ee2f584cd0f4108460f3829b079e14bc38585eb032203f41d684cd184906460f3858309aa00ac05580ad0f6a07a42ad8d9d1b7e3652076c0ed069e03f2076c3cf03ce157c14d85d9245e3ccc0c08e3b03c2084422487ef032203b4385847d05d6455400342118bf22e1c99c40ed8686010c108827a8147028c1c480ed01460e240c582531c021de42ea87a50ec60a1405f880d027102fe0f381c925b603f2051c36f09ca0e8405f80fd04a6028c0f383c70892062c40b839f071b17dc38540bf976a02fc1c688ec874317540c5816184a609f40b0836e873f094c05181e70baa182c36c9035074e0e7c2af93150942128c1f9827b018215bc1b4882d0ab203f21cfc5d51b62062a1cec41f04a6028c0c5839d0f260e7c07e84130e350e7e0f383f900861e4c5da84d5073e0e9c6f88b0f005e07da1cfd03503cd0e7612980a303ce062c1f983c7089217ac06b84730e6a1d9413280fd07372ed426a8008835f05b434a85fb09b622a458781af1851091e123903a87330f1c0fc83d11ab609c21cbc02312050e1e0428096834304440d0438183ee17421bec5650e1506060c081f886f32dec3854377a3ba185434e83a71c3d049609281af012d06060c083c686e31014928435d862e0b140488358869f158420f43438086187a196c33506722e1494543218112094a18fcdfd062740041079006819303244c0430d9aee083c763430b840e35da16fc2e7096d0b5617a9250857f062c17a838883cb101c0f242bd8592343c57c89b918020a6409586ca85430c7c42a843e853f06748f341a98802479a044c1a901110a4e0f38139000a0dfc0c5407d874201f2148c39f00f9093e1bc807c847f0df403e423d872e01f2114c41500f9088e210807c841f0e6403e4209873601f2103c39d00f9081620e807c83ef123422d41e5891a0f2a0edc48d2049025e24e8096837f0f0404b41b5892e025a0d7c3c5012d065e1de809682df129404b415f8936025a096c499012d049622b809681c700145e740bf817e038a039c073195104766da807c822b175c72340c989ca13a2051c0a30192062c426879306ca135491c8d6d06de08a46a340c98316)) (q (ReplayFast.packedGroup 6 0x30e14d800b001e34f448592e0814f0cbc1e4836b000a01242ec82e50f4a18dc39e8779014e0e9c80d40a78016003c10690748147002c30680a701460f241b585e7089217646b790350abe0e9c91785390349028e0058301014614e41cc40a38b86176405140a784e20bc412985d90b85028e00583c70a7218b4142818a813f0afc6f1818a80e30c8c18083c8804f03a4333400b8016027c6f5802700160d24178827100e20d1204fc02704fa0dac1b7830103120f1a047c27d06de0c041b54027800a14fc002800b004e07e41e383c907a230641388dff01f9009e002800b0baa306404180fd004e23541a5839f0f65009e005800f0092306407e84c9010617dc2ea81e708fa112403d8027011e056c6f6834905e20d7c13c408380920014041409d8f660cf2044c0bb2145020e051836a80ef06ec836404385ce23ca007c00f0092010c19c8083062e0ccc1a292590c76011a021c09d0086020c3c9809f01fa029c178835704a60a6c03b92591a7a18dc97086ef0db21d5408987b702ea4bd404440a78086003c1c5409f81061e4c021800f0716158c17a92d2813b0d24021c043058a003c1c285d701060dbc03ac3bf25c207d400582f50a5e0e82021c0830086003c1428d5d06020f0c1844065834a36c2023c2f52041010e041836b06c2244417b400f8106003c021879302c2010c06192ad0dce0194023807525c207b407a40898692027c3518e8c80eb010c023800f001601d40fa8357068a0d24956837524c61edc3aa910102ea0b9c2734075a5c2010a032c043001e020c18b82c505ee0d5a023c0fd0086003c04180470562030c032823501120a6c03a809d06721094082409d813a1324211409d8086020c2b18235013901d614d80fd046a1c2c1ff84cd04ca098496887670eca41f43af8779222607bc2d0859f1b420a1c114833921821472032c0fd0f26003c0618345017207740e8808300860d5c007834504a60a6c05c87930a5e09c400584450bce13240324043854a003c061808305e2010c0d28d93077d010e17883bf06d601d4197870b0aca04541e4400f8106011c1588043077e121c0a482a50f261834178828504fe0dac1e7863725161b9c3bc87c9031e029c174852f0e1619bc81080d5040a08a400740a7831e1e343578217205209540898263018e022c18886db0c99010e06180430147028c1ce800a80874b8424380430106011c06181ed014e0f74162835703ea0a14171800b018a14bc3858e95081a3f8c40b822101fa1ba426a88a3196e05a41f485d103ee06fa053c0c30f2607b404187a50f1e1d8c39780a7069207d4005852f0e16099407680fc814f1e4c0418047014e1fac94540a78f26011c3fb810d0226029c00582e7163e0d4420440a787c61e94272852f0e16018c09f408381860b94061818b25c2030c0418335090e077c024804703da102c00580c50a5e120c385804905c60f6425183d10bd6035c25e87731416128416c8fc9215a0302041c0c30106062a04dc1bf07d1020e06183ab0c1a077c17280ef05ca0a6c1468e8d25c20d4c2eb8246808f03dc023808306b902560df80970b96234a041c0c301ee056c08f8047170a1764053831904f24aac07e86370f4a1edc39e809506ee020a04ac11f018603dc0ad8047170a029c18c85d904f24aac07e83a301360252053cb85014e1764048832d0689029e2ec83ab06b60ce42f480fb06fa42d204ac5d900ee42d436c855f234a08bc79988b50015011e08f80f70186011c13a83ab06a6176413b4047823e03dc02382c506b20bec1ab828520de3544117840300163ccc2af81d8808f011c1a480f7008e0d6c2ec860b0d8a0f14023811f01ee025407e85d90f1e1cbc05381ed00560d3483681f8814f03dc970811e812b17643d287630692099438588d50845011e07b85d9023e1e3435787a50ec6440484a815b02ce111c0238095105a4c14385852f0016132434c8270812b09e411a901904ca107c04a4047888e03dc2ec878d0d5e1e9488086370ef201241e780fd008e0fbc0b5822f242a46940c982fd02e209e414281f305de40846d880cb01160fd40534171a03209e20b5d2e10bb209e404a8ab11e65011e07e85d90c161b143d291010c6e1b9c17d88b7203e4b9404f928b008e08bc3518fef06f1059e07b85d9023e182c36287a5220201240b3808305f6466445b901f25ca40ec84682430cfa08e20b3c11f01ee059c385842301ee047c2ec9095099237fc13c816b04e1059e2ec87a50ec60994266813f85b609c208fc0f701860efc17282c1023e1764178813f01fa18dc45b877905d214bc6d0870a827f0bc409f807580ea108a09fc2f1090e0524160827f0bb21c2c31b8d5d1b6249443738303060a159c1028223001e0ca208fc28505e103de07b836a81f717a43d290b52202157c2b18fc50f5a03f207bc36f06d2030c0c5879305f64a2c12940c3800a1e4c07d80c304fa18dc3db836b05860f1a061c0fb01ee030c3c987a522024ab4373829b000a4b8408f831702e20d5a08fd2e10f261e3c39787a522024ab4373829b000a41b4081c32302e209c207bc0c305e214e407b40fb8f26182c362853900160efc1b7911303ea0d2207bc90d0015030e06182a506c20d5c29c8346818714e4173800a817f41b438280e6816306fc2604049809202fc07b84b5000a) (ReplayFast.packedGroup 6 0x46c425e80b6820727540888a1e813f027c6484091858a2cf46588091159504060e08cf481fb0b2425689a281f730241028bfa81f3022492e40f78272081458240eb83360b5a054c0eb041202a207ac527045903c61648127134503be029801e81db2c641738788801306e400440eb8fc6002206fc0f90011036606f800881a70b4c00440cf9bc20022065c2dd0011031e3cc8008815f02bc00440c39ba60022056d087001101d6240800880bf181c004405b8bea0022022c5f1001100f63048008806b11ec00440278382300200bc009004e11fc00b8029068614ec00c402984da002200cd0851ec5005e004853d0012009c23f80450a6a14ec00b81290726394c80580b3015a016a00bc009003214ec29a8fa71bf600f40228035039e009c23f80b706da00a400480270902022400b405b817a3ffc0ae8074808b00240138535236214ec01a8fa70032073c101847f1bf608b405b803d01be0db400b8029808a3e0a00bc3cf1bf64024802833107ee00a4066806b0c82433c37880170766402c2a08f9c806b002400c8203004e11fc01480850cee00d42f8853b080e37ec11680b7043e19e419d8f831cea11040628eca806b3e9c00c81cf0406003c11680090cee4014014853b1bf602dc33c8e75238e190463390cf002e402a00cc00700123e9c013847f005237ec02d8607044214d429d8fe5019e3f4432086430de2193c02f9005016e04841b69085079e023473a807f009e19e401a819f20120cac19f83f70766030c00c85bf089e150a061c541042609047ce854280bf4a4c33b82570476402c804821300be0b2c12f91ff1e4e06547fb407582a60b9c3d440278012009c29a8048804f01d401380c31d9637ec01d8045801237ec014853b06da0f3c0c180451ce901d6004802700ea031c25a8f830a76048484291311e4e3e1c7d387b11bf5031e0078048818b0024066803b0a7601ac1b681370c8501d624280278012003c8d8900508f600a401380c501ae01d44d940c58052268403ac1ab00e9009e6fd8f83019a030c765803b08ba00a40138f5701d6199a013c0291f06030c22e8dfb019a3b2c01d8ed7004e3c9a061c00904da024c05b4029829200a40de80c30cee0d0c049c1230516024c00440c381863e0c25f80c31f0600a40de8149090a3a242348177053e025a014c00901863e0c0cc8149028246040148101054617d42e880c508f636dc09940c581863e0c0a484bf0909030e6fd814902a2305489a8eca8173002430480f10fc6083c7bf40ab801214f40048d0500e233ec0558bff027223f423f89b714b607d442e828505c21b9c3bc81b10f920c9481081ad04d608a417a82b3054e1b8c32780b9055e34cc10540b9898e13242ba40ab80e2007467d82e7001214d458f8cfe815303c400440a7801246c406b80f0814711fc004409f858a2ce40488ac2813b0b9c2b940999ca63e6c76282071d95023e76591b100f501960df816f00c9021e2f285e70591020e11b89c0810308142f580d726a63c8203ec2051ad501ee6bb82091d8d01d66a484ba80e314ec004406f80de0022032cd7d086d01368248049a36202da023d085016d00ce6638b47199635cc664402b84a245848f3400f8a6a0022005c53d0013002c007802b07a607e41b785d9008e0e141b280830756285c1df829b009203f4297870b001217ac06b8561099a38fc019404980560f4c005800f008e0e6c1c24047801614e4015834907560dbc1e780490672176403a402b801e028c024800b0a720134032802b03a6011c6c4840500f6176403e870b010e020405c8071050a035c802822b1fe50206024800b095e0ccc1a28099063901f6297800a80f71014024808f078e04e471b827c808f002c026806500560d34007804702da135445482bb0146020429c80a900fa0c0403d809f04a501f602482f106120b9405383c880f7011c007816d01460204005853900ca135402682bb115200ac1a6847d00f602a4024809d0a5e0c0414d870b0c261edc3dc87bf0d7e1b4c38386ef20d60aa4193810314fa035c03e40a980920ccc1a28323066a029e17a90211bc61dec5c287071432039c385409d80160c043bf8f2b0a1e1b5436c81510e0e1efc297807d0e16035c3c083d080cb011c051804d001e002c0b680810a72012419080a702ca05cc61f817d02f20aec27a88a9006a019423e807b1dae3a0c175822b0a5e0b1c0f584d90e16394c1ff8025045e034c06c80d708321bb41e440658bb2012420280650bb203f404e92151ace0fea032c04905e2019417240a7808e028c026800f001605b415d83b8809b003c005804d06c63ba408481ed014614e402480a7040202a2053c00f008e002c02680a3014e05f477440a9842e0c82053c00f02da002c29c8049012e04941a0800b001e0d8c2978312809b003c005804702da020429c80a30092029c02680c3005e05cc04b83b9080e1a940c38e6b015602a47578c311b9611f40d7807b05d62e141a740c3801e002c023816d0102310a053c00f008e05b4053808181020e1a053c00f0236310c00540a3801e011c00583651e02285c00480338016003c7808365142e05b491e8033032e14bc74a82b8810714e400540478146011c1a282f104a6030c0244047801614e405180a7010609f419a8375018618ec02383328107012404180a3014e))) (q (q (ReplayFast.packedGroup 6 0x364484d8d9f01460db41e78daf02c603540c6813102f6000c0458d5e804f00440058c312092005c2ee80890292030435280a10276068c00882b11bfa36bc6f98d911b3e0fd406a826b15e90086712918e803b004402d8078802b01c400885dd001900460058071005601c40088021001e005401380750146007411681470096277c48480b680570044010800f002a01d40518dd11892051c2938121016d009e00780110042095c03a80a300e2009c0a380bb13be011c10c402780e2008412b8075014600bc090821904b602da010c0111b7205140a180bb005e03fc01081350431008600881450286374400ec0711b1608b200ac391072600c405e8146802301c4008800f002a007400580270c1a0b2401581f90042333c5a48565040a0c1c00b825b05420d9c7fc402180420b22015c03303f1009e0088015001600740078087004e157401f802b027204040828299088a035c16f8105053233dc475805f0aca04f4089810d03f6018c3c2402b807e00ac03e80d71f923c84173873b16d61ef469d402b8056342c5b4820503c500ae173906d1b521c9c102802b16e500fe021803f01f630041738da8807f01f406b803f1805010e5fd809d17f100fe1738fc88057408c25c401d80160054306802700220b1400e800f010e157404f809100fa223c5a04027802a183400780110146009c036800b007e00ac15e8deb125900ae01f802b137a268c03e89b08057021c01584c704e624a42638273060e010c4d282050b55010e06b8513125d00fe4aa89511c8a254a015c9731c8a25d2013c0150022009c051860d0f9d009e051800f1d060a2c024800b002a1834008801f93be148200ac00f0022009c0218077000a005401f80a32362007c00b8107005633244d281b31d06024c05c402b802200fc0518077000a010c00a801f002e041c12d89df008a003c01580c7023e157c1a6846b1d0603c200fc0050436007c1028cc7168e131c1398a3e803f001400f403f8022005403b804300aa005c01f805c80ab01540088077008a00144ef802a80ab01dc0228005001e00442428055002e277c12d898b0d260194077816280ab004400a805500bb00740e08cc680ab005403b8043002200fe10280050436007e5a78ccf098e09cc5224015810201dc00791b10086035c0228005004e0044791805d002a028c00f80a7031a015421b89df02c637dc08480ef019a3fec1f3803f00de01ac7f182670c8a06a414a8065200e019c2b6872b01e6328a02ac00f2362007c00a80a300ee01140b180ef016d007e00a80a300ee067400791b1008a0014008802b0d2605bc05b9085003e0e5400d8055043e08b200ac08100ee01140028043001e004424280610156029c3e08015033a3a24347898b0056026a055c011090a020422e804301ae003c8d88f2301563b1c0748df7007622cc32190c5022d02ae0088077000a003c8d88045012602dc4ef802b023d020600791b10086035c0088149090a3c8c04080a7029e37da040c149002a37dc00b80b708d60eea03bc043004e003c00880ab017e05240d9808101ae01dc00580ab16fe081400b8f9b04dd020666980430102131c5a98273149102fe05f8cd3134e028c0e08c90817f020402180bf014627044ac84c704e624ca05fc043017e2dbc04e8b44817f010c04080bf00e6131c1398a3a817f0204008804301ae02ac007800b0196081405f80171f360a840768ff4819711142f58d19098e07345e240818086009c007801116022a04040806d01462b4c04e8ae2810302ac0d98ae300ef052406b812b1e463bcc74483928087009c00780110102032c06782c900ee2da44a980a300862cf2067caf900da028c0e08aca80ef001403b80a31366270c4dc82050cc624b203bc5d9000a01dc68580cf14b901de03b82e7003a32b451a82050cc501de73480771469032e040800f1a1e27140518cb100860b22040c027001e00440408b77059202ac3298bbe8103009c00782c901ee02040028149001e004467a8b691a1606cc0958205019503de0028149002229ec2a980f70256032e7798015002d02062ea91b1059200140088b1d11e233f45b1812b05323c8c69e830f114e032c127823f0216043c0f8863d05060a2409782ac804f07e400781150236009c60389790146010c1624027801e02044b980a3004e0b12040c00500220204051896f00da25d44b88205002e039c1a68123023d039e0738e0926fd048e4c68744823f0044002825b13be011400780651315020600282c5013a2fe40408c0280cb0014032843682372cb44a78b2b014602741624115801e04545968a77165626244f441158292003c008812b022a0014022848523623c8c06b80fb002e10dc4ef825b020e262c01581bf02da3a0c0be8096822b04ac60680d723623c8a082c1c116c10186051843712fe005a02fcb6108c2331a021c4450085004601a80df001e04147298071210a0db47b1805f0986060c00b9307022a01840088221089e06dc4f3401181be01d402f84c3002e01c400781051ca6024c01a908506da3d8c983811500c2071c1168dc7002227b41dd8040822b215431183cc80c33fd41048df280bf003c01a810500e201d4049800b00be0d3406f8e8300c2002400881cb1ede0dcc78481651e521b5436c87530f7e227c4de8951138234c44dc4105801e) (ReplayFast.packedGroup 6 0x1c6f280c51ccd004e1128fcd1abd00067618e9d00023a4c7e68eb8801b002c00180df090a057c00390850012004402d85d1052e3d8c6f8800f183e070c07191b302c604240058007069a34f445e8b4d1591002e00480110146034a004c007003600b403880af06e5001e00180df000a001c03f8085014a02cc1f3843f002e284445882051171001e01480110006002418a80df016e06a405b800b01ba038400180df000a10dc00383eb0022016c0cb815f023203940c3400b801e000c06f80050099002600180ad0252003c05b800301be0014008805b04b6277c0d4806501c5001e00480af000d002600180df002201c400640078006037c24240038016000c01a8075001e01c4003800906da0064009881d0722007400f82e71ff600845048a26804301c401a836d001e1f4c11e8ab701ce2aea00fc01d0006003c01a80750032004c40e839100e200241b68c8118f631cc5ec8c7d144a159406b8285063e319c7f1401d800601c400c8035000e157401192568033000c0388009006a001c03a8019003a04442de88f3088a2b6200ec007003a000c0388035001201d400c800f0042007c2de89c0804301d42de89bc803f01d417a8d8d01f900760018075006a01c400380090032003c858801d131e24844c889950bca1594015401d800601d401a8071000e002400c800f0222040c5608abb157a021c017401981920b9c0118ab88027000c038803500120db4003800f1d8a0b9c01189ef00320c2c63e8565002e09647664009800600241a684bd023900260088007000601d402d85c700e2003c00f802700260024481803100661594010801d006e09140888fdb039608d44dd40218006004403a805b0b8e003c0128021037e02546f88ed71df500de03a900105163b32019c00300ea001c0078071001200c41648445180226e408884630e621bbc17b8bb680631f4c0fa811104b9002604380750012044401882c914ba11142319359056d00c62b280311482111406b84630e5a1cc43b086c50556140a018d37f0e120ada009c027000e01c4007801313ba276c4e8838f06020ada009c027001e021c0038071005e0b2454c8903050a2a2c00981ff0b22157c00e402f8aca00ac54b81ff151100ae9bf84c70e9e1d443ad87790a06356406b81f8804f000c0078087000e01c403a802700da2bf456f8a9d160a111406b937f151a1d3c3ab875906021ccc39786ef064e052c23b402780ea009c52f80090636299c263811113f2278416d86bc804f021c03a802b0222009c124402b937a07d412e402782220684667844501ae3f1c231401f800e000c038800f00ea007c69189cd1a3229cc0d08b12803f001c0018071001e01d400f8c67025200ac0138111138a269c49981cb088a0a6c0414027801e00ac038802714d629243fa8a62804f01c400787d319a6343c0138c0680572a8458489e515c6009e14280d71fc5007e003800300e2003c03a8027003e40046fe8e530516401c766806902220544550884313c9009e003800300e2003c03a801d03ae1cb43aa802b004e334c5808b3f1775009e9bf8026805727149bf89c0803b0a04001800f00ea06fc058809503d2173476b801c804f000c03a89c514d62c2408887d2803f001c038800f02a638cc3ac86b1003e15845358c0d16122efc0fa8c5c803f000c03a859114de27240d08d1e80330b9c6284007800601c40078035058a001c5648acf15a62b2c5618565098e035c346875f0ef635644eb4007800600d41628071001e001c6488cbb00e628ec65880d70bd60a1426382e1202a1b9c39a875d0b820a7414d83250a0e055c23b4007800600d41628071001e01d400389991336265c0fe8922800f000c01a80710aba003c00c8007146a28cc51b8a2d098e035c5f2868c800f000c038800f006a007c0038185013201ec1869011002d001e001801f00560044038800f006a009c1108c491ba2319c0038393005e46b489182d6805f3a747668ec703ea13fc650402b802201d402d85c700e2003c0288f6301320c32013c22d03c206da00cc0030032000c0078035003e28d451691b101ae37da00fc003003e00d41628071001e0a146f28227044231246338dc3072601040fa8ca0803f01c40078035185a329451b8df703ea0e440258dc28033003c043803500e205440a68019185a329451b8c8d05c21cd423c4019806a0b14038800f003215946508a3505c2381200cc087006a0b14421861113e5000e0078002802b02dc27980188007002c001801f002e08240248e53002a03e48034015802a000c03880a3003e012409090851ca6005c10484ed004e00dc01d8039033e28340478e7102f6025a013c015000600440388027003e012472984ed002e0fd4051836d079e082479180d1040e002c0a482b100d644bc3208f530de2016480183b50762150419b815312321ea200fc00b003d009e0088015027614840248003002a005c104815902aa01c405181491ca60db4054807b079e22cc06286411ce21bc402783e106e6400c19583f109da0ec2001c00b002a028c2768089186246c407c9049002e009c2038df7009a37e4038836d079e1b8438887130e2e19c48698657000605540ac8d771b5e090c6998d9f02fe357a001c01100e2028c1b683cf000603ac0c1821d0442357c6e1808d1bc9000e00882b10292)) (q (ReplayFast.packedGroup 4 0xf3c090801100b6003c11682cf05a246d4898804f228a05240008f611c96015c1268f748007000c008805b000a069c006800700160484842800901be2a8c54185cf059a094404b400f8006004402d8005034e001c05a8013001a002410f80d90182036c0c340058022001415a8003002a0c54009800d0016037c242800f23ce025a007c009002600140018011002a3884003800b0242421402d8a83265e08b410f8162800b000c0088015062a003c009800d000e002c842836d01be001402d82cb236a44e4134804f090a479c0b18693002e06d41f440178022016c2e88097037e138a00ac0030022004c003800b024242141b6800901be001402d80ad05ae353c30c8485002a058c0298214802b001c005836d0006004c06f80050022016c0ce86930d1e094404d40138016103c003836d0502000c008800f0016100400391a90186001400982cb002a31241164013800605bc003800b0242004402d91b5227207541c0400d800e002c0908003002605bc003800b0242004c096800c8027068c0ed400d8006002c06f815f090a003400780110016001c19f805b000617348da804f251a09a40a4836d079e421400480df000a138c1f4806f22f603d40b182d1015a153c0db80570003001c00080131be603147364013802e08940098dc2802f) (ReplayFast.packedGroup 0 0xf40388003000e001405a800b06da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29955 : (runProg 6 (evenMask 217) (s29955,get4 s29955 0) p29955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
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
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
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
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h68 h78 h84 h94 h100 h107 h108 h111 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u78 Z1536 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1542 78) 94) 126)
  have u90 := (R u126 (R u94 (R u78 Z1545 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1546 78) 94) 126)
  have good : Claims4 f s29955 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4205 u86 86) u100 100),(R Z7747 u28 28),(R u1 Z4 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z5237 u86 86) u96 96),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z5638 u96 96),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6849 u68 68),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4419 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,(R Z5326 u90 90),Z1182,Z1182⟩,⟨(R u108 Z2287 108),Z5742,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3469,Z7042,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z428 65),Z4671,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1557,(R Z5407 u90 90),Z1557,Z1557⟩,⟨Z2633,Z5848,Z2633,Z2633⟩,⟨Z3649,Z7207,Z3649,Z3649⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R Z4843 u100 100),(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨Z1773,Z5508,Z1773,Z1773⟩,⟨Z2860,(R Z6743 u68 68),Z2860,Z2860⟩,⟨Z3831,(R Z7446 u28 28),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4263 u90 90) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5259 u86 86) u107 107),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z2049,(R Z5661 u100 100),Z2049,Z2049⟩,⟨Z3317,Z6890,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z316 7),(R Z4490 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1276 121),(R (R Z5351 u90 90) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 Z2435 111),Z5774,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3519,Z7090,Z3519,Z3519⟩⟩,⟨⟨(R u78 Z484 78),(R Z4773 u86 86),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1605 u93 93),(R Z5428 u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2656,Z5866,Z2656,Z2656⟩,⟨Z3690,(R Z7249 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u71 Z745 71),(R Z4869 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5549 u93 93),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6771 u68 68),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z3866,Z7515,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4308 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1072 u86 86),(R (R Z5279 u86 86) u107 107),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2082 u100 100),(R Z5684 u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3351,Z6920,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z333 71),Z4562,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1368,(R Z5372 u90 90),Z1368,Z1368⟩,⟨(R u111 Z2489 111),(R Z5793 u107 107),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3566,Z7127,Z3566,Z3566⟩⟩,⟨⟨(R Z541 u107 107),(R Z4793 u90 90),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u65 Z1698 65),Z5470,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2719,Z6373,Z2719,Z2719⟩,⟨Z3737,(R Z7322 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u78 Z788 78),Z4893,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1905,(R Z5582 u93 93),Z1905,Z1905⟩,⟨(R u57 Z2947 57),(R Z6795 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3895,(R Z7596 u28 28),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4378 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5301 u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5702 u100 100),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3388,Z6970,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z369 71),Z4624,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1393,(R (R Z5388 u90 90) u107 107),Z1393,Z1393⟩,⟨(R u121 Z2551 121),Z5821,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3611,Z7158,Z3611,Z3611⟩⟩,⟨⟨(R u108 Z591 108),(R (R Z4817 u93 93) u107 107),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1744,Z5488,Z1744,Z1744⟩,⟨Z2826,(R Z6723 u68 68),Z2826,Z2826⟩,⟨Z3789,(R Z7401 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5205 u86 86) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1957,(R Z5612 u96 96),Z1957,Z1957⟩,⟨(R u57 Z3021 57),(R Z6822 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4002 u100 100),(R Z7689 u28 28),(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4218 u86 86) u107 107),(R Z7754 u28 28),(R u1 Z11 1)⟩,⟨(R Z938 u20 20),(R (R Z5247 u86 86) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2019 71),(R Z5644 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z6858 u68 68),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4442 u96 96),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1202,(R (R Z5334 u90 90) u93 93),Z1202,Z1202⟩,⟨(R u108 (R (R Z2293 u100 100) u107 107) 108),(R Z5754 u107 107),(R u108 (R (R Z2293 u100 100) u107 107) 108),(R u108 (R (R Z2293 u100 100) u107 107) 108)⟩,⟨Z3475,Z7048,Z3475,Z3475⟩⟩,⟨⟨Z440,Z4698,Z440,Z440⟩,⟨Z1563,(R Z5411 u90 90),Z1563,Z1563⟩,⟨(R u116 Z2640 116),Z5853,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3656,Z7219,Z3656,Z3656⟩⟩,⟨⟨Z705,Z4849,Z705,Z705⟩,⟨Z1790,(R (R Z5516 u93 93) u96 96),Z1790,Z1790⟩,⟨Z2865,(R Z6750 u68 68),Z2865,Z2865⟩,⟨Z3837,Z7461,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4275 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5265 u86 86),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z2055,(R Z5667 u100 100),Z2055,Z2055⟩,⟨Z3321,Z6894,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z320 71),(R Z4506 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5356 u90 90) u100 100),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u111 (R Z2448 u107 107) 111),Z5778,(R u111 (R Z2448 u107 107) 111),(R u111 (R Z2448 u107 107) 111)⟩,⟨Z3527,Z7099,Z3527,Z3527⟩⟩,⟨⟨Z500,(R Z4777 u86 86),Z500,Z500⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5436 u96 96),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2665,Z5871,Z2665,Z2665⟩,⟨Z3708,(R Z7256 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z4878,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1873,(R Z5563 u93 93),Z1873,Z1873⟩,⟨(R u116 Z2911 116),(R Z6779 u68 68),(R u116 Z2911 116),(R u116 Z2911 116)⟩,⟨Z3875,Z7534,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4319 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,(R (R Z5284 u86 86) u107 107),Z1079,Z1079⟩,⟨(R u57 Z2095 57),(R Z5688 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3357,Z6935,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z337 7),Z4578,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1375,(R Z5376 u90 90),Z1375,Z1375⟩,⟨(R u57 Z2512 57),(R Z5799 u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3574,(R Z7131 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z546,(R Z4797 u90 90),Z546,Z546⟩,⟨(R u65 Z1704 65),(R Z5475 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6549 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3760,Z7336,Z3760,Z3760⟩⟩,⟨⟨Z802,Z4900,Z802,Z802⟩,⟨Z1920,(R (R Z5587 u96 96) u100 100),Z1920,Z1920⟩,⟨(R u121 Z2957 121),(R Z6806 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3931,Z7611,Z3931,Z3931⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4387 u93 93) u107 107),Z156,Z156⟩,⟨(R u7 Z1148 7),(R Z5305 u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2166 108),(R Z5706 u100 100),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3415,Z6983,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z389 1),Z4648,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1440 84),(R Z5393 u90 90),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2582 u52 52) u54 54),Z5826,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3616,Z7181,Z3616,Z3616⟩⟩,⟨⟨(R Z620 u14 14),(R Z4824 u93 93),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1757,Z5494,Z1757,Z1757⟩,⟨Z2832,(R Z6730 u68 68),Z2832,Z2832⟩,⟨Z3806,Z7412,Z3806,Z3806⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5209 u86 86) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5619 u96 96) u107 107),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z3031 57),(R Z6831 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4022,Z7705,Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4238 u86 86),Z7797,(R u1 Z15 1)⟩,⟨(R u84 Z945 84),(R (R Z5251 u86 86) u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2030,(R Z5650 u96 96),Z2030,Z2030⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6869 u68 68),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4461 u96 96),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u84 Z1215 84),(R (R (R Z5340 u90 90) u96 96) u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z5760 u107 107),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3495,Z7071,Z3495,Z3495⟩⟩,⟨⟨Z456,Z4714,Z456,Z456⟩,⟨Z1579,(R Z5415 u90 90),Z1579,Z1579⟩,⟨(R u116 Z2645 116),Z5857,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3665,Z7230,Z3665,Z3665⟩⟩,⟨⟨(R u7 Z716 7),Z4856,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5525 u93 93) u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2872,(R (R Z6754 u28 28) u68 68),Z2872,Z2872⟩,⟨Z3854,Z7468,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4286 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1025,(R Z5270 u86 86),Z1025,Z1025⟩,⟨Z2071,(R (R Z5673 u100 100) u107 107),Z2071,Z2071⟩,⟨Z3326,Z6902,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z325 71),Z4528,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,(R (R Z5360 u90 90) u100 100),Z1341,Z1341⟩,⟨(R u111 (R Z2452 u107 107) 111),Z5782,(R u111 (R Z2452 u107 107) 111),(R u111 (R Z2452 u107 107) 111)⟩,⟨Z3534,Z7106,Z3534,Z3534⟩⟩,⟨⟨Z514,(R Z4782 u86 86),Z514,Z514⟩,⟨(R u1 Z1672 1),(R Z5450 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2697 116),(R Z5973 u68 68),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3715,Z7271,Z3715,Z3715⟩⟩,⟨⟨Z775,Z4883,Z775,Z775⟩,⟨Z1893,(R Z5567 u93 93),Z1893,Z1893⟩,⟨(R u57 Z2933 57),(R Z6784 u68 68),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3879,(R Z7578 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4358,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5289 u86 86),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2115 121),(R Z5694 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3375,Z6940,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z341 7),(R Z4594 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1384,(R Z5380 u90 90),Z1384,Z1384⟩,⟨(R u57 Z2522 57),(R Z5805 u107 107),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3589,Z7140,Z3589,Z3589⟩⟩,⟨⟨Z557,Z4807,Z557,Z557⟩,⟨Z1720,(R Z5479 u107 107),Z1720,Z1720⟩,⟨Z2761,(R Z6714 u68 68),Z2761,Z2761⟩,⟨Z3776,(R Z7353 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5195 u86 86) u90 90) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1925,(R (R Z5592 u96 96) u100 100),Z1925,Z1925⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6810 u68 68),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨Z3963,Z7622,Z3963,Z3963⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4399 u93 93),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u71 Z1163 71),(R Z5310 u86 86),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2209,Z5715,Z2209,Z2209⟩,⟨Z3425,(R Z6994 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z398 1),Z4653,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5397 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2596,Z5835,Z2596,Z2596⟩,⟨Z3620,Z7191,Z3620,Z3620⟩⟩,⟨⟨(R u78 Z629 78),(R Z4832 u96 96),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1761 u100 100),Z5499,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2849,(R Z6734 u68 68),Z2849,Z2849⟩,⟨Z3823,Z7418,Z3823,Z3823⟩⟩,⟨⟨Z873,(R (R (R Z5223 u86 86) u93 93) u100 100),Z873,Z873⟩,⟨(R u7 Z1981 7),(R Z5627 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3045 121),(R Z6838 u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨Z4038,Z7712,Z4038,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4248 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z969,(R (R Z5255 u86 86) u100 100),Z969,Z969⟩,⟨Z2042,(R Z5656 u100 100),Z2042,Z2042⟩,⟨Z3255,Z6886,Z3255,Z3255⟩⟩,⟨⟨(R u7 Z308 7),(R Z4470 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1239 57),(R (R Z5347 u90 90) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2334 111),Z5767,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3503,Z7077,Z3503,Z3503⟩⟩,⟨⟨(R u78 Z467 78),Z4726,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5421 u93 93),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R u116 Z2649 116),Z5861,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3672,Z7240,Z3672,Z3672⟩⟩,⟨⟨(R u71 Z736 71),Z4863,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1822,(R (R Z5530 u93 93) u100 100),Z1822,Z1822⟩,⟨Z2877,(R Z6759 u68 68),Z2877,Z2877⟩,⟨Z3861,(R Z7491 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4302 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,(R Z5275 u86 86),Z1046,Z1046⟩,⟨(R Z2078 u100 100),(R (R Z5678 u100 100) u107 107),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3333,Z6906,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z329 71),Z4544,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1359,(R Z5367 u90 90),Z1359,Z1359⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),Z5786,(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3548,(R Z7118 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z522,(R Z4789 u90 90),Z522,Z522⟩,⟨(R u65 Z1689 65),(R Z5464 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6141,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3721,Z7295,Z3721,Z3721⟩⟩,⟨⟨(R Z780 u14 14),Z4889,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1898,(R Z5575 u93 93),Z1898,Z1898⟩,⟨(R u57 Z2939 57),(R Z6788 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3883,(R Z7589 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z88,Z4367,Z88,Z88⟩,⟨(R u7 Z1132 7),(R Z5296 u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),(R Z5698 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3382,(R Z6961 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z362 71),(R Z4613 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1389,(R (R Z5384 u90 90) u107 107),Z1389,Z1389⟩,⟨(R u121 Z2542 121),(R Z5814 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3596,Z7151,Z3596,Z3596⟩⟩,⟨⟨(R u108 Z579 108),Z4812,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1729,Z5484,Z1729,Z1729⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6718 u68 68),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3783,Z7364,Z3783,Z3783⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5200 u86 86) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5602 u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6817 u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R Z3994 u93 93),(R Z7647 u28 28),(R Z3994 u93 93),(R Z3994 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4413 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5320 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2214 u44 44) u47 47),Z5736,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3443,Z7002,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z421 65),Z4663,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1553,(R Z5403 u90 90),Z1553,Z1553⟩,⟨Z2625,Z5841,Z2625,Z2625⟩,⟨Z3642,Z7197,Z3642,Z3642⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R Z4837 u96 96),(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨Z1767,Z5504,Z1767,Z1767⟩,⟨Z2853,(R Z6739 u68 68),Z2853,Z2853⟩,⟨Z3827,Z7437,Z3827,Z3827⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5232 u86 86) u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1993 7),(R Z5632 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3057 121),(R (R Z6842 u28 28) u68 68),(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨(R (R Z4191 u86 86) u90 90),(R Z7740 u28 28),(R (R Z4191 u86 86) u90 90),(R (R Z4191 u86 86) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4207 u86 86) u100 100),(R Z7748 u28 28),(R u1 Z5 1)⟩,⟨Z917,(R (R (R Z5238 u86 86) u96 96) u107 107),Z917,Z917⟩,⟨(R u71 Z2013 71),(R Z5640 u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6850 u68 68),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4422 u96 96) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1191,(R (R (R Z5328 u90 90) u93 93) u100 100),Z1191,Z1191⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),Z5748,(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,⟨Z3470,(R Z7043 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z430 65),Z4682,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1558,(R Z5408 u90 90),Z1558,Z1558⟩,⟨(R Z2634 u52 52),Z5850,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3651,Z7208,Z3651,Z3651⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R Z4846 u100 100),(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨Z1779,(R (R Z5511 u93 93) u96 96),Z1779,Z1779⟩,⟨Z2862,(R Z6747 u68 68),Z2862,Z2862⟩,⟨Z3832,(R Z7448 u28 28),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4266 u90 90) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5261 u86 86),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z2052,(R (R Z5663 u100 100) u107 107),Z2052,Z2052⟩,⟨Z3318,(R Z6891 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z317 7),(R Z4494 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),(R (R Z5353 u90 90) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u111 Z2437 111),Z5775,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3521,Z7095,Z3521,Z3521⟩⟩,⟨⟨(R Z490 u90 90),(R Z4774 u86 86),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1614,(R Z5429 u93 93),Z1614,Z1614⟩,⟨Z2657,Z5867,Z2657,Z2657⟩,⟨Z3691,(R Z7250 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z4870 u107 107),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5550 u93 93),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6772 u68 68),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨Z3868,(R Z7523 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4310 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5280 u86 86) u107 107),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2083,(R Z5685 u100 100),Z2083,Z2083⟩,⟨Z3352,Z6926,Z3352,Z3352⟩⟩,⟨⟨Z334,Z4563,Z334,Z334⟩,⟨Z1372,(R (R Z5373 u90 90) u107 107),Z1372,Z1372⟩,⟨(R u108 Z2498 108),(R Z5794 u107 107),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3568,(R Z7128 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R Z543 u107 107),(R Z4794 u90 90),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u65 Z1700 65),Z5471,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2735,(R Z6409 u28 28),Z2735,Z2735⟩,⟨Z3756,Z7332,Z3756,Z3756⟩⟩,⟨⟨(R u78 Z795 78),Z4895,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1911,(R Z5584 u93 93),Z1911,Z1911⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z6796 u28 28) u68 68),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R Z3907 u86 86),Z7605,(R Z3907 u86 86),(R Z3907 u86 86)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4379 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5302 u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2161 u46 46),(R Z5703 u100 100),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3390,(R Z6972 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z370 71),Z4640,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1428 84),(R (R Z5389 u90 90) u107 107),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2556,Z5822,Z2556,Z2556⟩,⟨Z3613,Z7162,Z3613,Z3613⟩⟩,⟨⟨(R Z593 u68 68),(R Z4819 u93 93),(R Z593 u68 68),(R Z593 u68 68)⟩,⟨Z1746,Z5489,Z1746,Z1746⟩,⟨Z2827,(R Z6724 u68 68),Z2827,Z2827⟩,⟨Z3801,Z7403,Z3801,Z3801⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5206 u86 86) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1963,(R Z5615 u96 96),Z1963,Z1963⟩,⟨(R u57 Z3022 57),(R Z6824 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4006,(R Z7690 u28 28),Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4219 u86 86) u107 107),(R Z7762 u28 28),(R u1 Z12 1)⟩,⟨(R Z940 u20 20),(R (R Z5248 u86 86) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5645 u96 96),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z6863 u68 68),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4443 u96 96),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1203 u20 20),(R (R Z5335 u90 90) u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z5755 u107 107),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3488,Z7052,Z3488,Z3488⟩⟩,⟨⟨Z443,Z4702,Z443,Z443⟩,⟨Z1564,(R Z5412 u90 90),Z1564,Z1564⟩,⟨(R u116 Z2642 116),Z5854,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3658,Z7222,Z3658,Z3658⟩⟩,⟨⟨(R u7 Z707 7),Z4852,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1791,(R (R Z5519 u93 93) u96 96),Z1791,Z1791⟩,⟨Z2866,(R Z6751 u68 68),Z2866,Z2866⟩,⟨Z3839,Z7462,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4279 u90 90) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5266 u86 86),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z2058,(R Z5668 u100 100),Z2058,Z2058⟩,⟨Z3323,Z6895,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z321 71),(R Z4508 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5357 u90 90) u100 100),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u111 (R Z2449 u107 107) 111),Z5779,(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,⟨Z3528,Z7100,Z3528,Z3528⟩⟩,⟨⟨Z503,(R Z4778 u86 86),Z503,Z503⟩,⟨Z1659,(R Z5437 u96 96),Z1659,Z1659⟩,⟨(R u116 Z2693 116),Z5872,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3710,Z7258,Z3710,Z3710⟩⟩,⟨⟨Z758,Z4880,Z758,Z758⟩,⟨Z1876,(R Z5564 u93 93),Z1876,Z1876⟩,⟨Z2914,(R Z6780 u68 68),Z2914,Z2914⟩,⟨Z3876,Z7541,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4322 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,(R Z5285 u86 86),Z1082,Z1082⟩,⟨(R u57 Z2097 57),(R Z5690 u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3359,(R Z6936 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z338 7),Z4581,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1378,(R Z5377 u90 90),Z1378,Z1378⟩,⟨(R u57 Z2516 57),(R Z5801 u107 107),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3575,(R Z7132 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z547,(R Z4798 u90 90),Z547,Z547⟩,⟨Z1706,(R Z5476 u107 107),Z1706,Z1706⟩,⟨(R (R Z2744 u54 54) u61 61),Z6577,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3762,Z7338,Z3762,Z3762⟩⟩,⟨⟨(R Z809 u96 96),Z4901,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1921,(R (R Z5588 u96 96) u100 100),Z1921,Z1921⟩,⟨(R u121 Z2961 121),(R Z6807 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z3939 u107 107),Z7612,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4390 u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1149 7),(R Z5306 u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2177 108),(R Z5707 u100 100),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3417,Z6985,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z392 1),Z4649,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5394 u90 90),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R Z2585 u54 54),Z5827,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3617,Z7183,Z3617,Z3617⟩⟩,⟨⟨(R Z621 u14 14),(R Z4825 u93 93),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1758,Z5496,Z1758,Z1758⟩,⟨Z2836,(R Z6731 u68 68),Z2836,Z2836⟩,⟨Z3818,(R Z7413 u28 28),Z3818,Z3818⟩⟩,⟨⟨Z859,(R Z5220 u86 86),Z859,Z859⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5623 u96 96) u107 107),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z3032 57),(R Z6832 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4026,Z7706,Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4243 u86 86),Z7802,(R u1 Z16 1)⟩,⟨(R u84 Z948 84),(R (R Z5252 u86 86) u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2035,(R Z5652 u96 96),Z2035,Z2035⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z6873 u68 68),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4462 u96 96),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u84 Z1227 84),(R (R Z5342 u90 90) u96 96),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z5763,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3498,(R Z7072 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z460,Z4721,Z460,Z460⟩,⟨Z1597,(R Z5416 u90 90),Z1597,Z1597⟩,⟨(R u116 Z2646 116),Z5858,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3666,Z7231,Z3666,Z3666⟩⟩,⟨⟨(R u7 Z719 7),Z4857,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5526 u93 93) u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2873,(R Z6756 u68 68),Z2873,Z2873⟩,⟨Z3858,Z7469,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4288 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1028,(R Z5271 u86 86),Z1028,Z1028⟩,⟨Z2072,(R (R Z5674 u100 100) u107 107),Z2072,Z2072⟩,⟨Z3327,Z6903,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z326 71),Z4530,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1352,(R (R Z5361 u90 90) u100 100),Z1352,Z1352⟩,⟨(R u111 (R Z2453 u107 107) 111),Z5783,(R u111 (R Z2453 u107 107) 111),(R u111 (R Z2453 u107 107) 111)⟩,⟨Z3545,Z7107,Z3545,Z3545⟩⟩,⟨⟨Z515,(R Z4783 u86 86),Z515,Z515⟩,⟨(R u1 Z1674 1),(R Z5452 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6001 u68 68),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3716,Z7272,Z3716,Z3716⟩⟩,⟨⟨Z777,Z4884,Z777,Z777⟩,⟨Z1894,(R Z5570 u93 93),Z1894,Z1894⟩,⟨(R u57 Z2935 57),(R Z6785 u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3880,Z7580,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4361,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5290 u86 86),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2117 121),(R Z5695 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3376,Z6941,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z342 7),(R Z4602 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1386,(R Z5381 u90 90),Z1386,Z1386⟩,⟨(R u121 Z2535 121),(R Z5806 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3591,Z7145,Z3591,Z3591⟩⟩,⟨⟨Z573,Z4808,Z573,Z573⟩,⟨Z1723,(R Z5480 u107 107),Z1723,Z1723⟩,⟨Z2764,(R Z6715 u68 68),Z2764,Z2764⟩,⟨Z3778,(R Z7355 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z5196 u86 86) u90 90) u100 100),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1928,(R (R Z5593 u96 96) u100 100),Z1928,Z1928⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6811 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z3967,(R Z7633 u28 28),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4403 u93 93),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u71 Z1165 71),(R Z5311 u86 86),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z5719 u107 107),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3427,(R Z6995 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z401 1),Z4654,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5398 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u116 Z2602 116),Z5837,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3632,(R Z7192 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u78 Z632 78),(R Z4833 u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1762 u100 100),Z5500,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2850,(R Z6735 u68 68),Z2850,Z2850⟩,⟨Z3824,Z7427,Z3824,Z3824⟩⟩,⟨⟨Z881,(R (R Z5225 u86 86) u93 93),Z881,Z881⟩,⟨(R u7 Z1984 7),(R Z5629 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3046 121),(R (R Z6839 u28 28) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4039,Z7713,Z4039,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4251 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z998 84),(R (R Z5256 u86 86) u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2044,(R Z5657 u100 100),Z2044,Z2044⟩,⟨(R u111 Z3256 111),Z6887,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4474 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1242 57),(R (R Z5348 u90 90) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u111 Z2336 111),Z5768,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3505,Z7081,Z3505,Z3505⟩⟩,⟨⟨(R u78 Z473 78),Z4727,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5424 u93 93),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2651,Z5862,Z2651,Z2651⟩,⟨Z3675,Z7241,Z3675,Z3675⟩⟩,⟨⟨(R u71 Z739 71),Z4865,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1825,(R Z5540 u93 93),Z1825,Z1825⟩,⟨Z2878,(R Z6763 u68 68),Z2878,Z2878⟩,⟨Z3862,(R Z7502 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4303 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1049,(R Z5276 u86 86),Z1049,Z1049⟩,⟨(R Z2079 u100 100),(R (R Z5679 u100 100) u107 107),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3335,Z6910,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z330 71),Z4545,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1361,(R Z5368 u90 90),Z1361,Z1361⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5787,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3550,Z7120,Z3550,Z3550⟩⟩,⟨⟨Z525,(R (R Z4790 u90 90) u107 107),Z525,Z525⟩,⟨(R u65 Z1692 65),Z5467,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6149,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3722,Z7299,Z3722,Z3722⟩⟩,⟨⟨(R Z782 u14 14),Z4890,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1900,(R Z5576 u93 93),Z1900,Z1900⟩,⟨(R u57 Z2941 57),(R Z6792 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3884,(R Z7590 u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4371 u93 93) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5297 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2131 u107 107),(R Z5699 u100 100),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3384,Z6963,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z363 71),(R Z4614 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1390,(R (R Z5385 u90 90) u107 107),Z1390,Z1390⟩,⟨(R u121 Z2544 121),(R Z5816 u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3606,Z7152,Z3606,Z3606⟩⟩,⟨⟨(R u108 Z582 108),(R (R Z4813 u93 93) u96 96),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1734,Z5485,Z1734,Z1734⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6719 u68 68),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3784,Z7378,Z3784,Z3784⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5202 u86 86) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5606 u96 96),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3018,(R Z6818 u68 68),Z3018,Z3018⟩,⟨(R Z3995 u93 93),(R Z7651 u28 28),(R Z3995 u93 93),(R Z3995 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4414 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5322 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2280 108),Z5738,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3445,Z7003,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z422 65),Z4666,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1554,(R Z5404 u90 90),Z1554,Z1554⟩,⟨Z2626,Z5842,Z2626,Z2626⟩,⟨Z3644,Z7202,Z3644,Z3644⟩⟩,⟨⟨(R u78 Z683 78),(R Z4838 u100 100),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1768,Z5505,Z1768,Z1768⟩,⟨Z2855,(R Z6740 u68 68),Z2855,Z2855⟩,⟨Z3828,Z7439,Z3828,Z3828⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5233 u86 86) u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1996 7),(R Z5633 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),(R (R Z6843 u28 28) u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4195 u86 86),(R Z7741 u28 28),(R Z4195 u86 86),(R Z4195 u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4210 u86 86),(R Z7749 u28 28),(R u1 Z6 1)⟩,⟨Z928,(R (R Z5245 u86 86) u96 96),Z928,Z928⟩,⟨(R u71 Z2016 71),(R Z5641 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z6851 u68 68),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4423 u96 96) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1197,(R (R Z5332 u90 90) u93 93),Z1197,Z1197⟩,⟨(R u108 (R (R Z2290 u100 100) u107 107) 108),Z5750,(R u108 (R (R Z2290 u100 100) u107 107) 108),(R u108 (R (R Z2290 u100 100) u107 107) 108)⟩,⟨Z3471,Z7046,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z431 65),Z4686,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1559,(R Z5409 u90 90),Z1559,Z1559⟩,⟨(R Z2635 u52 52),Z5851,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3653,Z7210,Z3653,Z3653⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R Z4847 u100 100),(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨Z1787,(R (R Z5514 u93 93) u96 96),Z1787,Z1787⟩,⟨Z2863,(R Z6748 u68 68),Z2863,Z2863⟩,⟨Z3833,(R Z7452 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4267 u90 90) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1007 84),(R Z5262 u86 86),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2053,(R Z5665 u100 100),Z2053,Z2053⟩,⟨Z3319,Z6892,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z318 71),(R Z4498 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R Z5354 u90 90) u100 100) u107 107),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u111 Z2441 111),Z5776,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3522,Z7096,Z3522,Z3522⟩⟩,⟨⟨Z493,(R (R Z4775 u86 86) u107 107),Z493,Z493⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5433 u96 96),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2658,Z5868,Z2658,Z2658⟩,⟨Z3696,(R Z7251 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u71 Z748 71),(R Z4873 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5552 u93 93) u107 107),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6773 u68 68),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨Z3873,(R Z7524 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4311 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5282 u86 86) u107 107),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u57 Z2086 57),(R Z5686 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3353,Z6932,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z335 7),Z4567,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1373,(R Z5374 u90 90),Z1373,Z1373⟩,⟨Z2507,(R Z5795 u107 107),Z2507,Z2507⟩,⟨Z3570,(R Z7129 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R Z544 u107 107),(R Z4795 u90 90),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u65 Z1701 65),Z5472,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6469,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3758,(R Z7333 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u78 Z797 78),Z4897,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1914,(R Z5585 u93 93),Z1914,Z1914⟩,⟨(R u121 Z2955 121),(R Z6797 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3915,Z7606,Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4383 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5303 u86 86),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5704 u100 100),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3412,Z6976,Z3412,Z3412⟩⟩,⟨⟨(R Z386 u68 68),Z4642,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u84 Z1429 84),(R Z5391 u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2560,Z5823,Z2560,Z2560⟩,⟨Z3614,Z7166,Z3614,Z3614⟩⟩,⟨⟨Z599,(R Z4820 u93 93),Z599,Z599⟩,⟨Z1755,Z5492,Z1755,Z1755⟩,⟨Z2830,(R Z6725 u68 68),Z2830,Z2830⟩,⟨Z3803,Z7404,Z3803,Z3803⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5207 u86 86) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5616 u96 96),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z3029 57),(R (R Z6829 u28 28) u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4014 u107 107),(R Z7692 u28 28),(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4226 u86 86),Z7777,(R u1 Z13 1)⟩,⟨(R Z942 u20 20),(R (R (R Z5249 u86 86) u100 100) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2022 71),(R Z5646 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3211,(R Z6864 u68 68),Z3211,Z3211⟩⟩,⟨⟨Z270,(R Z4455 u96 96),Z270,Z270⟩,⟨(R Z1205 u20 20),(R (R Z5337 u90 90) u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2295,(R Z5758 u107 107),Z2295,Z2295⟩,⟨Z3489,Z7061,Z3489,Z3489⟩⟩,⟨⟨Z450,Z4706,Z450,Z450⟩,⟨Z1566,(R Z5413 u90 90),Z1566,Z1566⟩,⟨(R u116 Z2643 116),Z5855,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3661,Z7227,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z710 7),Z4853,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5522 u93 93) u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2868,(R Z6752 u68 68),Z2868,Z2868⟩,⟨Z3840,Z7463,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4282 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R (R Z5268 u86 86) u107 107),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z2059,(R Z5669 u100 100),Z2059,Z2059⟩,⟨Z3324,Z6896,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z322 71),(R Z4518 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1312 u28 28),(R (R Z5358 u90 90) u100 100),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u111 (R Z2450 u107 107) 111),Z5780,(R u111 (R Z2450 u107 107) 111),(R u111 (R Z2450 u107 107) 111)⟩,⟨Z3530,Z7101,Z3530,Z3530⟩⟩,⟨⟨Z509,(R Z4779 u86 86),Z509,Z509⟩,⟨(R u1 Z1663 1),(R Z5438 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2694 116),(R Z5957 u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3712,Z7265,Z3712,Z3712⟩⟩,⟨⟨Z764,Z4881,Z764,Z764⟩,⟨Z1879,(R Z5565 u93 93),Z1879,Z1879⟩,⟨(R u116 Z2923 116),(R Z6782 u68 68),(R u116 Z2923 116),(R u116 Z2923 116)⟩,⟨Z3877,(R Z7568 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4334 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,(R Z5286 u86 86),Z1088,Z1088⟩,⟨(R u57 Z2099 57),(R Z5691 u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3372,Z6938,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z339 7),Z4582,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1379,(R Z5378 u90 90),Z1379,Z1379⟩,⟨(R u57 Z2518 57),(R Z5802 u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3578,(R Z7136 u28 28),Z3578,Z3578⟩⟩,⟨⟨Z548,(R Z4799 u93 93),Z548,Z548⟩,⟨Z1712,(R Z5477 u107 107),Z1712,Z1712⟩,⟨Z2757,Z6633,Z2757,Z2757⟩,⟨Z3763,Z7342,Z3763,Z3763⟩⟩,⟨⟨Z811,Z4902,Z811,Z811⟩,⟨Z1923,(R (R (R Z5589 u96 96) u100 100) u107 107),Z1923,Z1923⟩,⟨(R u121 Z2962 121),(R (R Z6808 u28 28) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z3947,Z7613,Z3947,Z3947⟩⟩⟩,⟨⟨⟨Z163,(R Z4391 u93 93),Z163,Z163⟩,⟨(R u71 Z1158 71),(R Z5308 u86 86),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5711,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3422,(R Z6992 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z395 1),Z4650,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1461,(R Z5395 u90 90),Z1461,Z1461⟩,⟨(R (R Z2586 u52 52) u54 54),Z5831,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3618,Z7188,Z3618,Z3618⟩⟩,⟨⟨(R Z623 u14 14),(R (R Z4826 u96 96) u100 100),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R Z1759 u100 100),Z5497,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2837,(R Z6732 u68 68),Z2837,Z2837⟩,⟨Z3820,Z7415,Z3820,Z3820⟩⟩,⟨⟨Z864,(R Z5221 u86 86),Z864,Z864⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5625 u96 96),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z3033 57),(R Z6833 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4027,Z7707,Z4027,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4245 u86 86),Z7826,(R u1 Z17 1)⟩,⟨(R u84 Z950 84),(R (R Z5253 u86 86) u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2036,(R Z5653 u100 100),Z2036,Z2036⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z6884,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4464 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R (R Z5343 u90 90) u96 96) u107 107),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5765,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3500,Z7075,Z3500,Z3500⟩⟩,⟨⟨(R Z461 u14 14),Z4722,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1598,(R Z5417 u90 90),Z1598,Z1598⟩,⟨(R u116 Z2647 116),Z5859,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3668,Z7233,Z3668,Z3668⟩⟩,⟨⟨(R u7 Z722 7),Z4858,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1817 u107 107),(R (R Z5527 u93 93) u100 100),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2874,(R Z6757 u68 68),Z2874,Z2874⟩,⟨Z3859,Z7473,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4291 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1032,(R Z5272 u86 86),Z1032,Z1032⟩,⟨Z2076,(R (R Z5675 u100 100) u107 107),Z2076,Z2076⟩,⟨Z3328,Z6904,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z327 71),Z4534,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1355,(R (R Z5362 u90 90) u100 100),Z1355,Z1355⟩,⟨Z2454,Z5784,Z2454,Z2454⟩,⟨Z3546,(R Z7108 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z518,(R (R Z4787 u90 90) u100 100),Z518,Z518⟩,⟨(R u1 Z1675 1),Z5460,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6009 u68 68),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3718,Z7273,Z3718,Z3718⟩⟩,⟨⟨Z778,Z4886,Z778,Z778⟩,⟨Z1895,(R Z5571 u93 93),Z1895,Z1895⟩,⟨(R u57 Z2936 57),(R Z6786 u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3881,Z7581,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4362,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5291 u86 86),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2119 121),(R Z5696 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3378,(R Z6949 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z343 7),(R Z4610 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1387,(R (R Z5382 u90 90) u107 107),Z1387,Z1387⟩,⟨(R u121 Z2538 121),(R Z5809 u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3593,Z7146,Z3593,Z3593⟩⟩,⟨⟨(R u108 Z576 108),Z4810,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1724,Z5481,Z1724,Z1724⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6716 u68 68),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3780,(R Z7356 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5197 u86 86) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1931,(R (R Z5595 u96 96) u100 100),Z1931,Z1931⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6812 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z3983 u86 86),(R Z7644 u28 28),(R Z3983 u86 86),(R Z3983 u86 86)⟩⟩⟩,⟨⟨⟨Z194,(R Z4407 u93 93),Z194,Z194⟩,⟨(R u71 Z1167 71),(R Z5312 u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z5723 u107 107),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3428,(R Z6996 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z402 1),Z4658,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5399 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2611 u118 118) u122 122),Z5838,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3633,Z7194,Z3633,Z3633⟩⟩,⟨⟨(R Z651 u93 93),(R Z4835 u96 96),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1764 u100 100),Z5501,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2851,(R Z6737 u68 68),Z2851,Z2851⟩,⟨Z3825,(R Z7434 u28 28),Z3825,Z3825⟩⟩,⟨⟨Z882,(R (R Z5227 u86 86) u93 93),Z882,Z882⟩,⟨(R u7 Z1987 7),(R Z5630 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3048 121),(R (R Z6840 u28 28) u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨Z4042,(R Z7734 u28 28),Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4258 u90 90) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5257 u86 86) u100 100),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z2047,(R Z5658 u100 100),Z2047,Z2047⟩,⟨(R u111 Z3257 111),Z6888,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4478 u100 100) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1244 57),(R (R Z5349 u90 90) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5771,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3506,(R Z7085 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u78 Z477 78),Z4730,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5425 u93 93),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2652,Z5864,Z2652,Z2652⟩,⟨Z3677,Z7243,Z3677,Z3677⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z4866,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1831,(R Z5544 u93 93),Z1831,Z1831⟩,⟨Z2888,(R Z6764 u68 68),Z2888,Z2888⟩,⟨Z3863,Z7505,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4306 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1062,(R (R Z5277 u86 86) u107 107),Z1062,Z1062⟩,⟨Z2080,(R Z5681 u100 100),Z2080,Z2080⟩,⟨Z3339,Z6912,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z331 71),Z4546,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1363 u28 28),(R Z5370 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u111 (R u108 Z2485 108) 111),Z5788,(R u111 (R u108 Z2485 108) 111),(R u111 (R u108 Z2485 108) 111)⟩,⟨Z3563,Z7122,Z3563,Z3563⟩⟩,⟨⟨Z531,(R Z4791 u90 90),Z531,Z531⟩,⟨(R u65 Z1694 65),Z5468,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6213,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3733,Z7313,Z3733,Z3733⟩⟩,⟨⟨Z783,Z4891,Z783,Z783⟩,⟨Z1902,(R Z5579 u93 93),Z1902,Z1902⟩,⟨(R u57 Z2945 57),(R Z6793 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3885,(R Z7591 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4374 u93 93) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5298 u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,(R Z5700 u100 100),Z2136,Z2136⟩,⟨Z3385,Z6964,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z364 71),(R Z4616 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1391,(R (R Z5386 u90 90) u107 107),Z1391,Z1391⟩,⟨(R u121 Z2548 121),Z5818,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,Z7153,Z3609,Z3609⟩⟩,⟨⟨(R u108 Z585 108),(R (R Z4814 u93 93) u100 100),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1735,Z5486,Z1735,Z1735⟩,⟨(R Z2771 u125 125),(R Z6720 u68 68),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3786,Z7398,Z3786,Z3786⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5203 u86 86) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1951,(R Z5610 u96 96),Z1951,Z1951⟩,⟨(R u57 Z3019 57),(R (R Z6819 u28 28) u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z3998 u96 96),Z7653,(R Z3998 u96 96),(R Z3998 u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4415 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5323 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2281 108),Z5740,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3446,Z7009,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z424 65),Z4669,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1555,(R Z5405 u90 90),Z1555,Z1555⟩,⟨Z2629,Z5844,Z2629,Z2629⟩,⟨Z3645,Z7203,Z3645,Z3645⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R Z4839 u100 100),(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨Z1770,Z5506,Z1770,Z1770⟩,⟨Z2856,(R Z6741 u68 68),Z2856,Z2856⟩,⟨Z3829,(R Z7444 u28 28),Z3829,Z3829⟩⟩,⟨⟨(R u84 Z894 84),(R (R Z5234 u86 86) u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u71 Z2007 71),(R Z5636 u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3071,(R (R Z6847 u28 28) u68 68),Z3071,Z3071⟩,⟨(R (R Z4199 u86 86) u93 93),(R Z7742 u28 28),(R (R Z4199 u86 86) u93 93),(R (R Z4199 u86 86) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4215 u86 86),(R Z7753 u28 28),(R u1 Z7 1)⟩,⟨Z932,(R (R Z5246 u86 86) u96 96),Z932,Z932⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5642 u96 96),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z6856 u68 68),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨Z247,(R Z4440 u96 96),Z247,Z247⟩,⟨Z1198,(R (R Z5333 u90 90) u93 93),Z1198,Z1198⟩,⟨(R u108 (R (R Z2292 u100 100) u107 107) 108),Z5752,(R u108 (R (R Z2292 u100 100) u107 107) 108),(R u108 (R (R Z2292 u100 100) u107 107) 108)⟩,⟨Z3472,Z7047,Z3472,Z3472⟩⟩,⟨⟨Z436,Z4688,Z436,Z436⟩,⟨Z1560,(R Z5410 u90 90),Z1560,Z1560⟩,⟨(R Z2637 u52 52),Z5852,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3654,(R Z7217 u28 28),Z3654,Z3654⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4848 u100 100),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1788,(R (R Z5515 u93 93) u96 96),Z1788,Z1788⟩,⟨Z2864,(R Z6749 u68 68),Z2864,Z2864⟩,⟨Z3835,Z7456,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4270 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5263 u86 86),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z2054,(R Z5666 u100 100),Z2054,Z2054⟩,⟨Z3320,Z6893,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z319 71),(R Z4502 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1296,(R (R Z5355 u90 90) u100 100),Z1296,Z1296⟩,⟨(R u111 Z2443 111),Z5777,(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3524,(R Z7097 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z499,(R Z4776 u86 86),Z499,Z499⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5435 u96 96),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2659,Z5869,Z2659,Z2659⟩,⟨Z3707,(R Z7252 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z4875 u107 107),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1871,(R (R Z5557 u93 93) u107 107),Z1871,Z1871⟩,⟨(R u116 Z2910 116),(R Z6774 u68 68),(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨Z3874,(R Z7526 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4315 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,(R (R Z5283 u86 86) u107 107),Z1077,Z1077⟩,⟨(R u57 Z2089 57),(R Z5687 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3355,Z6933,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z336 7),Z4570,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1374,(R Z5375 u90 90),Z1374,Z1374⟩,⟨(R u57 Z2509 57),(R Z5796 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,(R Z7130 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R Z545 u107 107),(R Z4796 u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u65 Z1703 65),(R Z5474 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6493 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3759,Z7334,Z3759,Z3759⟩⟩,⟨⟨(R u78 Z799 78),Z4899,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1919,(R Z5586 u93 93),Z1919,Z1919⟩,⟨(R u121 Z2956 121),(R Z6801 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z3927 u100 100),Z7607,(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4386 u93 93) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5304 u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2164 108),(R Z5705 u100 100),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3413,(R Z6982 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z387,Z4644,Z387,Z387⟩,⟨Z1430,(R Z5392 u90 90),Z1430,Z1430⟩,⟨(R (R Z2581 u52 52) u54 54),Z5825,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3615,Z7176,Z3615,Z3615⟩⟩,⟨⟨Z615,(R Z4823 u93 93),Z615,Z615⟩,⟨Z1756,Z5493,Z1756,Z1756⟩,⟨Z2831,(R Z6726 u68 68),Z2831,Z2831⟩,⟨Z3805,Z7406,Z3805,Z3805⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5208 u86 86) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1973 u118 118),(R (R Z5617 u96 96) u107 107),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3030 57),(R Z6830 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z4018,(R Z7696 u28 28),Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4227 u86 86),Z7781,(R u1 Z14 1)⟩,⟨Z943,(R (R Z5250 u86 86) u100 100),Z943,Z943⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z5648 u96 96),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z6868 u68 68),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4458 u96 96),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1207 u20 20),(R (R Z5338 u90 90) u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2313,(R Z5759 u107 107),Z2313,Z2313⟩,⟨Z3491,Z7070,Z3491,Z3491⟩⟩,⟨⟨Z454,Z4711,Z454,Z454⟩,⟨Z1578,(R Z5414 u90 90),Z1578,Z1578⟩,⟨(R u116 Z2644 116),Z5856,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3663,(R Z7228 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z713 7),Z4854,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1814 u100 100),(R (R (R Z5523 u93 93) u100 100) u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2869,(R Z6753 u68 68),Z2869,Z2869⟩,⟨Z3841,Z7467,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4283 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R Z5269 u86 86),Z1023,Z1023⟩,⟨Z2070,(R Z5670 u100 100),Z2070,Z2070⟩,⟨Z3325,Z6900,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z324 71),Z4526,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5359 u90 90) u100 100),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u111 Z2451 111),Z5781,(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3531,Z7102,Z3531,Z3531⟩⟩,⟨⟨Z512,(R Z4781 u86 86),Z512,Z512⟩,⟨(R u1 Z1666 1),(R Z5441 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z5969 u68 68),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3713,Z7267,Z3713,Z3713⟩⟩,⟨⟨Z768,Z4882,Z768,Z768⟩,⟨Z1885,(R Z5566 u93 93),Z1885,Z1885⟩,⟨(R (R Z2928 u118 118) u128 128),(R (R Z6783 u28 28) u68 68),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,⟨Z3878,Z7577,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4342,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5287 u86 86),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2100 57),(R Z5693 u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3373,Z6939,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z340 7),Z4584,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1381,(R Z5379 u90 90),Z1381,Z1381⟩,⟨(R u57 Z2521 57),(R Z5804 u107 107),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3579,Z7138,Z3579,Z3579⟩⟩,⟨⟨Z551,(R Z4800 u96 96),Z551,Z551⟩,⟨Z1714,(R Z5478 u107 107),Z1714,Z1714⟩,⟨Z2758,(R Z6713 u68 68),Z2758,Z2758⟩,⟨Z3775,(R Z7343 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u1 Z814 1),Z4903,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,(R (R Z5590 u96 96) u100 100),Z1924,Z1924⟩,⟨(R u121 Z2963 121),(R Z6809 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z3955,Z7617,Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4396 u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1161 71),(R Z5309 u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2204,Z5712,Z2204,Z2204⟩,⟨Z3424,(R Z6993 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z396 1),Z4651,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1464,(R Z5396 u90 90),Z1464,Z1464⟩,⟨(R u116 Z2589 116),Z5833,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3619,Z7189,Z3619,Z3619⟩⟩,⟨⟨Z625,(R Z4831 u96 96),Z625,Z625⟩,⟨(R Z1760 u100 100),Z5498,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2848,(R Z6733 u68 68),Z2848,Z2848⟩,⟨Z3821,Z7416,Z3821,Z3821⟩⟩,⟨⟨Z869,(R (R (R Z5222 u86 86) u93 93) u96 96),Z869,Z869⟩,⟨Z1977,(R Z5626 u96 96),Z1977,Z1977⟩,⟨(R u57 Z3034 57),(R Z6834 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4030,Z7711,Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4246 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z952 84),(R (R Z5254 u86 86) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2041,(R (R Z5654 u100 100) u107 107),Z2041,Z2041⟩,⟨(R u111 Z3254 111),Z6885,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4467 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1235,(R (R Z5346 u90 90) u96 96),Z1235,Z1235⟩,⟨(R u111 Z2332 111),Z5766,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3501,Z7076,Z3501,Z3501⟩⟩,⟨⟨(R Z462 u14 14),Z4724,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5420 u93 93),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u116 Z2648 116),Z5860,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3670,(R Z7238 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u71 Z733 71),Z4862,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1819,(R (R Z5529 u93 93) u100 100),Z1819,Z1819⟩,⟨Z2876,(R Z6758 u68 68),Z2876,Z2876⟩,⟨Z3860,Z7474,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z35,(R Z4295 u90 90),Z35,Z35⟩,⟨Z1041,(R Z5274 u86 86),Z1041,Z1041⟩,⟨(R Z2077 u100 100),(R (R Z5677 u100 100) u107 107),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3331,Z6905,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z328 71),Z4542,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1358,(R (R Z5364 u90 90) u107 107),Z1358,Z1358⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),Z5785,(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3547,Z7110,Z3547,Z3547⟩⟩,⟨⟨Z519,(R Z4788 u90 90),Z519,Z519⟩,⟨(R u1 Z1677 1),Z5462,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 Z2703 116),Z6029,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3719,Z7278,Z3719,Z3719⟩⟩,⟨⟨(R Z779 u14 14),Z4888,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1897,(R Z5572 u93 93),Z1897,Z1897⟩,⟨(R u57 Z2937 57),(R Z6787 u68 68),(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨Z3882,(R Z7588 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4364,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1129,(R Z5295 u86 86),Z1129,Z1129⟩,⟨(R u121 Z2126 121),(R Z5697 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3380,Z6960,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z344 7),(R Z4611 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1388,(R (R Z5383 u90 90) u107 107),Z1388,Z1388⟩,⟨(R u121 Z2541 121),(R Z5812 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3594,Z7147,Z3594,Z3594⟩⟩,⟨⟨Z578,Z4811,Z578,Z578⟩,⟨Z1726,Z5483,Z1726,Z1726⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6717 u68 68),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3782,(R Z7357 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5198 u86 86) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1937,(R (R Z5596 u96 96) u100 100),Z1937,Z1937⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6813 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z3986 u90 90),(R Z7645 u28 28),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4411 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5314 u90 90) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2213 u44 44),Z5730,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3441,(R Z7000 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z415 65),Z4662,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5401 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2613,Z5840,Z2613,Z2613⟩,⟨Z3635,Z7195,Z3635,Z3635⟩⟩,⟨⟨(R u78 Z679 78),(R Z4836 u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1765,Z5502,Z1765,Z1765⟩,⟨Z2852,(R (R Z6738 u28 28) u68 68),Z2852,Z2852⟩,⟨Z3826,Z7436,Z3826,Z3826⟩⟩,⟨⟨Z884,(R (R Z5228 u86 86) u93 93),Z884,Z884⟩,⟨(R u7 Z1990 7),(R Z5631 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3055 121),(R (R Z6841 u28 28) u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨Z4046,(R Z7736 u28 28),Z4046,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4259 u90 90) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1001 84),(R Z5258 u86 86),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2048,(R Z5660 u100 100),Z2048,Z2048⟩,⟨(R (R Z3259 u125 125) u128 128),Z6889,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4486 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),(R (R Z5350 u90 90) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2430 111),Z5772,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3517,Z7088,Z3517,Z3517⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4772 u86 86) u100 100),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1604 u96 96),(R Z5426 u93 93),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2655,Z5865,Z2655,Z2655⟩,⟨Z3689,(R Z7248 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u71 Z742 71),(R Z4868 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5545 u93 93),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z6769 u28 28) u68 68),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨Z3864,(R Z7512 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4307 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5278 u86 86) u107 107),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R Z2081 u100 100),(R Z5683 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3341,Z6916,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z332 71),Z4561,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1364 u28 28),(R Z5371 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u111 (R u108 Z2487 108) 111),(R Z5789 u107 107),(R u111 (R u108 Z2487 108) 111),(R u111 (R u108 Z2487 108) 111)⟩,⟨Z3564,Z7123,Z3564,Z3564⟩⟩,⟨⟨Z540,(R Z4792 u90 90),Z540,Z540⟩,⟨(R u65 Z1695 65),Z5469,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6245,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3735,Z7320,Z3735,Z3735⟩⟩,⟨⟨(R u78 Z785 78),Z4892,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1903,(R Z5580 u93 93),Z1903,Z1903⟩,⟨(R u57 Z2946 57),(R Z6794 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3886,(R Z7592 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4375 u93 93) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5300 u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5701 u100 100),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3386,Z6965,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z368 71),(R Z4618 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1392,(R (R Z5387 u90 90) u107 107),Z1392,Z1392⟩,⟨(R u121 Z2550 121),Z5820,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3610,Z7157,Z3610,Z3610⟩⟩,⟨⟨(R u108 Z588 108),(R Z4816 u93 93),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1743,Z5487,Z1743,Z1743⟩,⟨Z2825,(R (R Z6721 u28 28) u68 68),Z2825,Z2825⟩,⟨Z3787,Z7400,Z3787,Z3787⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5204 u86 86) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1954,(R Z5611 u96 96),Z1954,Z1954⟩,⟨(R u57 Z3020 57),(R Z6821 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z3999 u96 96),Z7668,(R Z3999 u96 96),(R Z3999 u96 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4416 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5325 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2284 108),Z5741,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3447,Z7041,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z427 65),Z4670,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1556,(R Z5406 u90 90),Z1556,Z1556⟩,⟨Z2632,Z5846,Z2632,Z2632⟩,⟨Z3647,Z7204,Z3647,Z3647⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R Z4842 u100 100),(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨Z1771,Z5507,Z1771,Z1771⟩,⟨Z2859,(R Z6742 u68 68),Z2859,Z2859⟩,⟨Z3830,(R Z7445 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R u84 Z906 84),(R (R (R Z5235 u86 86) u96 96) u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u71 Z2010 71),(R Z5637 u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z6848 u68 68),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,⟨(R (R Z4203 u86 86) u96 96),(R Z7743 u28 28),(R (R Z4203 u86 86) u96 96),(R (R Z4203 u86 86) u96 96)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29955 ok29955)
