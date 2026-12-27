import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s29023 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11543863324) (lf 693636811892932630) (lf 155653)) (node (lf 6644080675) (lf 15436284006) (lf 6644080675) (lf 6644080675)) (node (lf 57729796874309) (lf 8043645209526441345082) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449747505) (lf 16442900502) (lf 7449747505) (lf 7449747505))) (node (node (lf 106507) (lf 100064014286859) (lf 107762877497376) (lf 106507)) (node (lf 783720904639398026) (lf 136353133035548) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436416017) (lf 954868682575216704) (lf 5436416017) (lf 5436416017)) (node (lf 2007261) (lf 1130514568285077542) (lf 2007261) (lf 2007261))) (node (node (lf 10134659219) (lf 1008926172627337306) (lf 127556100358206) (lf 10134659219)) (node (lf 1387137825643986964) (lf 16644407416) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12691900403601495457864) (lf 126457528434790) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3277089) (lf 134704133767248) (lf 3277089) (lf 3277089))) (node (node (lf 85232590957989897410068490) (lf 1035927980054724662) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96111964126363120197550110) (lf 1117018063994028084) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 141302345375905) (lf 1867902) (lf 141302345375905) (lf 141302345375905)) (node (lf 3490139) (lf 675616915825278988) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1204363) (lf 1138716) (lf 882787996242837526) (lf 1204363)) (node (lf 15369281699) (lf 981883680853491740) (lf 15369281699) (lf 15369281699)) (node (lf 114362699776136) (lf 13691732026) (lf 114362699776136) (lf 114362699776136)) (node (lf 2056439) (lf 16845586458) (lf 2056439) (lf 2056439))) (node (node (lf 918813498284261508) (lf 954868683179196480) (lf 8781442902787499622436) (lf 918813498284261508)) (node (lf 846773498580123788) (lf 15033171996) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5839167571) (lf 136352327729216) (lf 5839167571) (lf 5839167571)) (node (lf 3219847) (lf 1103509463463952426) (lf 3219847) (lf 3219847))) (node (node (lf 10182981059645083369476) (lf 1867915) (lf 127556905664586) (lf 10182981059645083369476)) (node (lf 93696104730988573316399126) (lf 7822257255745224917044) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101305051) (lf 1035953272848695380) (lf 15101305051) (lf 15101305051)) (node (lf 3211569) (lf 630578720528236552) (lf 3211569) (lf 3211569))) (node (node (lf 1279039888305586188) (lf 1035933477612863552) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 175926222913568) (lf 9150422830154240180278) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108474425541) (lf 1103478674856214536) (lf 128108474425541) (lf 128108474425541)) (node (lf 3482023) (lf 104463000387596) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 819754097288069172) (lf 7010528444612839030810) (lf 4630683653)) (node (lf 15503515811) (lf 864793387331960860) (lf 15503515811) (lf 15503515811)) (node (lf 981897982089117834) (lf 9150566947541339553850) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8523817079) (lf 1130517866417356832) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433735) (lf 1008916276754251848) (lf 122056931524646) (lf 1433735)) (node (lf 12819243183) (lf 981884785868357686) (lf 12819243183) (lf 12819243183)) (node (lf 1531272257522515988) (lf 981894678385999944) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3178765) (lf 16845881406) (lf 3178765) (lf 3178765))) (node (node (lf 10256777031044682629126) (lf 102264782405660) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16711590041) (lf 864790092957876276) (lf 16711590041) (lf 16711590041)) (node (lf 69825364451359) (lf 15302574166) (lf 69825364451359) (lf 69825364451359)) (node (lf 3506491) (lf 738665111585325064) (lf 3506491) (lf 3506491))) (node (node (lf 10671579287) (lf 15302492312) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 125358017265718) (lf 15235326147) (lf 15235326147)) (node (lf 1108013067185963174) (lf 1130491476795719692) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3383707) (lf 84672327663636) (lf 3383707) (lf 3383707)))) (node (node (node (lf 319495) (lf 98964502642699) (lf 738678305724858400) (lf 319495)) (node (lf 1351817) (lf 12885426204) (lf 1351817) (lf 1351817)) (node (lf 6376005711) (lf 8043681241621995257920) (lf 6376005711) (lf 6376005711)) (node (lf 1693419988264484952) (lf 16845668388) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5436219409) (lf 981901276328181844) (lf 882802289893998640) (lf 5436219409)) (node (lf 864788446912544912) (lf 136353133461624) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1108007568553951382) (lf 116561923784788) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227927) (lf 16845979722) (lf 3227927) (lf 3227927))) (node (node (lf 88520954929289) (lf 837768496938434612) (lf 88520954929289) (lf 88520954929289)) (node (lf 9224227824150620029082) (lf 8265096207105371308084) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008928926440472734) (lf 1035947769519194202) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3457353) (lf 882780299661443080) (lf 3457353) (lf 3457353))) (node (node (lf 87046201075363972919820304) (lf 14362542166) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 112713432342661) (lf 981884782781349942) (lf 112713432342661) (lf 112713432342661)) (node (lf 16712016073) (lf 1103473178103300116) (lf 16712016073) (lf 16712016073)) (node (lf 100065759813686) (lf 104463537258516) (lf 100065759813686) (lf 100065759813686))))) (node (node (node (node (lf 286739) (lf 100059182235659) (lf 720658409657204758) (lf 286739)) (node (lf 11208532131) (lf 1245310) (lf 11208532131) (lf 11208532131)) (node (lf 57729259970569) (lf 105565599039546) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047094321) (lf 134700241453078) (lf 7047094321) (lf 7047094321))) (node (node (lf 1155211) (lf 900822189384204346) (lf 10738139168) (lf 1155211)) (node (lf 97318390292645) (lf 125358553333788) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573321) (lf 1026940574693539904) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826975227999) (lf 137999850078246) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10403111059) (lf 119855828156506) (lf 8191291221909447508030) (lf 10403111059)) (node (lf 169328347742228) (lf 7379517383576880857140) (lf 169328347742228) (lf 169328347742228)) (node (lf 1558297154224275530) (lf 1026938377012428884) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3309861) (lf 1130534362313244752) (lf 3309861) (lf 3309861))) (node (node (lf 837756402512576650) (lf 900822190256619578) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911309471) (lf 12080627764) (lf 105015911309471) (lf 105015911309471)) (node (lf 9445746397716005126304) (lf 16644030584) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3318163) (lf 693631314334793740) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 8455946251) (lf 122055857782806) (lf 1597587)) (node (lf 15369347237) (lf 1116991671687872540) (lf 15369347237) (lf 15369347237)) (node (lf 1044949476249731208) (lf 8265096210403906191418) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2056419) (lf 1130534358689366042) (lf 2056419) (lf 2056419))) (node (node (lf 385041) (lf 1008911876090232839) (lf 11006574628) (lf 385041)) (node (lf 3288719403) (lf 136354743648284) (lf 3288719403) (lf 3288719403)) (node (lf 14430150867) (lf 1117004871196672072) (lf 14430150867) (lf 14430150867)) (node (lf 3318163) (lf 1130511270421233712) (lf 3318163) (lf 3318163))) (node (node (lf 99516071190661) (lf 15435874315) (lf 14898937944) (lf 99516071190661)) (node (lf 12282290327) (lf 102266661453876) (lf 12282290327) (lf 12282290327)) (node (lf 15101305037) (lf 126458065109076) (lf 15101305037) (lf 15101305037)) (node (lf 3375413) (lf 81372987424776) (lf 3375413) (lf 3375413))) (node (node (lf 4228128799) (lf 112163609051208) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 7896071254737473241142) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099005867797004452) (lf 16442785800) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3252619) (lf 111060070252556) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074084997) (lf 963869285364187188) (lf 7231979445490303877146) (lf 11074084997)) (node (lf 127005875298467) (lf 981886979388424220) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713566560397) (lf 9150593969139103825978) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800679) (lf 1103509462792863776) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695919) (lf 1117002667811340360) (lf 8781695105466144456742) (lf 1695919)) (node (lf 16040452267) (lf 112162669690938) (lf 16040452267) (lf 16040452267)) (node (lf 121510330671253) (lf 1008916276150272072) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293453) (lf 138001460691006) (lf 3293453) (lf 3293453))) (node (node (lf 118208171548823) (lf 119856968712220) (lf 118208171548823) (lf 118208171548823)) (node (lf 2039961) (lf 8265042163909842763828) (lf 2039961) (lf 2039961)) (node (lf 105785658228184424395685918) (lf 9150621006130030886998) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277119) (lf 6494019600652427411464) (lf 3277119) (lf 3277119))) (node (node (lf 14966579351) (lf 13691453566) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 8265096208204882935862) (lf 1613893) (lf 1613893)) (node (lf 8121032807) (lf 1103478675124649996) (lf 8121032807) (lf 8121032807)) (node (lf 3539327) (lf 7010483405318030360596) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1122313) (lf 112162400952374) (lf 93469226123296) (lf 1122313)) (node (lf 1908873) (lf 963880277192015900) (lf 1908873) (lf 1908873)) (node (lf 7449862223) (lf 9150485886046581620800) (lf 7449862223) (lf 7449862223)) (node (lf 17249018103) (lf 1103509463061299236) (lf 17249018103) (lf 17249018103))) (node (node (lf 14026940557) (lf 1117009264881107028) (lf 127555160834096) (lf 14026940557)) (node (lf 3959873587) (lf 14228488276) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 14631403610) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195163) (lf 2056280) (lf 3195163) (lf 3195163))) (node (node (lf 10805780629) (lf 1008905282778824756) (lf 10805780629) (lf 10805780629)) (node (lf 12953559227) (lf 1026938374864945204) (lf 12953559227) (lf 12953559227)) (node (lf 53332690018337) (lf 1035953273654001760) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244369) (lf 122054918258696) (lf 3244369) (lf 3244369))) (node (node (lf 123708011454623) (lf 14630977626) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377247941) (lf 1008906380545622070) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523735119) (lf 16442884116) (lf 8523735119) (lf 8523735119)) (node (lf 116558434197588) (lf 107762072190996) (lf 116558434197588) (lf 116558434197588))))) (node (node (node (node (lf 1106053) (lf 117656804573212) (lf 747680007421476886) (lf 1106053)) (node (lf 11476983971) (lf 1409052) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745161) (lf 8043681238323460374586) (lf 57730333745161) (lf 57730333745161)) (node (lf 811059) (lf 1103469879971020826) (lf 811059) (lf 811059))) (node (node (lf 1155085) (lf 981886982408585274) (lf 936836689329520672) (lf 1155085)) (node (lf 95119232770189) (lf 1008923970718318620) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085524113) (lf 1026943873228472384) (lf 123709085524113) (lf 123709085524113)) (node (lf 1720444884563509310) (lf 1103478677137915946) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 7748434236364146507923) (lf 125359358738443) (lf 8781695118660283990078) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 8264961099116549947444) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12765570287405265141786) (lf 1026940576035717204) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260711) (lf 138004279394392) (lf 3260711) (lf 3260711))) (node (node (lf 8043618172539877081226) (lf 1008908581313708090) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 864796144299262110) (lf 918836590779252790) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6913024067) (lf 1103466580228128776) (lf 6913024067) (lf 6913024067)) (node (lf 3490145) (lf 720652912099065868) (lf 3490145) (lf 3490145)))) (node (node (node (lf 872488965) (lf 100067101990966) (lf 1044917583902081046) (lf 872488965)) (node (lf 8412526040113556504708) (lf 900819985864507420) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1486237360290619402) (lf 954865384040333370) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1859763) (lf 1130496975696117792) (lf 1859763) (lf 1859763))) (node (node (lf 1187975) (lf 125357211574336) (lf 96768163708966) (lf 1187975)) (node (lf 3154468903) (lf 16643981340) (lf 3154468903) (lf 3154468903)) (node (lf 14698602707) (lf 116561655005256) (lf 14698602707) (lf 14698602707)) (node (lf 3547567) (lf 1103496269726875696) (lf 3547567) (lf 3547567))) (node (node (lf 810731505810817156) (lf 16643981323) (lf 130856782774366) (lf 810731505810817156)) (node (lf 12953510041) (lf 918839889179967540) (lf 12953510041) (lf 12953510041)) (node (lf 53332690034767) (lf 1117009264277127252) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522869) (lf 7010456377123196321800) (lf 3522869) (lf 3522869))) (node (node (lf 6375596059) (lf 1008916277895102536) (lf 6375596059) (lf 6375596059)) (node (lf 12953460897) (lf 8486367065097252634678) (lf 12953460897) (lf 12953460897)) (node (lf 1892455) (lf 1130517864806744072) (lf 1892455) (lf 1892455)) (node (lf 3449251) (lf 127552744914956) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 1035926879402246196) (lf 107762474844186) (lf 13221601413)) (node (lf 1368229) (lf 1116994970222805020) (lf 1368229) (lf 1368229)) (node (lf 121509793800333) (lf 125356808847418) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986798647) (lf 1103475378200330276) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731789) (lf 123158993305611) (lf 111062083518506) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 12886310976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002017000365523092) (lf 125357748371528) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260687) (lf 1103512763341062206) (lf 3260687) (lf 3260687))) (node (node (lf 6715326495144419672198) (lf 1245212) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1414164371814629418) (lf 9150485879449511854132) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025162959) (lf 8486511200076538052698) (lf 123710025162959) (lf 123710025162959)) (node (lf 3440961) (lf 792708307113869320) (lf 3440961) (lf 3440961))) (node (node (lf 35736342749213) (lf 125358553890900) (lf 35736342749213) (lf 35736342749213)) (node (lf 112713432342723) (lf 954863185017077814) (lf 112713432342723) (lf 112713432342723)) (node (lf 136904835916005) (lf 16845471756) (lf 136904835916005) (lf 136904835916005)) (node (lf 123154362793995) (lf 8560009907512451268628) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 1188989884648439812) (lf 981884783653765174) (lf 792721501253402656) (lf 1188989884648439812)) (node (lf 1342097980609806346) (lf 13422362652) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14966972619) (lf 13691781184) (lf 14966972619) (lf 14966972619)) (node (lf 2056411) (lf 1130496976098770982) (lf 2056411) (lf 2056411))) (node (node (lf 11879587985) (lf 1008923973335646294) (lf 1071953475720118320) (lf 11879587985)) (node (lf 12550856883) (lf 1117012565899018330) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769431) (lf 15034056800) (lf 66526963769431) (lf 66526963769431)) (node (lf 3375389) (lf 16443621486) (lf 3375389) (lf 3375389))) (node (node (lf 1269787) (lf 1116991673835913268) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 119858847760436) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315872) (lf 126458870415456) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490133) (lf 8191291192222633558024) (lf 3490133) (lf 3490133))) (node (node (lf 1008894837821472912) (lf 1035951069798908000) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8412670172896167502018) (lf 1035927978309894198) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040706222) (lf 1130531059751780372) (lf 16040706222) (lf 16040706222)) (node (lf 15302066311) (lf 122055723565076) (lf 15302066311) (lf 15302066311))))) (node (node (node (node (lf 1597573) (lf 123151744991239) (lf 855766398478565398) (lf 1597573)) (node (lf 1351717) (lf 864790088797028380) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 900822188511789114) (lf 114912455598217) (lf 114912455598217)) (node (lf 2056437) (lf 1130496975293464602) (lf 2056437) (lf 2056437))) (node (node (lf 1206980094170578948) (lf 12483387450) (lf 1071944679627096096) (lf 1206980094170578948)) (node (lf 103915728511117) (lf 125358956036124) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229322190992) (lf 15302393920) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303889002688) (lf 1130514568553513002) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 46731190509573) (lf 123154363039840) (lf 127556503011396) (lf 46731190509573)) (node (lf 65424633159703) (lf 819754096684089396) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956933029675210) (lf 1026943874570649684) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244331) (lf 1130534363252768862) (lf 3244331) (lf 3244331))) (node (node (lf 18143888187405) (lf 112163072180288) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 8264979114614571089974) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 1103472077786349576) (lf 15369789603) (lf 15369789603)) (node (lf 3457383) (lf 93467883945996) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1409392645) (lf 1409035) (lf 90170288537626) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 125356539822108) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8043708269824413548682) (lf 8265123232001670463546) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007269) (lf 1130511269347491872) (lf 2007269) (lf 2007269))) (node (node (lf 1302667) (lf 105562176995392) (lf 107763280150566) (lf 1302667)) (node (lf 7449468967) (lf 981883686356729908) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 1026938376207122504) (lf 14698569875) (lf 14698569875)) (node (lf 3227913) (lf 1103509463866605616) (lf 3227913) (lf 3227913))) (node (node (lf 954862087049461892) (lf 136348502573176) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16711606425) (lf 1026926280236859444) (lf 16711606425) (lf 16711606425)) (node (lf 69825498701903) (lf 981902374967394390) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522871) (lf 87970057289736) (lf 3522871) (lf 3522871))) (node (node (lf 10805829787) (lf 109961364357192) (lf 10805829787) (lf 10805829787)) (node (lf 6644342851) (lf 7822320307239519846454) (lf 6644342851) (lf 6644342851)) (node (lf 128108608643239) (lf 1130534357481406472) (lf 128108608643239) (lf 128108608643239)) (node (lf 3187075) (lf 82473304375316) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7231862348606289805445) (lf 12080734260) (lf 127553684439066) (lf 7231862348606289805445)) (node (lf 1368201) (lf 954868679756480540) (lf 1368201) (lf 1368201)) (node (lf 990904631520952460) (lf 12483280954) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577781975) (lf 1103486373316771876) (lf 16577781975) (lf 16577781975))) (node (node (lf 3288473609) (lf 136353133158520) (lf 130853293113386) (lf 3288473609)) (node (lf 1369129474381430800) (lf 1117002670294368328) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 52232775720983) (lf 13422805064) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195157) (lf 134703328460868) (lf 3195157) (lf 3195157))) (node (node (lf 7896026205551422750854) (lf 119858311397466) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105016045559963) (lf 13691682868) (lf 105016045559963) (lf 105016045559963)) (node (lf 1008928926708973774) (lf 15302606938) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3178821) (lf 8191210127429340741640) (lf 3178821) (lf 3178821))) (node (node (lf 53330676293649) (lf 116558434123860) (lf 53330676293649) (lf 53330676293649)) (node (lf 125907840311491) (lf 8265123229802647207990) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638257865) (lf 1103509461450686476) (lf 15638257865) (lf 15638257865)) (node (lf 10201686044) (lf 765693306419363860) (lf 10201686044) (lf 10201686044)))) (node (node (node (lf 13490069641) (lf 12214255627) (lf 7674701306558673305632) (lf 13490069641)) (node (lf 102816082665643) (lf 119860458373148) (lf 102816082665643) (lf 102816082665643)) (node (lf 53331750412361) (lf 8265096213702441074752) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056381) (lf 1130507971215212582) (lf 2056381) (lf 2056381))) (node (node (lf 1204243) (lf 1117010364392734806) (lf 111063425695806) (lf 1204243)) (node (lf 12550824083) (lf 1867948) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865737) (lf 1867980) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522845) (lf 1130525565817438282) (lf 3522845) (lf 3522845))) (node (node (lf 50031738740763) (lf 900819991233364022) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956079) (lf 123157382692916) (lf 69823350956079) (lf 69823350956079)) (node (lf 141302345490641) (lf 15436906598) (lf 141302345490641) (lf 141302345490641)) (node (lf 3342681) (lf 7010429357724455305228) (lf 3342681) (lf 3342681))) (node (node (lf 1008911880453030032) (lf 126459139260518) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8412670172895966150788) (lf 7379562422871689527354) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 909393) (lf 1130496975025029142) (lf 909393) (lf 909393)) (node (lf 10201653374) (lf 1044916484390453268) (lf 10201653374) (lf 10201653374)))))) (node (node (node (node (node (lf 286725) (lf 98965106622492) (lf 8191048005539336503318) (lf 286725)) (node (lf 2886000675) (lf 1117019161626607718) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 8265006138411358617658) (lf 44535120437257) (lf 44535120437257)) (node (lf 860241) (lf 16845553686) (lf 860241) (lf 860241))) (node (node (lf 221195) (lf 100064887291958) (lf 882793493800976416) (lf 221195)) (node (lf 837765199746654346) (lf 13691240476) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12396644407632502259728) (lf 117660629778496) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007229) (lf 1103496269055787046) (lf 2007229) (lf 2007229))) (node (node (lf 10403094675) (lf 125358956437594) (lf 130854635290686) (lf 10403094675)) (node (lf 169328347856932) (lf 1409150) (lf 169328347856932) (lf 169328347856932)) (node (lf 1794139) (lf 16644669560) (lf 1794139) (lf 1794139)) (node (lf 3178789) (lf 1130525566220091472) (lf 3178789) (lf 3178789))) (node (node (lf 102815008776339) (lf 12215058486) (lf 102815008776339) (lf 102815008776339)) (node (lf 96114251527134608588390430) (lf 125356406194228) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1153045214564942032) (lf 136354743697528) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3539291) (lf 7010456379322219577356) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1335435) (lf 136348502523932) (lf 111060741341206) (lf 1335435)) (node (lf 125905692565667) (lf 1008905279020367900) (lf 125905692565667) (lf 125905692565667)) (node (lf 1044949476249731208) (lf 1117004870257147962) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2023651) (lf 137999044771866) (lf 2023651) (lf 2023651))) (node (node (lf 918828891648401546) (lf 954868683447631936) (lf 855774095059959844) (lf 918828891648401546)) (node (lf 846771849111306380) (lf 123153758814236) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6107603027) (lf 12885934144) (lf 6107603027) (lf 6107603027)) (node (lf 3252619) (lf 1130531061228175402) (lf 3252619) (lf 3252619))) (node (node (lf 99516071190675) (lf 136354743771256) (lf 13959364688) (lf 99516071190675)) (node (lf 12282388631) (lf 8043618184630142189620) (lf 12282388631) (lf 12282388631)) (node (lf 14832853205) (lf 15302557780) (lf 14832853205) (lf 14832853205)) (node (lf 3244337) (lf 5682263782215928414216) (lf 3244337) (lf 3244337))) (node (node (lf 1302559) (lf 12886147136) (lf 1302559) (lf 1302559)) (node (lf 12953575613) (lf 837769594705231926) (lf 12953575613) (lf 12953575613)) (node (lf 128108474425509) (lf 1130500272620437512) (lf 128108474425509) (lf 128108474425509)) (node (lf 3359091) (lf 7453340366678639755276) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630814725) (lf 819754097556504628) (lf 93468823470106) (lf 4630814725)) (node (lf 12282355879) (lf 900822184887795740) (lf 12282355879) (lf 12282355879)) (node (lf 114912724082885) (lf 981886981804605498) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147495) (lf 134700912541728) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695879) (lf 13422878792) (lf 127554489745446) (lf 1695879)) (node (lf 16040468655) (lf 125356540788790) (lf 16040468655) (lf 16040468655)) (node (lf 1531270608053633044) (lf 1026943873765343304) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195149) (lf 1130514569895690302) (lf 3195149) (lf 3195149))) (node (node (lf 10256777044239291965446) (lf 105563317338140) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1581209) (lf 7822320306140008218676) (lf 1581209) (lf 1581209)) (node (lf 69825364418639) (lf 1117018066275729494) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522875) (lf 6272640657369000624136) (lf 3522875) (lf 3522875))) (node (node (lf 12819095707) (lf 126457528647782) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 13691699254) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365787996326) (lf 1130493675819008012) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3408255) (lf 693635712381304852) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1122439) (lf 864791193073483830) (lf 91270202834976) (lf 1122439)) (node (lf 1908901) (lf 1116998268757737500) (lf 1908901) (lf 1908901)) (node (lf 7449747535) (lf 8265042170506912530496) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161192) (lf 1103496268921569316) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 9731940489) (lf 1008922873824018516) (lf 114361021104176) (lf 9731940489)) (node (lf 1466419) (lf 13691617406) (lf 1466419) (lf 1466419)) (node (lf 135254360342678) (lf 1008923977966157910) (lf 135254360342678) (lf 135254360342678)) (node (lf 3277079) (lf 16443375696) (lf 3277079) (lf 3277079))) (node (node (lf 10805780631) (lf 864790094702706740) (lf 10805780631) (lf 10805780631)) (node (lf 9224227824150619963546) (lf 116560312827956) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1004422578034032798) (lf 136354072559706) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3195211) (lf 111059801817096) (lf 3195211) (lf 3195211))) (node (node (lf 10625756967207516225552) (lf 1117010365533585494) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125908377215173) (lf 1026943872557383734) (lf 125908377215173) (lf 125908377215173)) (node (lf 1117020816129425608) (lf 1130494775867523092) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 105563317919808) (lf 7453340371076686266388) (lf 105563317919808) (lf 105563317919808))))) (node (node (node (node (lf 548883) (lf 100064886702108) (lf 90170020102166) (lf 548883)) (node (lf 11476967587) (lf 102266124582940) (lf 11476967587) (lf 11476967587)) (node (lf 57730333810761) (lf 9150449853951027707962) (lf 57730333810761) (lf 57730333810761)) (node (lf 1657385142991847472) (lf 1130525562327777302) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1269899) (lf 112162669420602) (lf 122056528871456) (lf 1269899)) (node (lf 103915728511147) (lf 14227767324) (lf 103915728511147) (lf 103915728511147)) (node (lf 123709085556937) (lf 119859653066816) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826438225983) (lf 1130525563401519142) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013723795) (lf 119855223881739) (lf 999903577189843006) (lf 12013723795)) (node (lf 99517816152213) (lf 918834391621746740) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297154224275482) (lf 117661971955796) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162407) (lf 134705073340504) (lf 3162407) (lf 3162407))) (node (node (lf 981871590588432522) (lf 112162669527098) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 7084410014100092207262) (lf 1116991672091082804) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1153045214564843680) (lf 1103458883646619656) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3342687) (lf 7010483400919983849484) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1597603) (lf 9329164316) (lf 127553416003606) (lf 1597603)) (node (lf 15369281669) (lf 98964502642716) (lf 15369281669) (lf 15369281669)) (node (lf 1663051) (lf 1026937275755954234) (lf 1663051) (lf 1663051)) (node (lf 2056403) (lf 1103472079396962336) (lf 2056403) (lf 2056403))) (node (node (lf 647199) (lf 1008911878707740736) (lf 127554355527716) (lf 647199)) (node (lf 3288719399) (lf 15301853212) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 7896161336625625464904) (lf 14698586323) (lf 14698586323)) (node (lf 3449251) (lf 16443113520) (lf 3449251) (lf 3449251))) (node (node (lf 117108257235077) (lf 15436177510) (lf 15570108504) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 9150422829054728552500) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804045) (lf 1035944470984310868) (lf 14832804045) (lf 14832804045)) (node (lf 3391797) (lf 666607517547266056) (lf 3391797) (lf 3391797))) (node (node (lf 6375612447) (lf 954873082366558280) (lf 6375612447) (lf 6375612447)) (node (lf 12953559217) (lf 8043645207327418089526) (lf 12953559217) (lf 12953559217)) (node (lf 9003056068993060733092) (lf 16845438984) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375481) (lf 114358605185036) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221568645) (lf 1008905281637974068) (lf 7453340374375221149722) (lf 13221568645)) (node (lf 127005875364007) (lf 1008908577555300380) (lf 127005875364007) (lf 127005875364007)) (node (lf 121510062301381) (lf 1008908579568877626) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523800663) (lf 1130534359092019232) (lf 8523800663) (lf 8523800663))) (node (node (lf 7600842271574581133446) (lf 109960223506504) (lf 96768432144426) (lf 7600842271574581133446)) (node (lf 12819226791) (lf 981886984891613242) (lf 12819226791) (lf 12819226791)) (node (lf 1098999269653364932) (lf 1035953272043389000) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3162383) (lf 1130525565012131902) (lf 3162383) (lf 3162383))) (node (node (lf 118209782161559) (lf 123155503644700) (lf 118209782161559) (lf 118209782161559)) (node (lf 1116998272919437464) (lf 1026930678283436084) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 123710025195735) (lf 136353804124246) (lf 123710025195735) (lf 123710025195735)) (node (lf 3350935) (lf 93467615510536) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 963886878691082324) (lf 14966841503) (lf 14966841503)) (node (lf 46734143692867) (lf 1026937275487518774) (lf 46734143692867) (lf 46734143692867)) (node (lf 7047274569) (lf 1130500272888872972) (lf 7047274569) (lf 7047274569)) (node (lf 105562444922887) (lf 87970862596116) (lf 105562444922887) (lf 105562444922887)))) (node (node (node (lf 1188959098322862084) (lf 954863185621057590) (lf 765699903489130528) (lf 1188959098322862084)) (node (lf 1044931881714614408) (lf 981894675969933340) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14027448523) (lf 954875284074168384) (lf 14027448523) (lf 14027448523)) (node (lf 16712130793) (lf 1103512761596231716) (lf 16712130793) (lf 16712130793))) (node (node (lf 10805715081) (lf 116557293273172) (lf 130853695766576) (lf 10805715081)) (node (lf 12282405043) (lf 1117009267364134996) (lf 12282405043) (lf 12282405043)) (node (lf 48934106603593) (lf 1117012568046501978) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244315) (lf 16443490398) (lf 3244315) (lf 3244315))) (node (node (lf 10268876937) (lf 125356406407220) (lf 10268876937) (lf 10268876937)) (node (lf 12685107373) (lf 117659824472116) (lf 12685107373) (lf 12685107373)) (node (lf 53332689952801) (lf 15302656096) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375445) (lf 127552476479496) (lf 3375445) (lf 3375445))) (node (node (lf 123705863905425) (lf 1117012564556841050) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111747289221) (lf 1035953270835429430) (lf 117111747289221) (lf 117111747289221)) (node (lf 8523735087) (lf 1103496267847827476) (lf 8523735087) (lf 8523735087)) (node (lf 117657945825366) (lf 882786896731209748) (lf 117657945825366) (lf 117657945825366))))) (node (node (node (node (lf 1138821) (lf 119852807454727) (lf 96767089967126) (lf 1138821)) (node (lf 12013887651) (lf 136350985551900) (lf 12013887651) (lf 12013887651)) (node (lf 12101532535098593321028) (lf 8265042167208377647162) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 679987) (lf 1130491477735243802) (lf 679987) (lf 679987))) (node (node (lf 9887580933094851559428) (lf 1008908580172857402) (lf 8560226086891635212320) (lf 9887580933094851559428)) (node (lf 103915460059277) (lf 125358687567900) (lf 103915460059277) (lf 103915460059277)) (node (lf 1008921229322191048) (lf 8486511185782886891584) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1720444884026638398) (lf 1130500274902138922) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1220629) (lf 15033491552) (lf 114362363281476) (lf 1220629)) (node (lf 1499191) (lf 1026920782678638644) (lf 1499191) (lf 1499191)) (node (lf 122610245066955) (lf 119860995244116) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309863) (lf 134706147213400) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236565) (lf 12483493946) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144030826654) (lf 7822257256844736544822) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6913024035) (lf 1130488177992351752) (lf 6913024035) (lf 6913024035)) (node (lf 3514795) (lf 738667310608580620) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 116559776374868) (lf 7010483408616565243930) (lf 1409359877)) (node (lf 1368103) (lf 954863182198259740) (lf 1368103) (lf 1368103)) (node (lf 113813212455107) (lf 8043744288718243676218) (lf 113813212455107) (lf 113813212455107)) (node (lf 1728691) (lf 1103478676466827296) (lf 1728691) (lf 1728691))) (node (node (lf 1302673) (lf 12885426187) (lf 792724799788285990) (lf 1302673)) (node (lf 4228243499) (lf 1032220) (lf 4228243499) (lf 4228243499)) (node (lf 14430134467) (lf 9150539933640156676168) (lf 14430134467) (lf 14430134467)) (node (lf 3383707) (lf 1130517867491098672) (lf 3383707) (lf 3383707))) (node (node (lf 954846693886673028) (lf 16644137080) (lf 1071971067906162768) (lf 954846693886673028)) (node (lf 16711688375) (lf 7822284277342989189172) (lf 16711688375) (lf 16711688375)) (node (lf 69825498701915) (lf 1026940576169934934) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359031) (lf 84671522357256) (lf 3359031) (lf 3359031))) (node (node (lf 4228112407) (lf 125357748584520) (lf 4228112407) (lf 4228112407)) (node (lf 17248559265) (lf 105565330604086) (lf 17248559265) (lf 17248559265)) (node (lf 61029942616103) (lf 1130525561388253192) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473785) (lf 936825694213242892) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11074183301) (lf 12080021511) (lf 111061009776666) (lf 11074183301)) (node (lf 15637733541) (lf 102263037575196) (lf 15637733541) (lf 15637733541)) (node (lf 990906280989769924) (lf 126456320278586) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16712130791) (lf 1130496975964553252) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473613) (lf 15302492295) (lf 114360618450986) (lf 3288473613)) (node (lf 1450033) (lf 1116998272247857216) (lf 1450033) (lf 1450033)) (node (lf 1098999269653250196) (lf 126457259802696) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3293455) (lf 1130534361105285182) (lf 3293455) (lf 3293455))) (node (node (lf 7895918115861830975622) (lf 136349643374620) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1414164371814629402) (lf 900818889976905780) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025162911) (lf 123159932829786) (lf 123710025162911) (lf 123710025162911)) (node (lf 3506497) (lf 8781442887394336833544) (lf 3506497) (lf 3506497))) (node (node (lf 53330676293663) (lf 1035944472729141332) (lf 53330676293663) (lf 53330676293663)) (node (lf 117111478853827) (lf 1026938374999162934) (lf 117111478853827) (lf 117111478853827)) (node (lf 128108608659657) (lf 1130514566540247052) (lf 128108608659657) (lf 128108608659657)) (node (lf 136348502523915) (lf 738671708655091732) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 1188989885118226438) (lf 1008906381149601846) (lf 8560081971703559094304) (lf 1188989885118226438)) (node (lf 1342104577880973322) (lf 1117002666804314140) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 16040714443) (lf 1117004870659801152) (lf 16040714443) (lf 16040714443)) (node (lf 2056379) (lf 1103478676869480486) (lf 2056379) (lf 2056379))) (node (node (lf 14027071633) (lf 1008923970718318603) (lf 107764890763326) (lf 14027071633)) (node (lf 12282388643) (lf 119858311184474) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882121) (lf 1117015866581385312) (lf 66526426882121) (lf 66526426882121)) (node (lf 3391773) (lf 16846274670) (lf 3391773) (lf 3391773))) (node (node (lf 50029859676187) (lf 98966248079412) (lf 50029859676187) (lf 50029859676187)) (node (lf 35738356244535) (lf 9150566944242804670516) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457250336) (lf 136354475212896) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3539285) (lf 8560226073697495678984) (lf 3539285) (lf 3539285))) (node (node (lf 1008911880453079192) (lf 15033630816) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7822338331541218279556) (lf 136351656640566) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407076245678) (lf 1103512760522489876) (lf 131407076245678) (lf 131407076245678)) (node (lf 1245319) (lf 127553281785876) (lf 1245319) (lf 1245319))))) (node (node (node (node (lf 1204359) (lf 123154362794012) (lf 8191210135125922136086) (lf 1204359)) (node (lf 1315079680977813508) (lf 900818886352863260) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 128106595131529) (lf 954875283671515194) (lf 128106595131529) (lf 128106595131529)) (node (lf 2007267) (lf 1130500273828397082) (lf 2007267) (lf 2007267))) (node (node (lf 112711552868493) (lf 1116994971229945914) (lf 8781695102167609573408) (lf 112711552868493)) (node (lf 103915460010125) (lf 14630469660) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229322158224) (lf 1117018064799334464) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3162371) (lf 1130517867088445482) (lf 3162371) (lf 3162371))) (node (node (lf 46732801187861) (lf 123153758814219) (lf 130855037943876) (lf 46732801187861)) (node (lf 11437512784544503578662) (lf 7084387492795500675124) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224371956933029675162) (lf 123159530176596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260715) (lf 1103512766159634536) (lf 3260715) (lf 3260715))) (node (node (lf 1279039888305635348) (lf 954868684320047168) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 175926223028272) (lf 1026922981836144694) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 1130493675550572552) (lf 15504007363) (lf 15504007363)) (node (lf 3285391) (lf 765688908372852748) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 1409163) (lf 738675007189975066) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 12214255644) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 927853687049044106) (lf 1026940574290886714) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007253) (lf 16442982432) (lf 2007253) (lf 2007253))) (node (node (lf 1433739) (lf 105561572507659) (lf 111061815083046) (lf 1433739)) (node (lf 7449600047) (lf 125356406571060) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 117661166649416) (lf 1744981) (lf 1744981)) (node (lf 3260681) (lf 1130531061630828592) (lf 3260681) (lf 3260681))) (node (node (lf 954862087250813060) (lf 11543969820) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1581237) (lf 8486367063997741006900) (lf 1581237) (lf 1581237)) (node (lf 52232909938767) (lf 1026943874704867414) (lf 52232909938767) (lf 52232909938767)) (node (lf 3359035) (lf 7674566185375712411656) (lf 3359035) (lf 3359035))) (node (node (lf 10805829783) (lf 116561923997780) (lf 10805829783) (lf 10805829783)) (node (lf 6644392003) (lf 8265042165009354391606) (lf 6644392003) (lf 6644392003)) (node (lf 1108016365787996386) (lf 1130485979237498892) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3219847) (lf 675621313871790100) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 1116991671687872519) (lf 8560226083593100328986) (lf 1105927)) (node (lf 1908903) (lf 981890277923356700) (lf 1908903) (lf 1908903)) (node (lf 990906280989720716) (lf 1116994970625966138) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16577781943) (lf 1130507971080994852) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957257) (lf 13691314302) (lf 104465416306736) (lf 5435957257)) (node (lf 11879702701) (lf 119860459044954) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856315822162) (lf 125358554316884) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3227925) (lf 1130525565414785092) (lf 3227925) (lf 3227925))) (node (node (lf 88520954929301) (lf 123156846280800) (lf 88520954929301) (lf 88520954929301)) (node (lf 103916399583387) (lf 1117004869854494772) (lf 103916399583387) (lf 103916399583387)) (node (lf 8265145767599913156766) (lf 1117018066544164954) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3195205) (lf 8560145008904202862600) (lf 3195205) (lf 3195205))) (node (node (lf 10625612834976808796176) (lf 1008923974476496982) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125908377182403) (lf 1026940574022451254) (lf 125908377182403) (lf 125908377182403)) (node (lf 136904835899593) (lf 1130534357749841932) (lf 136904835899593) (lf 136904835899593)) (node (lf 11543969803) (lf 7010555462912068419604) (lf 11543969803) (lf 11543969803)))) (node (node (node (lf 13490135177) (lf 12214951990) (lf 855771896036704288) (lf 13490135177)) (node (lf 102815948431523) (lf 123158993305628) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465225) (lf 1026937276158607424) (lf 5436465225) (lf 5436465225)) (node (lf 2105589) (lf 1130511269750145062) (lf 2105589) (lf 2105589))) (node (node (lf 1543675923) (lf 117656804900950) (lf 114361960628286) (lf 1543675923)) (node (lf 6863008549520194945170) (lf 136354744074360) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526963769417) (lf 136354744336504) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178785) (lf 1103509465611436106) (lf 3178785) (lf 3178785))) (node (node (lf 50031738707987) (lf 954863186761908278) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823350956063) (lf 9150593965840568942644) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025113761) (lf 1117019166726881382) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359067) (lf 81373255860236) (lf 3359067) (lf 3359067))) (node (node (lf 1335331) (lf 1867928) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167501956) (lf 918839889582620730) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 909361) (lf 1103478675795738646) (lf 909361) (lf 909361)) (node (lf 10201579531) (lf 1071938082557329428) (lf 10201579531) (lf 10201579531)))))) (node (node (node (node (node (lf 548869) (lf 100059182235655) (lf 6493974572352735019030) (lf 548869)) (node (lf 3422871587) (lf 126454038773862) (lf 3422871587) (lf 3422871587)) (node (lf 57730333745221) (lf 1026926280639512634) (lf 57730333745221) (lf 57730333745221)) (node (lf 860209) (lf 1130514567211335702) (lf 860209) (lf 860209))) (node (node (lf 352267) (lf 864793392096739386) (lf 111061412429856) (lf 352267)) (node (lf 837764100167843978) (lf 981901273039798300) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912858317001) (lf 963875881829974080) (lf 114912858317001) (lf 114912858317001)) (node (lf 1810621) (lf 1130517866820010022) (lf 1810621) (lf 1810621))) (node (node (lf 12013707411) (lf 14630469643) (lf 909831584239665214) (lf 12013707411)) (node (lf 169328347856916) (lf 6863008549512073887796) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232909905947) (lf 136353133084792) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195173) (lf 1103509466014089296) (lf 3195173) (lf 3195173))) (node (node (lf 120409073901723) (lf 100065759707190) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691405495) (lf 126455917625396) (lf 106115691405495) (lf 106115691405495)) (node (lf 1013431976714698912) (lf 136354877866086) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3162463) (lf 84671790792716) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1597579) (lf 136348770959388) (lf 114359276273686) (lf 1597579)) (node (lf 12148121765) (lf 125356405587996) (lf 12148121765) (lf 12148121765)) (node (lf 127556839309448) (lf 112162669314106) (lf 127556839309448) (lf 127556839309448)) (node (lf 2023635) (lf 1130525562596212762) (lf 2023635) (lf 2023635))) (node (node (lf 918828891447050372) (lf 963875882433953856) (lf 8781532974780047196196) (lf 918828891447050372)) (node (lf 846773498580074636) (lf 126459138850844) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5704933443) (lf 1116998269160849472) (lf 5704933443) (lf 5704933443)) (node (lf 3260675) (lf 1130534359763107882) (lf 3260675) (lf 3260675))) (node (node (lf 117108257235091) (lf 15301927038) (lf 122059750096976) (lf 117108257235091)) (node (lf 12819292327) (lf 8264979113515059462196) (lf 12819292327) (lf 12819292327)) (node (lf 14832853197) (lf 1117018066141511764) (lf 14832853197) (lf 14832853197)) (node (lf 3260721) (lf 5903624711100845686792) (lf 3260721) (lf 3260721))) (node (node (lf 2214846491) (lf 1116998270905679936) (lf 2214846491) (lf 2214846491)) (node (lf 12953575601) (lf 918839889314185270) (lf 12953575601) (lf 12953575601)) (node (lf 128108474179749) (lf 1130507969201946632) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391859) (lf 855760900920426508) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9463472261) (lf 864790093561856052) (lf 96767358402586) (lf 9463472261)) (node (lf 15503581351) (lf 112162668757020) (lf 15503581351) (lf 15503581351)) (node (lf 121510062301387) (lf 1026943872825819194) (lf 121510062301387) (lf 121510062301387)) (node (lf 8121147479) (lf 1103503965234642976) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433759) (lf 13422362635) (lf 130853024677926) (lf 1433759)) (node (lf 11745452199) (lf 12215222326) (lf 11745452199) (lf 11745452199)) (node (lf 1531272257522401300) (lf 123158724870216) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3244301) (lf 1130517868430622782) (lf 3244301) (lf 3244301))) (node (node (lf 84023517546408279781031942) (lf 109961363914780) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 2040001) (lf 7896107282434980642868) (lf 2040001) (lf 2040001)) (node (lf 105784551419033653416149022) (lf 125358687895638) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211583) (lf 91268592222216) (lf 3211583) (lf 3211583))) (node (node (lf 14966579355) (lf 1671320) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 112162400878646) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846502) (lf 1130494775330652172) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3441023) (lf 6051252713483388846100) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1237127) (lf 864791193341919286) (lf 7674593220167616217120) (lf 1237127)) (node (lf 1450121) (lf 105561572507676) (lf 1450121) (lf 1450121)) (node (lf 6375989323) (lf 1026930679088742464) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161176) (lf 1103503965503078436) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10805715085) (lf 14228185172) (lf 11811881008) (lf 10805715085)) (node (lf 3691421747) (lf 981901278542774356) (lf 3691421747) (lf 3691421747)) (node (lf 135254830145686) (lf 14362968150) (lf 135254830145686) (lf 135254830145686)) (node (lf 3293463) (lf 16846028880) (lf 3293463) (lf 3293463))) (node (node (lf 10268893321) (lf 954862087250280500) (lf 10268893321) (lf 10268893321)) (node (lf 9224218816401005428890) (lf 9150539922645040398388) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843297) (lf 14630764634) (lf 1843297) (lf 1843297)) (node (lf 3244363) (lf 114358336749576) (lf 3244363) (lf 3244363))) (node (node (lf 106113677910169) (lf 1008926173499752538) (lf 106113677910169) (lf 106113677910169)) (node (lf 117111478853765) (lf 123157516910646) (lf 117111478853765) (lf 117111478853765)) (node (lf 1957999) (lf 1103478675661520916) (lf 1957999) (lf 1957999)) (node (lf 105563317952576) (lf 855765298966937620) (lf 105563317952576) (lf 105563317952576))))) (node (node (node (node (lf 548899) (lf 105562444922908) (lf 738672808166719510) (lf 548899)) (node (lf 12013838499) (lf 119858310889500) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852041) (lf 864793391492759610) (lf 48933703852041) (lf 48933703852041)) (node (lf 974931) (lf 1103509462121775126) (lf 974931) (lf 974931))) (node (node (lf 1400971) (lf 954865384644313146) (lf 127554087092256) (lf 1400971)) (node (lf 97318390292621) (lf 116556688949276) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724066449) (lf 9150566950839874437184) (lf 114912724066449) (lf 114912724066449)) (node (lf 1720444884563640414) (lf 1103509463195516966) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14161207443) (lf 119856096591962) (lf 1044939574134636606) (lf 14161207443)) (node (lf 12685058197) (lf 7822239241346715402292) (lf 12685058197) (lf 12685058197)) (node (lf 1558297154224209946) (lf 9150548947436481200212) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211559) (lf 138003608223832) (lf 3211559) (lf 3211559))) (node (node (lf 981886983952621706) (lf 954865385785163834) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 864796144299327662) (lf 7084387493895012302902) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1153045214430625952) (lf 1130480481410842632) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3408225) (lf 87970325725196) (lf 3408225) (lf 3408225)))) (node (node (node (lf 7158066364012550996100) (lf 98967590330420) (lf 130851950936086) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 837769590141796380) (lf 125906229502117) (lf 125906229502117)) (node (lf 12175256455500754599946) (lf 116560715481146) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2056371) (lf 1130493677161185312) (lf 2056371) (lf 2056371))) (node (node (lf 81605370723245044590002182) (lf 1008911876090232843) (lf 130852890460196) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 15435874332) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 8265096218100487585864) (lf 14295916739) (lf 14295916739)) (node (lf 3482023) (lf 16845766704) (lf 3482023) (lf 3482023))) (node (node (lf 117110136316053) (lf 1117019160485757030) (lf 15972810840) (lf 117110136316053)) (node (lf 1499317) (lf 837768495193604148) (lf 1499317) (lf 1499317)) (node (lf 1826911) (lf 136353669906516) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 82472499068936) (lf 3424565) (lf 3424565))) (node (node (lf 2080595991) (lf 963880281621315656) (lf 2080595991) (lf 2080595991)) (node (lf 12953559201) (lf 8265006136212335362102) (lf 12953559201) (lf 12953559201)) (node (lf 1099004218327990436) (lf 1130514566271811592) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408249) (lf 9395961868) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10000375941) (lf 1008905281906409524) (lf 855768597501820954) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 125356808290332) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724033677) (lf 15302344762) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523800631) (lf 1103473179177041956) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187857) (lf 117661435486294) (lf 792726998811541546) (lf 1187857)) (node (lf 16040452263) (lf 12483657786) (lf 16040452263) (lf 16040452263)) (node (lf 1098999269653364884) (lf 15302459464) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3211535) (lf 1103509464806129726) (lf 3211535) (lf 3211535))) (node (node (lf 118209782145171) (lf 15302066204) (lf 118209782145171) (lf 118209782145171)) (node (lf 1531963) (lf 8486403092794760036404) (lf 1531963) (lf 1531963)) (node (lf 123710025195727) (lf 1117010363788755030) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375425) (lf 765686709349597192) (lf 3375425) (lf 3375425))) (node (node (lf 8191210140627843104918) (lf 981901277200597076) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11953868501719538221060) (lf 116560447045686) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 66527500755017) (lf 1130507969470382092) (lf 66527500755017) (lf 66527500755017)) (node (lf 105562176487435) (lf 7674566191972782178324) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 9740205138888510980100) (lf 963870384875814966) (lf 96767761055776) (lf 9740205138888510980100)) (node (lf 1400875) (lf 1008916274136809500) (lf 1400875) (lf 1400875)) (node (lf 14966989007) (lf 1008918479602712640) (lf 14966989007) (lf 14966989007)) (node (lf 17249018089) (lf 1130534359360454692) (lf 17249018089) (lf 17249018089))) (node (node (lf 11879456905) (lf 116556688949259) (lf 909823887658270768) (lf 11879456905)) (node (lf 12148170915) (lf 125358956707930) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882133) (lf 119860458668122) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277083) (lf 16846143582) (lf 3277083) (lf 3277083))) (node (node (lf 10805780617) (lf 1035926880543096884) (lf 10805780617) (lf 10805780617)) (node (lf 12953559213) (lf 8265123228703135580212) (lf 12953559213) (lf 12953559213)) (node (lf 53332287299617) (lf 1117018066946818144) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391829) (lf 130851011411976) (lf 3391829) (lf 3391829))) (node (node (lf 123708011454617) (lf 119856969007194) (lf 123708011454617) (lf 123708011454617)) (node (lf 125907840311429) (lf 15302311990) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040902862) (lf 134700107235348) (lf 16040902862) (lf 16040902862)) (node (lf 123155503964256) (lf 114359142055956) (lf 123155503964256) (lf 123155503964256))))) (node (node (node (node (lf 1204357) (lf 119852807454731) (lf 792716003695263766) (lf 1204357)) (node (lf 15235113123) (lf 819754091852234780) (lf 15235113123) (lf 15235113123)) (node (lf 99135754527527676485861384) (lf 1026930678686089274) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1666396739890462770) (lf 1130493676758532122) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 9887580933094851559428) (lf 125356808921146) (lf 8781587015776552484896) (lf 9887580933094851559428)) (node (lf 103915728511141) (lf 117656200593436) (lf 103915728511141) (lf 103915728511141)) (node (lf 8265082710607389065360) (lf 9150593972437638709312) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17249018081) (lf 1130507971483648042) (lf 17249018081) (lf 17249018081))) (node (node (lf 46731190509587) (lf 15033171979) (lf 13154058308) (lf 46731190509587)) (node (lf 30239992635415) (lf 100067638165556) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245066907) (lf 9150566961834990714964) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162411) (lf 1103509466953613406) (lf 3162411) (lf 3162411))) (node (node (lf 18143888236557) (lf 1116994972370796602) (lf 18143888236557) (lf 18143888236557)) (node (lf 860289795624386718) (lf 7896044233139708969014) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504023779) (lf 1103469878763061256) (lf 15504023779) (lf 15504023779)) (node (lf 3539297) (lf 91268860657676) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2483101701) (lf 117659288002646) (lf 87971265249306) (lf 2483101701)) (node (lf 56628540203047) (lf 981884780365135900) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410416455883) (lf 117660227125306) (lf 120410416455883) (lf 120410416455883)) (node (lf 9224480056518695862450) (lf 1130500274231050272) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1433745) (lf 12886040640) (lf 8781442903887011250214) (lf 1433745)) (node (lf 7449468971) (lf 136347898544156) (lf 7449468971) (lf 7449468971)) (node (lf 14430134419) (lf 954873080621727816) (lf 14430134419) (lf 14430134419)) (node (lf 3178761) (lf 134701986283568) (lf 3178761) (lf 3178761))) (node (node (lf 954862087250813074) (lf 1032203) (lf 8781695128555888640080) (lf 954862087250813074)) (node (lf 1499289) (lf 8043645206227906461748) (lf 1499289) (lf 1499289)) (node (lf 53332690034719) (lf 119861129461846) (lf 53332690034719) (lf 53332690034719)) (node (lf 3408183) (lf 693629115311538184) (lf 3408183) (lf 3408183))) (node (node (lf 6375596055) (lf 13423018056) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933595480224) (lf 9150449851752004452406) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13208400242012188368994) (lf 1103509461182251016) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3506553) (lf 1044912086343942156) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221666949) (lf 12080701492) (lf 114359544709146) (lf 13221666949)) (node (lf 1450151) (lf 900825483422728220) (lf 1450151) (lf 1450151)) (node (lf 936861435992506508) (lf 1035930177333149754) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712130775) (lf 1103478676735262756) (lf 16712130775) (lf 16712130775))) (node (node (lf 5435957261) (lf 1671179) (lf 11409227818) (lf 5435957261)) (node (lf 4362477615) (lf 125357748748360) (lf 4362477615) (lf 4362477615)) (node (lf 1761367) (lf 1035937873914544200) (lf 1761367) (lf 1761367)) (node (lf 3326223) (lf 16443277380) (lf 3326223) (lf 3326223))) (node (node (lf 7896026202252887867526) (lf 10201579548) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1414164371814563866) (lf 1008918478797406260) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610245099727) (lf 9150593986731289870426) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522881) (lf 104462731952136) (lf 3522881) (lf 3522881))) (node (node (lf 53328528777233) (lf 14228324436) (lf 53328528777233) (lf 53328528777233)) (node (lf 125907571876035) (lf 117659958689846) (lf 125907571876035) (lf 125907571876035)) (node (lf 15638257893) (lf 1130517865075179532) (lf 15638257893) (lf 15638257893)) (node (lf 9060728843) (lf 91269397528596) (lf 9060728843) (lf 9060728843)))) (node (node (node (lf 10268778629) (lf 1008906378532012043) (lf 8781442900588476366880) (lf 10268778629)) (node (lf 10994520702000933650442) (lf 109959619084316) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16040845519) (lf 112163071967296) (lf 16040845519) (lf 16040845519)) (node (lf 2105595) (lf 1130500274633703462) (lf 2105595) (lf 2105595))) (node (node (lf 14027202705) (lf 14362001419) (lf 882809986475393086) (lf 14027202705)) (node (lf 12282388627) (lf 125359359361120) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332425) (lf 123158993551456) (lf 53332287332425) (lf 53332287332425)) (node (lf 3440925) (lf 1130517869235929162) (lf 3440925) (lf 3440925))) (node (node (lf 50029725442067) (lf 837769596450062390) (lf 50029725442067) (lf 50029725442067)) (node (lf 69823350956091) (lf 981883683269722164) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401054597152) (lf 15033417824) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3359063) (lf 1044909887320686600) (lf 3359063) (lf 3359063))) (node (node (lf 1008911880453079184) (lf 1117015863091724384) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412634141899923931268) (lf 12214845494) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407076245678) (lf 1130491477466808342) (lf 131407076245678) (lf 131407076245678)) (node (lf 1245323) (lf 909808494495481876) (lf 1245323) (lf 1245323))))) (node (node (node (node (lf 1335431) (lf 126452897726492) (lf 8560145016600784257046) (lf 1335431)) (node (lf 160531180961796) (lf 112162266054684) (lf 160531180961796) (lf 160531180961796)) (node (lf 128107132035209) (lf 1008918479200059450) (lf 128107132035209) (lf 128107132035209)) (node (lf 2007251) (lf 1130507970409906202) (lf 2007251) (lf 2007251))) (node (node (lf 112711552835717) (lf 900825487650652224) (lf 91270471270436) (lf 112711552835717)) (node (lf 846773498580123812) (lf 119855223881756) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1008921229187940496) (lf 125357211500608) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3187075) (lf 138000118513706) (lf 3187075) (lf 3187075))) (node (node (lf 46732801122309) (lf 126459139121254) (lf 8781695121958818873412) (lf 46732801122309)) (node (lf 11437512784544503578646) (lf 7379535397975390371892) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224371956933029609626) (lf 9150593983432754987092) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309867) (lf 5903588682303826657288) (lf 3309867) (lf 3309867))) (node (node (lf 1279039888305635340) (lf 981890282084319296) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 175926223028256) (lf 8486340043499488362550) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007331) (lf 1130494775062216712) (lf 15504007331) (lf 15504007331)) (node (lf 3441009) (lf 96766418878476) (lf 3441009) (lf 3441009)))) (node (node (node (lf 4630618117) (lf 136350985674872) (lf 91269800181786) (lf 4630618117)) (node (lf 10847144912193109417990) (lf 1116992771199516700) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 981897982156300426) (lf 8486484160886587736122) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007221) (lf 16845635616) (lf 2007221) (lf 2007221))) (node (node (lf 1695883) (lf 105562445430848) (lf 114360350015526) (lf 1695883)) (node (lf 11879702699) (lf 12081004596) (lf 11879702699) (lf 11879702699)) (node (lf 48933972254741) (lf 9150548940839411433544) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293449) (lf 1130534360165761072) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 98966247473180) (lf 1237015) (lf 1237015)) (node (lf 1482905) (lf 105565196386356) (lf 1482905) (lf 1482905)) (node (lf 69825364451415) (lf 123159664394326) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391803) (lf 720650713075810312) (lf 3391803) (lf 3391803))) (node (node (lf 12819112095) (lf 117661435625558) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 109963377180726) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394278) (lf 1103466580496564236) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3416479) (lf 5903651739295679725588) (lf 3416479) (lf 3416479)))) (node (node (node (lf 73735) (lf 1116991672695062580) (lf 90170691190816) (lf 73735)) (node (lf 15637733513) (lf 1008911876090232860) (lf 15637733513) (lf 15637733513)) (node (lf 1695823) (lf 918844288031850560) (lf 1695823) (lf 1695823)) (node (lf 16577650871) (lf 1103489671851704356) (lf 16577650871) (lf 16577650871))) (node (node (lf 3288604689) (lf 963886877550231636) (lf 855780692129726512) (lf 3288604689)) (node (lf 12953460909) (lf 15302492332) (lf 12953460909) (lf 12953460909)) (node (lf 135254830145746) (lf 14228750420) (lf 135254830145746) (lf 135254830145746)) (node (lf 3162391) (lf 1103509465208782916) (lf 3162391) (lf 3162391))) (node (node (lf 84122774184073) (lf 15302230168) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911211163) (lf 112162266660916) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008928926708973726) (lf 125358956331098) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3227973) (lf 8781505937789120135176) (lf 3227973) (lf 3227973))) (node (node (lf 10625756950164884652048) (lf 125358688108630) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 117111747322053) (lf 119858981978166) (lf 117111747322053) (lf 117111747322053)) (node (lf 16712016101) (lf 1103464382010146836) (lf 16712016101) (lf 16712016101)) (node (lf 98966248153140) (lf 96766955749396) (lf 98966248153140) (lf 98966248153140)))) (node (node (node (lf 7379382255801213173892) (lf 1116992772206690358) (lf 8191210140623480274976) (lf 7379382255801213173892)) (node (lf 102816082649251) (lf 15302492188) (lf 102816082649251) (lf 102816082649251)) (node (lf 6510223439) (lf 116561118134336) (lf 6510223439) (lf 6510223439)) (node (lf 2105565) (lf 16443031590) (lf 2105565) (lf 2105565))) (node (node (lf 1812111379) (lf 117656200593419) (lf 12751405118) (lf 1812111379)) (node (lf 1482805) (lf 15302230142) (lf 1482805) (lf 1482805)) (node (lf 103972048137830297584173128) (lf 15302492286) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3211553) (lf 1130531063375659082) (lf 3211553) (lf 3211553))) (node (node (lf 85231410240267290920763402) (lf 981884784526180406) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576148527) (lf 1035953270701211700) (lf 34638576148527) (lf 34638576148527)) (node (lf 141302345490593) (lf 126459139047526) (lf 141302345490593) (lf 141302345490593)) (node (lf 3391835) (lf 666609716570521612) (lf 3391835) (lf 3391835))) (node (node (lf 2617548835) (lf 136354743910520) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 7822284280641524072506) (lf 1646665) (lf 1646665)) (node (lf 7449944145) (lf 1130500273559961622) (lf 7449944145) (lf 7449944145)) (node (lf 10201686142) (lf 7010456384819777716246) (lf 10201686142) (lf 10201686142)))))) (node (node (node (node (node (lf 286727) (lf 100064618266652) (lf 87970996813846) (lf 286727)) (node (lf 6644129827) (lf 16644243576) (lf 6644129827) (lf 6644129827)) (node (lf 48933166948361) (lf 8486367067296275890234) (lf 48933166948361) (lf 48933166948361)) (node (lf 663601) (lf 1130517865746268182) (lf 663601) (lf 663601))) (node (node (lf 614411) (lf 864793392365174842) (lf 114359947362336) (lf 614411)) (node (lf 837765199679471754) (lf 1008922871206674460) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 123709085573325) (lf 8265123235300205346880) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153058959936684220) (lf 134701315194918) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 14161191059) (lf 1117012563415990362) (lf 936853182003937342) (lf 14161191059)) (node (lf 1387137825643986964) (lf 7084369478396991160372) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232909840411) (lf 8265105231896812109908) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227941) (lf 1130531063778312272) (lf 3227941) (lf 3227941))) (node (node (lf 120409073868947) (lf 864793393237590074) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911309487) (lf 136351522422836) (lf 105015911309487) (lf 105015911309487)) (node (lf 1153045214564941984) (lf 1117019159881777254) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3277151) (lf 7453178237092054122508) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1335443) (lf 9060728860) (lf 10067050518) (lf 1335443)) (node (lf 11611185285) (lf 12080021532) (lf 11611185285) (lf 11611185285)) (node (lf 127557309112456) (lf 8043735281518988918842) (lf 127557309112456) (lf 127557309112456)) (node (lf 2023603) (lf 1103509462390210586) (lf 2023603) (lf 2023603))) (node (node (lf 139271) (lf 981890281211904064) (lf 114360215797796) (lf 139271)) (node (lf 1433647) (lf 1867804) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 13691846728) (lf 6107619411) (lf 6107619411)) (node (lf 3293443) (lf 1130507971886301232) (lf 3293443) (lf 3293443))) (node (node (lf 117110136283283) (lf 15301959806) (lf 127557308317776) (lf 117110136283283)) (node (lf 12819292311) (lf 1026922981701926964) (lf 12819292311) (lf 12819292311)) (node (lf 15101305045) (lf 125358553677908) (lf 15101305045) (lf 15101305045)) (node (lf 3309873) (lf 7010429355525432049672) (lf 3309873) (lf 3309873))) (node (node (lf 2214846487) (lf 105563317846080) (lf 2214846487) (lf 2214846487)) (node (lf 12953575585) (lf 7822284278442500816950) (lf 12953575585) (lf 12953575585)) (node (lf 1099005867797004484) (lf 1103489669972656136) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3424627) (lf 8781505939988143390732) (lf 3424627) (lf 3424627)))) (node (node (node (lf 10000343173) (lf 864790088797028363) (lf 792718202718519322) (lf 10000343173)) (node (lf 15503646887) (lf 954865381221548060) (lf 15503646887) (lf 15503646887)) (node (lf 114912724082829) (lf 123157785346106) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147447) (lf 1130525562998865952) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695903) (lf 13422911560) (lf 1044926379995103270) (lf 1695903)) (node (lf 12819226795) (lf 864793394579767354) (lf 12819226795) (lf 12819226795)) (node (lf 117112149942421) (lf 9150593976835685220424) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260685) (lf 134702925807678) (lf 3260685) (lf 3260685))) (node (node (lf 118207768879251) (lf 116558433779740) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711688345) (lf 8043681235024925491252) (lf 16711688345) (lf 16711688345)) (node (lf 105785658228184424664121374) (lf 126458199326806) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244351) (lf 747672310840082440) (lf 3244351) (lf 3244351))) (node (node (lf 12819095703) (lf 136353133297784) (lf 12819095703) (lf 12819095703)) (node (lf 1017928978064244931) (lf 8043735279319965663286) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1908841) (lf 1130496974353940492) (lf 1908841) (lf 1908841)) (node (lf 3506559) (lf 6125039689778361270292) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1368199) (lf 900819990092513334) (lf 747685504979615776) (lf 1368199)) (node (lf 1908913) (lf 954873077803057180) (lf 1908913) (lf 1908913)) (node (lf 7449731147) (lf 109964048269376) (lf 7449731147) (lf 7449731147)) (node (lf 206716307046488) (lf 1130525563267301412) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 11879456909) (lf 14227767307) (lf 122057602613296) (lf 11879456909)) (node (lf 3959857203) (lf 125358554054740) (lf 3959857203) (lf 3959857203)) (node (lf 1108007568553951382) (lf 125358956970074) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162395) (lf 2007128) (lf 3162395) (lf 3162395))) (node (node (lf 88520954912905) (lf 981883685014552628) (lf 88520954912905) (lf 88520954912905)) (node (lf 9224227823600260169882) (lf 954862085505450036) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690018385) (lf 1117012562812010586) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178833) (lf 9127526408) (lf 3178833) (lf 3178833))) (node (node (lf 123705863954585) (lf 125358956544090) (lf 123705863954585) (lf 123705863954585)) (node (lf 125907571875973) (lf 9150593966940080570422) (lf 125907571875973) (lf 125907571875973)) (node (lf 8523735143) (lf 1103486372243030036) (lf 8523735143) (lf 8523735143)) (node (lf 109961364430920) (lf 8191210134026410508308) (lf 109961364430920) (lf 109961364430920))))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557292929052) (lf 91269531746326) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 15302230044) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874249) (lf 7822320309438543102010) (lf 57729796874249) (lf 57729796874249)) (node (lf 974899) (lf 1130534358420930582) (lf 974899) (lf 974899))) (node (node (lf 1663115) (lf 963872583899070522) (lf 909815091565248544) (lf 1663115)) (node (lf 103915460059301) (lf 981902372551442460) (lf 103915460059301) (lf 103915460059301)) (node (lf 123709085556881) (lf 981890280339488832) (lf 123709085556881) (lf 123709085556881)) (node (lf 1720444884563640382) (lf 1130534359494672422) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14161240211) (lf 125359359058016) (lf 8560289153779092930622) (lf 14161240211)) (node (lf 12148056213) (lf 8043600170231632674868) (lf 12148056213) (lf 12148056213)) (node (lf 1558295504352788506) (lf 8265123246295321624660) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227943) (lf 134705744511064) (lf 3227943) (lf 3227943))) (node (node (lf 981886983751221386) (lf 981886983549435962) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 864796144299327646) (lf 7379535399074901999670) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1859683) (lf 1130485978969063432) (lf 1859683) (lf 1859683)) (node (lf 3440993) (lf 7674566187574735667212) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1089541) (lf 100067101958198) (lf 909809594007109654) (lf 1089541)) (node (lf 125905692565637) (lf 864791188308672540) (lf 125905692565637) (lf 125905692565637)) (node (lf 1486230763019452426) (lf 9150539925943575281722) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1859795) (lf 1130494776672829472) (lf 1859795) (lf 1859795))) (node (node (lf 1187979) (lf 1008911878976176192) (lf 765703202024013862) (lf 1187979)) (node (lf 7449485359) (lf 126452293746716) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 1026937276695478344) (lf 14295916691) (lf 14295916691)) (node (lf 3514795) (lf 1130514568956166192) (lf 3514795) (lf 3514795))) (node (node (lf 117110136283269) (lf 16644104312) (lf 127558247841886) (lf 117110136283269)) (node (lf 1581239) (lf 7379562419573154644020) (lf 1581239) (lf 1581239)) (node (lf 53332690034775) (lf 14228111444) (lf 53332690034775) (lf 53332690034775)) (node (lf 3506485) (lf 675614716802023432) (lf 3506485) (lf 3506485))) (node (node (lf 4228112411) (lf 981894680130830408) (lf 4228112411) (lf 4228112411)) (node (lf 106115557105825) (lf 1026926280371077174) (lf 106115557105825) (lf 106115557105825)) (node (lf 1099005867796758692) (lf 1103496267042521096) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3424633) (lf 122055186694156) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074117765) (lf 125356406267956) (lf 8191210137324945391642) (lf 11074117765)) (node (lf 11879637157) (lf 12482723868) (lf 11879637157) (lf 11879637157)) (node (lf 121510062301325) (lf 1117018064396681274) (lf 121510062301325) (lf 121510062301325)) (node (lf 7986798679) (lf 1130494776941264932) (lf 7986798679) (lf 7986798679))) (node (node (lf 1140957193) (lf 123158993625184) (lf 855777393594843178) (lf 1140957193)) (node (lf 16040583343) (lf 102266125140026) (lf 16040583343) (lf 16040583343)) (node (lf 1098995421161226388) (lf 1117018065336205384) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244303) (lf 1130531062570352702) (lf 3244303) (lf 3244303))) (node (node (lf 118209782210711) (lf 126454038577180) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638576050203) (lf 109963242962996) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195679) (lf 1026943874973302874) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408193) (lf 96766150443016) (lf 3408193) (lf 3408193))) (node (node (lf 1318945) (lf 1008922874964869204) (lf 1318945) (lf 1318945)) (node (lf 1459205866317692932) (lf 9150539923744552026166) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 8121032777) (lf 16442818572) (lf 8121032777) (lf 8121032777)) (node (lf 13691314187) (lf 720657310145576980) (lf 13691314187) (lf 13691314187)))) (node (node (node (lf 9740205138888510980100) (lf 981884783385329718) (lf 7674638256163890004000) (lf 9740205138888510980100)) (node (lf 10994520702000933650442) (lf 125357747929116) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16040730831) (lf 125358017347648) (lf 16040730831) (lf 16040730831)) (node (lf 1153058410315284712) (lf 1103475378334548006) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14026940553) (lf 981902375571374166) (lf 1044931877553242160) (lf 14026940553)) (node (lf 12148170899) (lf 14631141466) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348809) (lf 125359359623264) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293467) (lf 16443572328) (lf 3293467) (lf 3293467))) (node (node (lf 720660063086346376) (lf 12080840756) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12685058221) (lf 1026940573888233524) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457315920) (lf 125359358984288) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424597) (lf 909801897425715208) (lf 3424597) (lf 3424597))) (node (node (lf 864779649745617040) (lf 125359359197280) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 125908377182341) (lf 125356540411958) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040902830) (lf 1103509461987557396) (lf 16040902830) (lf 16040902830)) (node (lf 123155503644683) (lf 9932832788) (lf 123155503644683) (lf 123155503644683))))) (node (node (node (node (lf 1335429) (lf 119856096296988) (lf 104463671476246) (lf 1335429)) (node (lf 8338730055520019054755) (lf 837768490630152220) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107132035269) (lf 9150485882748046737466) (lf 128107132035269) (lf 128107132035269)) (node (lf 2023669) (lf 1130494776270176282) (lf 2023669) (lf 2023669))) (node (node (lf 1206973497100812292) (lf 12482723851) (lf 1044923081460219936) (lf 1206973497100812292)) (node (lf 97318390243469) (lf 1008926169741606940) (lf 97318390243469) (lf 97318390243469)) (node (lf 941365585509941392) (lf 1035953271506518080) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17248821441) (lf 16845717546) (lf 17248821441) (lf 17248821441))) (node (node (lf 46732801122323) (lf 1117015861950873696) (lf 122058944790596) (lf 46732801122323)) (node (lf 34638307581975) (lf 9150404814656219037748) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 981901275455766612) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195179) (lf 1130531064717836382) (lf 3195179) (lf 3195179))) (node (node (lf 15944730714125) (lf 102264782962746) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 8043618185729653817398) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 1130491476527284232) (lf 15369789635) (lf 15369789635)) (node (lf 3424615) (lf 747674509863337996) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4630585349) (lf 15302230151) (lf 720660608680460314) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 1008906378532012060) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410282221763) (lf 963872583295090746) (lf 120410282221763) (lf 120410282221763)) (node (lf 2040053) (lf 1130507970812559392) (lf 2040053) (lf 2040053))) (node (node (lf 1695889) (lf 1116998269764829248) (lf 104464745218086) (lf 1695889)) (node (lf 4228243495) (lf 900818893063913524) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 8265105225299742343240) (lf 14698569923) (lf 14698569923)) (node (lf 3211529) (lf 1130525564072607792) (lf 3211529) (lf 3211529))) (node (node (lf 7822230218758660702340) (lf 1138814) (lf 1071978764487606360) (lf 7822230218758660702340)) (node (lf 2039991) (lf 8265006135112823734324) (lf 2039991) (lf 2039991)) (node (lf 69825498701911) (lf 9150566962934502342742) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424567) (lf 6493974564656153624584) (lf 3424567) (lf 3424567))) (node (node (lf 6375858207) (lf 1117002668952191048) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 864791192469504054) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798886) (lf 1130531058946473992) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539321) (lf 7010438369321756573716) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221798021) (lf 12080021515) (lf 10335485978) (lf 13221798021)) (node (lf 15637815463) (lf 112163071459356) (lf 15637815463) (lf 15637815463)) (node (lf 990906280989769868) (lf 136351925076026) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16712130743) (lf 1130500274499485732) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214731785) (lf 1671307) (lf 127554758180906) (lf 2214731785)) (node (lf 4362477585) (lf 13423181896) (lf 4362477585) (lf 4362477585)) (node (lf 65427317923927) (lf 136352864600136) (lf 65427317923927) (lf 65427317923927)) (node (lf 3178773) (lf 16845930564) (lf 3178773) (lf 3178773))) (node (node (lf 7896026205551489900678) (lf 105564660236352) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1414162721943142426) (lf 125358017249332) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245099679) (lf 1008926171754922074) (lf 122610245099679) (lf 122610245099679)) (node (lf 3547567) (lf 855758701897170952) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293661) (lf 1117009266021957716) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289283) (lf 963870384271835190) (lf 117111747289283) (lf 117111747289283)) (node (lf 16712016103) (lf 1130525561656688652) (lf 16712016103) (lf 16712016103)) (node (lf 10201653276) (lf 747678907909849108) (lf 10201653276) (lf 10201653276)))) (node (node (node (lf 10268844169) (lf 1035927978913873974) (lf 104464342564896) (lf 10268844169)) (node (lf 96218878664867) (lf 116561923440668) (lf 96218878664867) (lf 96218878664867)) (node (lf 1712209) (lf 8043735284817523802176) (lf 1712209) (lf 1712209)) (node (lf 2056413) (lf 1103486373450989606) (lf 2056413) (lf 2056413))) (node (node (lf 7674638256168252833928) (lf 14362435670) (lf 8191237178713918963774) (lf 7674638256168252833928)) (node (lf 12550824099) (lf 15033794656) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 126459139686502) (lf 66526963769429) (lf 66526963769429)) (node (lf 3490077) (lf 138002265997386) (lf 3490077) (lf 3490077))) (node (node (lf 50031738724379) (lf 864791194214334518) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956087) (lf 1026943872423166004) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025212113) (lf 1117015861346893920) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178841) (lf 8781695088973470040072) (lf 3178841) (lf 3178841))) (node (node (lf 8265006124671624741008) (lf 123155503890528) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8412670170696942895236) (lf 1116992771602710582) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 909417) (lf 1130493676490096662) (lf 909417) (lf 909417)) (node (lf 136349643497592) (lf 936830092259754004) (lf 136349643497592) (lf 136349643497592))))) (node (node (node (node (lf 1597575) (lf 229387) (lf 107762206408726) (lf 1597575)) (node (lf 11611185315) (lf 954862082686615580) (lf 11611185315) (lf 11611185315)) (node (lf 127557309112516) (lf 125358017298490) (lf 127557309112516) (lf 127557309112516)) (node (lf 2007219) (lf 16442933274) (lf 2007219) (lf 2007219))) (node (node (lf 774698310208405636) (lf 112163072041024) (lf 792723700276658212) (lf 774698310208405636)) (node (lf 792728653582860428) (lf 125359358738460) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 1035933475868033088) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 1130525563669954602) (lf 3195139) (lf 3195139))) (node (node (lf 10182981046450943836164) (lf 1867787) (lf 13556711498) (lf 10182981046450943836164)) (node (lf 11437512780695877238806) (lf 918836590645035060) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224362949183415074970) (lf 1008922873220038740) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178801) (lf 76974940848136) (lf 3178801) (lf 3178801))) (node (node (lf 1279038238836817932) (lf 125357211713600) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1441187619047604256) (lf 102266795671606) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1035953273856082082) (lf 1130496974085505032) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457393) (lf 792710506137124876) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2483200005) (lf 136350985707640) (lf 747682206444732442) (lf 2483200005)) (node (lf 12282290339) (lf 100064014286876) (lf 12282290339) (lf 12282290339)) (node (lf 981896882577490058) (lf 119859250413626) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023543) (lf 1130514567882424352) (lf 2023543) (lf 2023543))) (node (node (lf 1302663) (lf 963880280480464968) (lf 11140792358) (lf 1302663)) (node (lf 11879702695) (lf 1116991675178090548) (lf 11879702695) (lf 11879702695)) (node (lf 1531272257522516036) (lf 8265123239698251857992) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3326217) (lf 16443228222) (lf 3326217) (lf 3326217))) (node (node (lf 10256632915856606773254) (lf 100065759117340) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2039989) (lf 9150449850652492824628) (lf 2039989) (lf 2039989)) (node (lf 69825364451407) (lf 9150593984532266614870) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440955) (lf 90169080578056) (lf 3440955) (lf 3440955))) (node (node (lf 14966595743) (lf 123158993764448) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 9150485880549023481910) (lf 14161584323) (lf 14161584323)) (node (lf 1071984270166999206) (lf 1103469879031496716) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3359103) (lf 7010456383720266088468) (lf 3359103) (lf 3359103)))) (node (node (node (lf 188423) (lf 98965107228724) (lf 7674584212968361459744) (lf 188423)) (node (lf 1450149) (lf 125357210992668) (lf 1450149) (lf 1450149)) (node (lf 5436465227) (lf 7822320312737077985344) (lf 5436465227) (lf 5436465227)) (node (lf 2039929) (lf 16443015204) (lf 2039929) (lf 2039929))) (node (node (lf 5436088337) (lf 981901276059746388) (lf 107763951239216) (lf 5436088337)) (node (lf 11879686289) (lf 1671340) (lf 11879686289) (lf 11879686289)) (node (lf 122060220809366) (lf 1117009269511618644) (lf 122060220809366) (lf 122060220809366)) (node (lf 3211543) (lf 16443326538) (lf 3211543) (lf 3211543))) (node (node (lf 10268893333) (lf 1409176) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150620029098) (lf 8043735278220454035508) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1008928926708908190) (lf 126458467762266) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408201) (lf 107761266884616) (lf 3408201) (lf 3408201))) (node (node (lf 10625756967207516225564) (lf 1035945572240769110) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 125907840344261) (lf 9150566945342316298294) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241481) (lf 1130493676355878932) (lf 15638241481) (lf 15638241481)) (node (lf 100065759780918) (lf 792714904183635988) (lf 100065759780918) (lf 100065759780918)))) (node (node (node (lf 1138699) (lf 100064618856502) (lf 8560145022098342395936) (lf 1138699)) (node (lf 6862972516324592599178) (lf 1671196) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6510223433) (lf 9150539929242110165056) (lf 6510223433) (lf 6510223433)) (node (lf 2105533) (lf 16845684774) (lf 2105533) (lf 2105533))) (node (node (lf 1812127763) (lf 1008926169741606923) (lf 122058542137406) (lf 1812127763)) (node (lf 29140480991253) (lf 15436447846) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691900407449987498068) (lf 15436709990) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3244321) (lf 1130534361910591562) (lf 3244321) (lf 3244321))) (node (node (lf 85232590831888008332066826) (lf 125356540624950) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216705591) (lf 15302295604) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709890896033) (lf 16644866168) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440987) (lf 82472767504396) (lf 3440987) (lf 3440987))) (node (node (lf 2885984291) (lf 15302066302) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852101) (lf 7896071256936496496698) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449944113) (lf 1130507970141470742) (lf 7449944113) (lf 7449944113)) (node (lf 11543830556) (lf 84672461881366) (lf 11543830556) (lf 11543830556)))))))
set_option maxRecDepth 524288 in
private def p29023 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6360dc818c814f0704053526d859e49ae1609234a4d30ba41bf8352a4cf03946fb47bf8f821efc8e546d98db21eec35b526585ce0d4c39d87c10f56198a8a9d1531b25498e2d885eea4c319cc0e383270729497e07192048f3f02cc05c879ea4b7496c167920f24bb031c2f8525980ca071c92c525b85a648d292cc32702a1492e173924aa4af09c405692010e2d1c563dc87148d4702341638673050e07ec351525580620252929c6a923bd49463d4870ea49f1bfc926c7a90d7148e60309238a4970c0c8d58352a4931f0439d4f078c0217fc78352478ce2023c21e8dd1088e3b92922c0dd01b2365a921c5e7194549063398343247f0cd41c6523da38e198a91dc4d91a69059e0238166a47300cc03551c9a392198a912d225012d1b0e3dd86c2a46f0c4c8ef52359de648ce2fd8eaca4631eec38b46a98d521c3a917c0611b1948b604480e9013d483636587b90d8148160448045013d314e3398c52832311ac0c851e988ce3b828f1c0611cfd3a8e11c8dfd83f60a1a6c6c20304710646044867123d1029e0458190800f19cc165800703464832003cef31d46029c16591ff056a021490291e3059619cc128832504b20e341ca83970396071c9168dfd000e37046dd8dc3243e36326fece351cae368c90f8dfc800f02140698006a45b11a47764ea3814e48148f18ea31de548ae0358001027d48a6049922785b2489636187218f761c82911c08f08d6032a053c251014d48863d486e09bf31b84354c7a90d9d1a863008db08d3b1aa43934007855e0b648ed871f000e017c34e86a11bf147f604180851c3147c607080d91b61029e1658673014e47c26fbc0890f3d377e3dc86dc814f19e4165808924320a7477980b30346072c0e381c3037a3a8c04282b5014e395c6fb8e151c5a399c06e846923fa02240c9809f009a377a053cef30596022490c8ea3056a02140de81c70396068c0538e351bfa3adc234921f04b2368a8fec05f23f9487e02f803501ae487603591d9815a476435a40a79de60b2c04492191d4607fc15a8085037a070c0e581a3018e19e414e8673014e0c941c6839705b21c7c34e86a18e2a09c2053c0890ce2029c06e80e10d4239048f48e3e9d473a4c12d85ff1d45486e3cd86ec8d430ad4042867108ce2bbc13887170d421b3405680dd1c26141c72352198ce6084414352158ce60e9490a5183a3060b6290bc3a507191a8e15580610ce602b48ed86cf072e1a8c1c6870f062608da90ac325071947c619283948e1747c43855213835a04fa908c7b90e15483e339920d872a0cbc1c8520b858219cc904c3a50721481e3dd86e8a40b19e433982a1054a0234163920384160a1a900c7bb0d990ea60de867305820ea41c851ff8ce606f41d38390a3fb03fc05686cb0d9a1b3c34e86a10d461bec37486e103ba05fc2978140a3f7013c04f51f9820205428fbc6e30f361c428fac13f00d647ce36e91f18f721ad28f7c6fd23db1eec36c51eb89ba055a8f1c673011a478a8f4c447087945de0479176a3cf1aa438951e58e2602b435486d2832319cc3388190a3c70b1c14151e1811606328efc203046d47763398671031906460848190a3b70b64056871f23b31ee4365479f809a027a356c6ad0f3d475e320868f23874524330514d811606421c7c64122990e361c780c50719463e27d847f0b9e463a39cc63b07ba14ac26546b18d621ce28d5d1ab0e750c060898219060146ce3b886650d5f1abc3da477ba3861efa359d1b30d661cec3bd91d586a6184c28551d38c86173433051d182ee066a8e7c77105ce1abc3978304a39b044c0b751cb8c821a428e4c305238f1eb4395c7bd0e5547163d686648d571ebc35587510735470e35987ab0cc947063098304a37f190433251bd8d661d328ddc76f098146e6251850aa36f193434851b58d6646ce3a6839ca3630e7418e874d0e671f0439951af83ae0e72396c72d073a1aac3a851ad8f7e46ae3e08728a3530b9418251a780f6109a8d2c5250d0d1e9e3d386148edf1ec43b751a38ef61f0437851a18ed6467e3e0877aa33b1aac39b831c8eeb1f043ba519b8dea46663d8872ca32f009c014859ea32b08541648280a3270b1c13f5191858a0a028c7c661231b15bc24ec7af0f621e3a249c493016e12722d3c6390b4d462e32683770635462625084be86170c2c0828130a30f056c0808130a30b3d9c8be8f64a3071c2c3dc871e86cb19cc1b58364a30319cc1b2517f86da1a1a8bec40b1ed5059e03180eb02ce01f28bdc79b0dc545e605e80c30059083e106820f0c6945de2388440a2eb03ac0dd816103dd45ce23a80caa2e314a422b516f8c4618bc270516d837e156a8b5c5330ae51e163dc8784a2d314a422d41f9816202fc0fa41f383f202cc0f9516795a60dac60551658af6458e236849aa2c303140fa515f8ce631621d7c3af01e20b828aec2c30be530d631084e118691396272862509bd456e2c0857f0d0d45662bc85770d0d454e6d685071b6530d63398c348abb023c1de91528ab315740638558a2af06fc2bd846d0abd455603180ef083201f28a9c44308d610e28a8c62b0c3a453e29486868913122424880caa29b198c8a5c68f22931eac8a3c7c10f7d4516087818aa287191c3325141895a12bc016513f85d20dcc1a8513d84220b14126513b894e142289cc47f19e5) (ReplayFast.packedGroup 6 0x1d22370c2b7254e068c06380c501721b8492d870f0f521d1c1c1868b0be238a26ebc0c50dba0d3c72b83b103b605dc51746dd8ce219cc36e8b968dc71b8c7604dc58572017406c80ad0d9e1ea438792430471312e06380c50be11b8e0628003254e47fc70986e3018e03141d292331c951c9e00192a7018a1c9c6258e1d23fe384a625c727072e1b8c76047a58f7a1e9430a46e39cfe000c06380c50ce647fc1c683130dc60ae472546e380ba068c3714727827a18b43108371065649e2364c083056e031405c805d0ce60d3c0bb8e9f050e4a7c0fd8dd7046e033c01880930d921c4a388c317056e068c02e81bf0dc74a3c371879b0e2237f2370ce25037e384a36ec52d027a1884339862b174614f42708b9488f319c433992ab06e60ddc62141db8ce219cc5d58c8f06fe3002001cc4b0dc239fc00181db0e021e6c3928ead01ae378a0edc0030396035c0d1805d03c6076c36e87b90d6a1c7c035802f006200dc6f18eb70ad602cc05c8dcb1d523a2475941db8346035c0ed81e31cb6000c0e592a7016602e402e8e23010603fc0ca8e4f02821c8c3938dc50f521e2475b8dd71cce1ae436982ab009e02840358073015a00dc23c927b1db5388e71285691c45396e00180d7254e068c02e879f0d6a1ae43dc87a90dba1bfc39181e31c9e378c70d4e4f8396068c07f81411b8a3adc6f1c2ab05b13716338852f0a6e49044f6400380060c4c72d479f80ba3a92370cec10346495437080d7056e47d2370d255254e312c06b81a3018a017470b8e7901fe4a3c91591fb0dc237140c987a91bc61d1c3cf8e4f1ce20acc1c0c34f070149569578e7e9c9f017494f82911cea393c156803505b201ac9268722a4574a9c70b80831896035c0d1819503b61c043cd86c724a9312e339839724560c4c1c68c4b255f0c5c7604ad1818a02e433981fb04062b42744c44d014139ee02e807298970e5c339922b06260e3473c837306ee4a9c70b81cf016602e433b86750ce6294c0c9819503ae378c6e28c4b009a0284744858d089a122c73d8407183148ae0018e7e9d4b00d40354e1580623a92001c0d7254e068c73680031c3648ac70a828525623862915c0d7254e068c06380c500ba07f48fa922b05721e2471487132569000e0d18e6d255e035c02e928f0dba1ee435a80031b9600c40354e6d81ae0aac8fa400380ba068c94786e30f361c4436e87b90d6a035c06380c5256647d403582b9000600d473692b5847617d62d885f49d4b06540494e6d9d4a0a1473652b38346035c958c2b123e94abe02e81a3255e4a3c36e87b90d6a1b8c3cd871101ae068c06380c500ba47d403582ab05620ae400180351cae08ec94f85b10bea3a92957c0d7254e068c06291f505560ac470d929f1c314ab615982a91d4d37f606280b90ce6477c11b8dfd1c6147d602e922b0f121c4c11b8009000647d2915c05d0d7a1b9491546a988d23bca11ec6a90479392e2f88e4aa55719c43398be106ea2e5a3a4c0ad07061b443cd8748a55338c41428e2ca54f05c405352a588ca02b2951c0ff035a02141a7831702fa4a3c901d2210dd5480600780ad24021a7a72bc6731cae3a4c0469202a5434a84714428584160a12950c34f1d491d763d4875ca53f0224339828d05054a7616185f0a41b4834056529b8d9a02b294cce93069e3a9a94bc08d241d0a2690b83a0850b19cc046828905094a5692781daa52718a431085c0a5234934362528f81fe04fa946c34f04dd4a2e253852f0a154a2633981c3250f0b041c85285810a09ba940c375073549fe15e8286a41f19cc907527b889a3c0a90cc7c30e7b1ef439e51fb80ba035c0d381db027e488437f46c98f121b2214bc08901ce0a5c8fd52178eda1d42907c211058a0a1a8eec96f237b275408d89508e3b1c7400791b58f121a9a357c6af0ee13b3e24e85709cb719cc90b47af8c82198a3bec7bd0ef91cee8da873a8edb1ec43d742438f7a1db20c6c2e70609029e3388673237a483c9408e21014e090c7538dff00be063471b81a723ba031406381c51d9649ec74a8287243200ac1058e790882396c1558ec3010e119490f8da50be209a476985ff1d9d49ee93d85f11da549ee234927aa3bb4a048ee527b8552021406e80ad0d9a17fc3dd8ecf0e2e096c13882031cf149be2ff825b1d9d063694086710ce60632568c2871d29090e05392810cf219c433a867324f6090c937928284874a0433c862d0c420cac121921904a20cbc14e8ad0a4f74a0433c862d0c420e5c56892790656090c93d5279872e19cc93f927922bd4a0e339928295a319cc5668b0306ea2b42941d27f18114a0633c808d01120a8441d527d81ca07ba92dc0610ce6477c11b8dfd1c31483e8de920f24b6386a93dd21904a20a728ded1bd0c3218a4920825f04ce16a44fd51bda4f646f470e927d06ea1864314825f04ce16a46c051bda4f618b431080a704aa0cac8de927f05ba2c0c1bf8ac4a4ff49fc1b9837f194549fe5fa8375176546f6314861904be099c2d480a70c5a188412a832b24fa2fb493d82d305d246f41a9527d8c52186412f82670b5249f464c51bd873646f439d527d85ba2be293dc6190c5219cc12f82670b52313293cc377173d49de8e38302a4eb09d438c87a90e1e36342d885eca41f49b40e1920ea4e7192c29b8690a4e30b9c181526f876a)) (q (ReplayFast.packedGroup 6 0x1b2623a929c800f001c77643a9857a4a7a13ac0032415001e3a480031bae37fc36486d31c06035c06780db04ea0b2c1d480069c0737fc3a486c90da63bcc15a86a90362020c02e80ad0d961ee43608e03000e3a9c3008dfd04e9380e3a48dff1bae1b243698ef300060afc61a85f9242a3b12364c7491bfe1b24369926b1d811b4e1a786730da63bca1d4cc3507523902364c749246a1b24001867324123b0261ac08f0ce230d2364c7491bae37fc0d880830ce60d3c36486d38d163162364c6d3019e036c36446d39d1e080c15986a90da530d623580f5186a11026ffc1e50e923bcc31086290b8a37fc629c5e718a605dc5564dff8ce62acc0bb8c589bfb00c404b4ddb81064a32037c26f00de371692687188e933bb46e282c9059a0a9c064874901063a5c02e8ddb1cfd37d606c80cf1b95376e10192748e3b19cc0468287003a1c726e2cdc51baf141c7704dbb9d5e3a641b886790cea19cc07980e91c7e0ed415086dc8e3b19e4339808d05060a1c065820b0e391d263a48eec986b007c0654749986a1d241678ec08e93371461a85071b7605ec0bb80030ce61d2476182cf072a0e44189839723f647fc71f4dbb9dda30d476082cf0a0e36ec6e2c4730be136ee6dd8ec29b870b3c2f84dbb859e498261ac507069e3a5c3708ee08e3b03a415246e18ce602341648287005619c42398440849f16c41c141a388de02a616485f08007029c3388673015206f40df81a30006093c3c38eca849f068c3388673187e000c0d180a9037e06f40dd86710c4218ac1a78dff09c248ec76440038006079694b8e968347068c06780db018e491c05481bf037a06ec0019297018a1884339862b1d823a5c127834f0be23bcc0f28ef90d16138477b84d9186d079605481bf00064a5c74b81bd1d820d3c0dd86730c56141c7868c35132607940f38c09188e49e4278833918ad1b266ed81911e1109d67658ec51b9a141c370424f8e9236ec0c88e068153068c06c80d7000638d490a81a301ae033c6e080db1c82064471f8003252e38c43398e3701520d3c1db8e39089a3082054c1a301ae033c6e080db1c82064400192971c62036471a80a9254e47f471b86c9069e391c0e48df501fe09d41278e2c84eb017401a81ff0e3a09d26b2c68b1ac92b467798e3d0e22118c0ca9246958f19c43398787869e30fa36ac6d5015909ce05686cd0f761c5c1a782728e93382c2838e048e8f01740a041a3800609540d18eac839b0acc1a7800d04e9068e06380c50be23bcc00181a3000e4a5c76080a71d2e0d3c8af868b1c7a06fc77641a38006031c06285f1000e068c1cc926f1da5068e00180c7018a17c400386750cf2073c1da9297039a4a9c339874903464a8460441a3a54e000c94b91fd034601743a34749a54e000c94b91fd034601747698747a3b61c9e2f48ca28e2347a477946e38d9602b2370c1911d851b761cc834f158d073695682ad1d29000e06380c50be2000c0e381cd05731b7415c82bb1cf11b7674782b71da507360e68ef2850b02b436687bb0e2e05120e6c1cd050a3bb2369c05d015a151e36687bb0e2e09d2142c6d3000606ec0e386790ce219d414283b50a8e1b7437086e31c5e39e47408e750d161c42371c6e30cea19e40e381bb076a031405c86710ce607ec0fe8ad1050e395c3458e311d321c461cc8507191d1b8e23481a300ba020c05686cf0f521c3c33a8679038e06ec1da823706263b0434586e30e2238fc28384788dc71a2c38883990dc611e2388c08308d219c46478dc50dc7141c75746dd8cea19e400181c703760ed423492a70346031405c86731c2e38747098e1b1c321a2c1cc8287117607ec6e245478cea19e400181c703760a141da8469254e068c04286dd1c2e38747098e1b04060e646e24285814e11a436980030376068c02e8083015a1b2c3dc86b50dba0a143cf92a8850b11a436981a300ba020c05686dd0dc21b443cd87870d961ee435a86c10006071c06285470d160a142838e99253e38546e945478106031474a929f1c2a3732142c6d30346151c2b48e9d018a19c494f8285153a06543cf8dc28dc3031c06280b90ce219cc220802b050e3a5a36ec4690da6068c02e8083015a1b343dd87170006071c04186dd1cf22b4413846dd8ce61a2c1a78c588d9319c433986c91c6d1b4e00181bb038e073495380c50ce219cc06b80d9019e036c7098e371c8e38d46e08e41253e064471886c99c7e0d3c2838c3e8707479411c40038006380a0f4c1690265073600181c91c050516101928c800718b4310813d000639fc39386e306e20c5c19586e10e921b4c0678711062e0dc409e92a7039a1b2407f8317056e031405c805d0ce61b741a78145046e07ec0fe82871cae394c14b8dc6828b068c33887130e1e1e243d486e50e8e05141c185370a7a076c0f48bd88da70c5c37080ff01060adc1b8813d254e068c02e8dfd039a1b246eb81fd046e1c4c38787890f521b4c3728747015a05142a183829bfb06fc71e46c986e24a9c33981cd1d6e0ec40ed86c917191d260018e7f0e4e1b8c18b813d0c5a18841b8832b0dc2017406c8c4b0e921c446fe8f188e230c5c38886e09bfb020c15b86731bfa3a7c1a78b9e9bfb068c06380c5017219c43398287005611048ed84671df11d2602e82b7062e036462586e10106068c779868b08d2) (ReplayFast.packedGroup 6 0x6bc0418479069e080c2a385438a863acc7208f0301ba4a922a1c45f015a038406f8e3488f319d433b85890ce23a4c7188e9f1d3610f61cc85070ad6321a142cdd7035e020c0018d9d1b62367c6d1806101c2117c142442d88ea16342af43a9842e00b2192c06125450b0e07a82bb88da032a13ac265028909ce9068096800b19c4310862b0009093e51683771481064631686210656000c33886731b3a363c6d291530be905160018daa819b1c5c0018d9d028a3692037d2930bdd001e1d29288800b138c2b14003814e001406b80d90006001c71a9235059e47fa003c27500073b043698007000a036406d800301ae19c403782bf1d4e0c9475e406f800a033c0378005019e035c06d82bb0752000e00280db01b2001c00186710ce60644237929d0dc23a9c1a7871d00060644237929d000a036c06c86e11d4e0d3c33980070ce203346fa80891122032c16680d71c6a18b4310832b065e058c0f74191800a036c06780d9000e3acc7628273069e095416186710c5218843399263187a099c2e04005800a48d40c8824f08ba370a0c8c0070ce219cc351878703210ae61cc8c008323093c0c886a9085a0ae47654191849e0644166845d0be106467608479087a1a8c00280070cf219c433a8673069e06448ab83b518020e6471e4191832219cc33880070d460d3c23c843d0a861c760ed8343131d150e1a78673000e19c4001832f066a30041cc8e4701e607ba0c8c007000a1a8c23c834f0a8609b433c86710ce606422a1c6a3069e19cc00386711886093c29c8c390a8630cc232852d04da001433c86751b761c740ed83b503da263a38ec0030cee18b431086750656052c197871183de161a0c8c19105422b2a23cc42d1dc9076e23c81da8d47093c21686a30d520ae477646e988ba02a2370ceb31d260b2438e424f800a093c91a46d3800e2b1a11ec0ad0d961ee438f823d062611e416c46a3885a1d8c0548e96887b10b40028eb308de001c3388673015229aa216c42d08ba118c77987491b8610f22fac34f062e2e5a21ec4631de611742f882c91d2e17b400386710c5218843398ec10b820d3c23d85d9182110b6568824f0c023bca192cd651d6d093e0018673049e0b3c1ca8325000a3ab46e180030ce60b3c1ca83130106017423a8e7f1dda0aac0d886a3015a494c74b424f800e19c4339824f252e10f2127c71115a210b4041824f1cf202a415586e11d29093e041805d15a20ab405686cd0f761ba421680070bda17d41a781810012093c73f45f58bea10b6041805d019211d42168e7f1d820adc05686cf0f521c3c9318e7f00ba36343694ad1800a3ab2370c2030dc129ae94c8c3e941719c4339834f0d16310a388c1af1d8110f676087871d2d10b60d781b11d95001612a8275000908f611e80ac839b0ac48ef40059d8210b4003800508ba073494e82b98ce21174001855f000e1c44772808f087a15748ab848b1dae2b44774840714d507360e6845d25390016002842d141606bc041805d00064a7415c80ad0d961ee437d86b50ce2157c2b28ee522ae38f40ee879f032a398414b8dd08ecf03d415e476388de3b92216c42d1d8110c63dd8762885b10b422e8463253a3bca216c42d08624a7415c8766857b023415e80ca8ecf19c40018083035e017405686cb0f721d9c2af85651c2511ce047843c886310b423a82b9010606bc02e80ad0d9a1eec3b18471000e10c4770442d9d8200160028007253a0732002cec1000e017400283a9800e07363388eed1aca3bca002c1af08ba020c2398ee11cfe0adc05686cb0d9a1ee43dd86c10e2e1d8c2168005039a3a5c1d480971ba101be6e683a91d29001e003923304ea01ba003c0071de6370c037c06f1d81314e0568df9028130d63388441811e1102003c00708ea48d400180c90ce601bc003846d186a48247624c35800e11d42fc8ef280df001c338806f01ae036c7034a0b88da3b9215fc6711c6a455c75942bb8ce209cc8ab8e3107523702139cdd507523a6a037c007000619c415d82b3069e382c238855f04e601bc15f8e050e93118c3a48ef280df023c338800708e211041de8ed704da020c33c86731cfe30d494e806f248e3b940489157054238f40ca8a0a80df080c01b805d080601ba61ac67108e218a431086731de617142318ee522ae2b446298a52857f023c3388441077a007c21e82bf186a032c07391689c273ba420684829c173b8400382bb04e60d3c22f845d1c0a4a743884e0586e219e433886750ce63b9475691571c7a0ed4701c399181101ce039924f03c51b862f6824f80ba093a139c2bb0566020c0d7805d04e51b2623a8748857706bc00380830ce219cc15d808f08e2110401583bd0d923a5c3708287057a3bcc7568ed708c600dc92392251c151b263388471011e1104015837100ba19cc74b920f0dc20a1c15c82bd015a384c77942bb800e1b243888e03057606bc74b8e05000e06bc04182bb00ba02b4709c6cb0f721c7c7568e0b857619c416c83990c02381e71e91571dc93816041805d015a0ea436587b90d82020c6fe8dd09c07001c77986c988ea1b243a4c2cd0be11b263648dd703461d226ffc31723e9068e7708e9708be068c7724dd7855a0adc73a474988ea06bc2fac08300ba02b436787a90e1e3a5c36982c90be91b4e02e86731cfe3a5c04682c91d45))) (q (q (ReplayFast.packedGroup 6 0x16b2269c63b09a5133e31d84ce899718ec26544d18c7613421b3c67306cd0d8e339836286bf19cc1af46cf811645120c5c08b031506260458188831f022c0c740078856001a0edc08d03b51b36033913c8d97000c6d646b98006368a354c0031b391a8e0018d9a8d43000c6cb4619800636da2fac0650376058c0a84589a52a01aa2a3c1bb00ca056c8fc4543810603f40c9817c80e715b4206807288f3113424b44678d721ea439182d8887b036491c416180ca06ec0b081508753195433743a5847a1c6215cc2ad01ba0ae21c0c7210e2d0afe0d78061062e4a3a15cc39905b10a162af85610962147a13ac0f3092d001e037800704e90a0e2f38d5e84eb0994037867305820e941c881cb000619c48a9924113d109be3dc86e681270204069803b012508f63d48707043908e600791b50e2507ee07d813e83cb00a41fc41db8ce649fa0d1c58709350336081802c80df4a9c001806f019a09646c940cd80de000c0ed806f04b207941a781a3019a01bc94b81fb0472094433c86710ce611e211cc0030d92454a0fdc0031b4619c46dc81fb050507960f2806e819b0334037800303b709646d240cd80de068c33a8679076a096494b8003019a368a0d1c25500df01bc05340ad80964552037cec104ea19c403780ad03b6455c0d18eaf1dfe180477a41a384ea01bc056867103b6455c0d181bf047208f20fdd15703f508f60018db901d605b40f741a38ce2455c6eb81af0106068c11cc23903f609a47834239839e000c6d182bf04d217f475d41fb80061a820d1c3970ce2455c75e8f0908be03840d141db80de09d4001826f03f602b403782750006076c75682391b6609a411e42838006367c8a98a0b1b65076e001862d0c4236e478c850703b645d419541fb80de09d400181fb04df36b47578eff04d217fc77e41fb84ea02b403781fb1d5a05141348239047b17fc78b42398ce2141c6b241fb8006186433886291b723a3c78c816d04c2141c134832f0b522f6c18b8e0f0376000c6dc80630c4218ac8f540ad80de09d46eb86790c5a188433a83b5015a08e47408eaf1c7e01841cc80dd04de3be40e4823c834707ec74740ad8cea19e413a83b500de375c0d780830ce208e47408eaf1dfe38fc030839901ba09bc77c82830abe068c380879b0da21c9c056428388ba07ea137ce3f1dfe06bc04186710ce61aa434580ad191e303436581770f721bec0f085691ded08e613a806f1d5a08e471e423d86564a0a11ccdd71cfe03741cc81af01063bcc23381fb80c2476a0d1c56503c506460308238819b000c3398d9f0572365a037c06f019a0b2492e406f8cf209d4066808d059219cc141828704160a940c880e5003a375c0d780830dd2032c237847523c601bc0d182690592000c6ce915323e2498c11e41a3800609a46d14191819a09d46eb81af010606447408eaf1c7e01841cc80dd0dd2476a0c8c275019a0b2492e8679011a0b243398283050e082c15281fb003a375c0d7808300061ba40c884750196038c0d18da2832319d433c83b51bae06bc04186770ce206440d180e3019611bc2c491e304de3a14717843d1d1509be04181af1bae150c36787a90e1e498c11c41a3800636746cb924500c20e648ed4191800619dc33886750ce6368c71a8eb701c6141c065846f0b123acc2b58c8718720dd46ab40cd989609d46eb81af0106000c33c80cd1b5a3a0474c806104060d3c0c8871d1d323abc33c86770ce219cc1508dd301a62b2c1378acf0e2e1eec36680ad0a7e3be48ab85f483233a641a78eaf0cf219d433983b51c0638fa066c6290c420a1423781a301e63a5c2a380cd00c601140b683a8819b19c48ab82751bae020c0018d9d0322454c0308203019a058c3dd870d0e8a0e0491b81da870301941a781af01060e5c1c0831302a203e40c086ed0f361c6c1374547869e09d433c867305422b3223cc29d15950ea603e841d0dc1068e13a86790cea19cc1da81a31ce239d471782b9869e380a0d1c6750cf209d41da82851bae020c3398061057211e40d1834f0406151c36983a904de1c643d4870f046e0ddc3518ace8da7000c3398e031b2d151e13a8eac875319cc60441a38ce211bc2af85650ac619d433c83b51bae000c3398d9f1d2638c41cc80dd0752068c60443a9808a018c044862d0c52188431581db065605340a59155078e09841d441a3835e020c0bb81e10e021e6c36881a3015911e633c86730542151c7498dc71c6206541cc8a60885b1b4405642b98cea19e413a83b50ce60ae42168e97069e1b4c23c85071c06391a23cc0450cea19e41da86190ce218b431486210ce611e2369c0450c3219c431686290c4219cc75b850708f3076c195816522aa09842d68c3a885b19e433982a1085a0d3c23c86d30a0e1b7472346d38ce219cc56544798ce219cc71a8dcb1d6e06542838a48885b19c47498dc71c623a7c0ca83990a0e296a15cc0030ce219cc6cf8da31b2e454c1a782b8850b09d433c828508f239c41a7842d0da61c76351871c8da719e433b8673054217d622b8ac8885b11e4738834f04ea39d433c86770ce219d433983b51c5e0e646008507085a3a2a23cc275050a11e42fa86d30e3b03ac90246e18b8217b2369c6790d47098414e45f58cf219cc1508e970a8f0d3c566447984ea375c33c86770ce219d41da842d00c2) (ReplayFast.packedGroup 6 0x46c2816c7430f89400e7df81991f053de60c981951ef13ff60cb8f909fc7052c10ac4a909c5084e10982150c693e8e3be878d0ae13dc62b080b309313c6603081fd0d353c5e07f8c529e1b021c23286e29e13034c06e8f1c9e0f15a42b68f709e07070c1ae81889dff19243474efd81e206f40654ef981e206fc0654ee9a11243f48728ef9037a3ba277cc3b1074e436a024c04900f91efe3df87aa9def019427247059c7a450a35fc7050d7d3bd6815902d0b66403a779c6950d0d3bb60d680ff02f93ba6160838a8f4f03fc0d687a702813b9606d845f18a53b8604682c701953b6e06c806a8db3101c25e86d900d93b5e16083928db31b6408f4ed3876e1a7c35b4c5380be314a765c1ad02fa480c0a04dc59b8a4a12764c20325093b1602b802c9d87166c760c65b0c690e0615482d907024a1275ec2a903fe09c275dc1c10212056275bc1c306ba0b1c1c546d386ba1b4a759d1990ea13abe29384ca9d5b12c428d413b8206062209ac13b002a04d2754c3c9097d3a9e2658ea58c5e169a751c4ab0e713a7e16383929d3b12ac2654e9b81d212621fdc5dd0cdd0fc61f8801907f53a660288449077a0fca74bc5330ae13a5629184ab0999144629e85109d2712ac268435586ea0d52747c3e909a1139e32e84e69d170f8c744c4a9099d3a161f184d29d030b9473fc377063939e625484cc9ceb0fa42d64e718e7e46640c64e6d8cba052c2704e6787c6169a730c5990059396e299850c9caf01ec2144e53a3761dfa727c78d0f1e090c3b684c10c1a1992725c5990b2e00b2723c4ab0a31390631c86869c7f0dac3434e3da42e0e7271cc11b033d38de1b8839c9c6b49243784e3185ce0d5a717c083010238b60eb819c9c531db43324e258946143a711c08901ca032a70ec68508a5386e292851e9c330144050447388e611041de91689c2f38640d68e169c3338647fe81b5209d38660d981af036e400a4c7c0f3131d385e0d881af20350aee0df80f30575385601e82729c27439420390de9c1f412c7f181971f45382e2aa84b10a311ec60e081090311145628a86ce8b1702dc05a85f08b13162c33e8584894b057c0a841cd873206a42c4413f83660c5c09f41218f620ac4101805d010a00cc21e80fb0d6a1adc34d92110e2a47b40e6922f250a194418a83170b22492c1a981210e7e12943a14e07896214842a585189c0b040c0dc81889c07456c0f94dfd8b3e18d26fcc0c503dd37d618b82bf23ee08da6ebc31701f607348fb813e9bab12a42654dd389b205026e8c1fd0f3e1c2c11b4dcd8d6e372e353821c9b8f11843714dc180ca071c0654dbb8af607da6dcc15f026136de0e481509b67010c1d24db1819e1e0601887809b5b033c018806a9b57032424a4da58a561a1a6d1c34f035e05f26cfc39305e24602167c1cb059d36760ee86ed0d49366e25487389b2f04040ac4d93862607326c7c1dd012a1b0c37e4a0b88ea282a167c2cf22e51b1636d86c49b1b493c0ee47818f0201aa6b2c2e706a108f611e86c49abf14ac2664c3fa2e20fca61ec3030e561d3c1cd4c398ada0772619d17b0d49304605a80b307212e5e0e7816e95a300ac1fa46d78282377c36b4acf83961e5a566c141240605fa565c16903dd2b261a6838a958f493403647b181b20aa43d84a6b8c7a18dc1a54a0b859e17ca4c7c57b03e9224608387388f83013c072829b013d1ef62d283f68f77493403547b9834a064c01985888f6307fc01a82711b8a01aa3d4c0f303e11e9e8f9806a8f4700ec1d2c1ff074a09c23d0c72707391e6e1e083bf0c691e6603591f30dcd1e5e16783928f2706f40f747918e661ca23c5c7190add1e26353878783fa08723c0c6b70d86025238fc0d3055607f411b92110e3e0b641cb91748ef3456c24d4771a46209c2039c05d00e51d8e040922884e70204139438380c20e0a3b0c64724c91d6e0d3921e8eaf171c8c241fb834e07ea3a3c1a70e8d1d560d38e6c8e9702046fe47498006454a3a2c40d22f901ae02e806a80e30174038406d80ba01b20bec08302f908de0308236812f020404b409981020262138c08504e105fe041817e8303020c0c0442f810e10ba11dc0610475050602f81408287017c0a1413f80be04fa04ac08101290ea631b83a88e871ec43d347378f621e5a398c7b10e6d1bce3de86f28db71ea436d46e38f721b8a34dc7b90d351c9e3ab87548e431d5c3a1471d8eae1cc237cc7570df11c663c987908e2f1e4c3c047138f261dc237bc7930ded1c3e3d087988e131e843b046158f821852383c74b0f151c163a587788e031e2438446ed8f361c0234fc7bb0d3d1ba63dd875a8d4f1eec38246158f461852007c6a7001d1a96352800e8d3f1a7c007469b8d36003a2c4c0d700ba16220e6c06103991b9e07f805f2425150e0d285428dc302348ca46dd811a4642369c08d23250c2e029830a8da303cc8b24439811e10e2052c089014916a631c85a8862318f4188443b811e10ea21fc08f087d0936033824c850f0234143427f811a09fa140c08d05010d8633983608cdf18dc33744cd8c76133228dc6710a351476338851c8a3f19c428f45198ce214620a8c06502a1055e032815682b301940ac407d80c601f2050c0890141027e044809e81470224051415580ca05520a9c06502a516be31c85ae8b5718e42d545ad8c72)) (q (ReplayFast.packedGroup 6 0x6c008863d0c7604da003c0c300c6007c61a80070d95233e91287df122e0ff406180b100c6233c48788e309f23d9c88a84032451243e4678063121e3d9c7af840524b5243e46783fd018602fc058890f225244542019123092a14ac26584a92419243e208925a919f4894467924f24ba0fa44875261817e02c40b481f0a4bb11dc3ef891707fa030c0608063003e004447183f709f23d9c92385d504ce439430085f32259493e91287df242a493a92dd2250fbe245c23c84f30fda23c409691f91096246432e87af10e649563d692538e5646a2927c917018202fc0338065217a409489184f909e61fb447188f123f219741a1887307260c5c87d51fb80ce42fc8fd90bca49b42a420690a6a48f491c206840f2255491e8918411224d11e60318f2908f2490e7f6840d1fdd3fc612184c488f3018c7948ff100ca0ff406180b1242a15ec7f7816f080e3fa492387eb09d61fa474a920508f23f049218fcaa48f018c032857b02de3f2c00f8011104a152c1f99205089a3f04921d2431ef51e060ca8780a48706543eb4b9780c601945cb52258aca4892920c5950b5148ee317862309c548de41181d7116d48ae15b8dfea44b48943ef9237245613ec27a84ef125a23a43fb88f9025a47e442e89390c7e197443e91a90e52451c91cc5e70d1948ae23f83fd245548de23f83fd0fbe48ac27d84f509de23e447492338cb247e2915c0c3016248a624d91228b870cf409c45bf8b86188c2df522588fe0ff406180b109363fb290fc52b1cf148561fe917e8f7b007c00887bc8d8b06643624f859f0a40d40cb8f8c9f0b06640c98f849d1f12a42958e8ea4271904346520f872643f2906c4ab0ab52b1e0fe8ac6a4170dd48e55209835a3c5a902c0bf0036062a901c0c1017e0e8c1c946c5812a1b1408f51ff8e5a063261ec2e5187947f632a91f8a3f7019c031840d1e89230646084e909ea22fa460c8c109d623c23efd1eb0fbd47a606180bf00ca15848f4855e8fcf1fb43f384ef0fd547e603282148fbf1f7c03290288fbf0d141a48337017e019c86080c10fbe0c5c1c990fea3e3018c7b451eb818602fc03285610abe19548f4c4b109c5478e00d80110265469633880c30162469424a5131a18244bc2d99130a3bf17c42e151db8d221e2e3c587c6a3770ddc8db91b58736468e39387c8a32b1cac182519385a609aa8c8c067230b16542e0517f818602c424d4ac785560e0a3b4c62f0c66085a3b2c36b06c1120e2418ac70ed1011602280e300f91d763ae8764a2fb11241de8438a2eb141c0c05173816202bc1de80550059056e0ad8152a2cb015421383f4886b149421a8e0a959b06b407f81931599455e1f780530b59454e2c18ef7091141060798586a06740cc3a0496b92d6253408d89d08fbb1f5c3f4811b0fb940ce38b850a833b468c0ce50038ce60da43434fc98c8619827c5c4a91ef3197431a4f318d2e45fa405c60d0c1e202a707c4ab0af6146c7028e94926f06f477048e18c82198244cc59511310f9e32e84dc87ab0f541f3802c83cb00540f248bd86ee0e72052c0510149229e044808d045a0a8a451c3e3084922662e985a6910702f4057808f011245ca43dc48b0b1921960e7819a90870c1438e87b70cc920c632c84e2904b149c73c48178f5a1cac938480d894613023e5c08f0116148c3e5480b89820c14400c71d0ee50a86044808d05411f2e255851e8beb022404682a2864317d419043958a5a142a190c3950642008405c815101760e2c3e58349104908961b782248f97058c453439591320e542fac0b9004205441908347107e0db4044808d10190e563e5888306ea2192190c899064221ec1bf893686430c8440583950d0a0224046880d10010e5605c80bb072a17d2406c2dd054117d601080b902a2057c01085f51145202e1908899101620344324225844a0a8a406c6850112023441882a105460b4c10c839b0e9e1cac93882251085202e1908685113204f4044808d05d2191c405880d063a1cc43a8839b05a60a84400480b817202ec1c58899004205440ac80af011e205c4058e0703ea229e0af88a38112022c410c8a32005202e8b2880a902f191c174813d23210c8605c802102b2455c44c80bb22ca0c8440b880b072a2082438c6472325208605c802102b2455c4388e7902a2454c0448821114607b44708fe5032e3e92451cf791f92065c7c548218112022c8268fbf1f0623840cc81ed2065202e44c881710e2191c174813d017602e4044838b114e0dcc825831d1ef20d4c39e8734864302e4010815922ca39e444c80bb0112022c8ca838b0642202c432817711060dd47df8f83033217d48194321a30a0c843e5c37322f90c8609e882102ee191c174808f011201fc046808b1c1e0d4c7df90411f061cfc3a0803903321cc438b904b20660c8445187cb22ea0ac425184f91e62142c45e80cf00da11942a091d8a30b191c174813d230a20341b99192a30b00840bb85f5230946c68ce87c4a007400c8195195817200841a18150a30b022404591851f85464e18e86650d621eda8c8c17706a6467439f5185a06e06647c4517d86fe22f28b9c49b08ad459601080b90949457e299850aa2af023c04591558962147a8a9c37f12194516018806d227b4a443a547918c8e0ba418287910639238647084f71201412e32382e906e6) (ReplayFast.packedGroup 6 0x3bdc8fa8dff06260c6418a88cf082213643f58349067a23e48e48848919f000c7f78ee721fa1d7c34387cd818202fc34b8392834748540318f67000a068c00387cc8fab10147af47cd8a5a1d7c77b806500c605146d48f4f1e5a136434380c1017e018c34b8581114a3ce41cc925d0fd51e5e31785ac8f13098c914475f8cfe3d0c2c346cb8d2e1a1c1d68586800f018c0038f29000e3fbc20882671fe515e692181a380c63ca2003c005000e02ac33f852d07fa030c0588f430345001e0558005000e0ff406180b104ce126c12f86950b0202c41fe80c3092e14b477b806500c615e47b38f2d1ed613642e788f88af30c9422686cb082242a484485791f591b2e84690ab1f6215e606b87d4864b0c9488a841122310c9620384092255001e29683fd018602c400386cb249e05a4192858709360c322bbcee708f3101c76a430d9dc6100c76a4007800e1a1a10dc52d1dee01940318f391ece3c1c79684d911e102ae169806304ce02ac3a287cd1ec902ae3e680630eae3dd2002c479119e0014055800307fa086c2bb8407081a444c771830c8aef000c1fe91231dce100c88a830d9bea489a10dc479119e00142bc80ab000602fc03380650aee15ec1869027217e422477380d7034e086c89586870ebe439415587551bfe0c4c87e83a30f2e17fc896475f84be42a401a8067217e01ac3c486b688270ac4917421b800a0c3446784790af215ec84480d7244a086c88a803700d60194813857b2112069c06b8067217e030405f86bb0dda078c1cb826721ca1d541cc8313241d086e2e38065061a409c4678479000a15e42bd908901ae019c85f84770792098c20990a90ebe00d40fe879f0e561adc353826721ca1d548d4821a861b001420888cf08f215e42bd85770156000c186908d1dde3c243438fe3240644027f1c0652056069c06b80672456430a784ceef0006006c00883351e121a1a417c65d1fc50c360028411080e233c23c85790af615dc055882f21020c341338e12861b019480f8ed500ce42e4001875506260c5c879830d07461a1a186ced50006030405f838b0d0e006c008830d24dd20be05883fd0186125c4678479000a15e42bb80ab0006493c221882f0d0d430627984eb11d120be1fe8479061a0014208801b002204e409884c707d247f441780c3017e0dac09d8e1b0ac5374606c8067213a3e543ead13d0f3d15e6055800307fa44a47758407081a445c892920d2326161a055c0ab0f9a15e489490e70822099c89747cda48e099c871840d21c902ae03380ab218215e48fd40ab81560aac8f280d90f9a44a4854857904c6491a3e6c411081a1f343e9c1b31bfd1f3634a8697018202fc8f883930f9a48cc19a87f68f9b0cd43fc40ab8556479406c86950d2e030405f80ab0f9a49e42068dd106260c5c1c991f08f9b07f415580d90eaa1f343ad87d30faa173c3d79149236d47960329027205210342bc902481570aac06c86950d2e02ac23d925b24d622dc2e791e4a4b71a5c06080bf24ea37fc92d5279a25215f4844527580ca401c2be9028a4d70aac06c8697018202fc1cc925ba3e20e4c1898dd0a3e343ec2bc90fea3cb22dc45c87af0c8217a48a4868c84ff0e641c74005919e11e41fe806500c647c4002827f0eae3d9c8fd8f651e5a3dac1ff8f5f04c63cfc0fe91e50d2e1a542be82671e723d3c06f925b24d611ec3e6526b80c6030405f925d9eaa0cd41c951e580c637d46d492268f9b0aac0d3805b062e0e6411b87cd23c9496e3f187f90fee0e64919c7bf0f5d489e2c691938d0e3d0e0b4801b00223c2618681309beb007c00884c9075714a41f9427f87fa030c058827f092d0c3e1b5818884ff018c7b38479119e47c413f8325061e15e42bb800500c63d7c202868700c63dac1338f4f00ce3d141558f3f03fa0c341d5801b002249aa1d5c30d00ce018c7a280651e5a030405f801b00223cc41b5813b02623ccc19a8df507163d52192c0631b510c3e0318da90af600148ac8f4304c60c3c06080bf0036004400e813902623abc19a862f0a2a169c118828f06d60a6c192427f919e11e48f8857b000a0ff405f801b00220074226924f22b20c3413f83ab1e1204e41f48231051e0dac09d91929e13006c0088130875711e446791f1089a0ff4927827f000a4564186857b018202fc058801b00220eac784813b24ba0b8414581312327030405f8335064b0e2c033806500c63cb47a28f391e3e3ccc7a58f55032a0c92784c0c101620dac170925c87573c240338063232509fe2bd85790aee400c1d58f4304fd001606180bf00ca00127a1c30f003600441a181308757018c1d54f0987fa493c22688cf23e215ec2bc857700c6098c919900304fe0eae784915907563d3a784c063000e1ae213fc39705a609fc1b682a484ff018c78480c1003a09fc92d8f431e7e00ec91380969e87019c03182ab05523d0a92dc0631e3d48ce23c85c707fa493c22188cf23e2006c008925b22b20c34919926f86d649ae098882f905a0d2419a883d105e49963239263a47a46a292ec0631e9d48ce23c83fd249e233c8f8844324b6456418680bf0276030c92e84c707d2386c2b191fda46647f42f1525d8036004409c525b818202fc339839100dd493e00f80110c7618e41fb5229889a0a9441a520d803e004422584c907e5243e0b487ea8d97)))) (q (q (q (ReplayFast.packedGroup 6 0x19402d806b0d6a1aec6ef826f0dda0d640be90bd204a41540fd81931dda1ee415f8313069a0e5c1c590fa82fb026400180d7006601ac35a826f00ca1034207847f0fda0d0c19e8335069222ac4258873122e0b941ad8fff10e2069407e819306e605f21adc0d7006601ac35a8ddf0162019c00880fb034e0c640c9809f207a0dac09f876111250d661d1830f0132000c06b83ab1f0a3eac0d3847f03b90c3e04c80d700ce0c3c1d581a706b63eac7ca840f08fe3ec43f682671f3a1d54189834306b20aac6ff8fa086b3030405f835907150d6e0018199061e0eac0d3809901ae00cc05f8067003615f423f90bd03120d6c1ac90d321f60ac46ff457d834e035c18c43ab800601948128f7f08fe0eaa187c0bf0162006c008830f013d0eae0cc881a8747030405f80650756069c0d281a91ffe405c2be83a306b20e422bec3ab034e01940d590291c02018c0a2915924290eae1fe80c30162126c04c800301ae00cc1d587bb0dfd0eae2b280990006035c05f806700ca006c0ee819907563e547c28f7f031215f41ac835b1f42375c7cc457d800602641d58199022601947bf8dcf00c605148ac8faf02de3eb477b86c48757064c0318145022602fc058806500360044050844d088e0eac2be818b1c0e1a7c76a901f22b2445c0b791150d8b13643f5469f80c605142038ee7016200440508447089a14a404f811300ca018c8ac851902de134c31987dd062208b43f8457da0a2101c82b43ab8162004404f819301ae00cc05f806700ca016c00d829305360dac0c490532072410c828903d1ffe0edc3cf80fb0afa1ada04cc06300060eac04c8f66876706641d9458581620044148809e8afb0214101869e8767034404a43ad8cba0caa04cc06307fa02fc058801f00220eb425d84f5097a13e47af83f30766026429481f503e20d1c48b43b380c6019408980bf003605bc36b87eb0fda3ccc272854b031502660318da9028a026434383b303f215f434a80e19dee23e204cc06300ca3cb407d80671e8a02fc00d8df502821b7c91880991e6606246c6834d06b63d547a582b71d91026603180651e5a03ec0a086df0d86007c00883f300ce3d14058808301323c7c74c844d013e3d8c7b282930532117c7a7858501c23c5a04cc039032e02621d6c063022602fc00d83ad0d8a062c79946c580c601947968113075a1b1478f80fb1b52051406180b1002206b40a086df240e028404f86d70dd61f9c40788dd11de134c0bb917d111e3d8c1b591750d0e3da42be916c901f0194272921f11be05dc446836b0d0e0ecc2be81f88fcf018c22784511eca0ffc7af46eb9022487c40746d780c601940898f3902de064c3eb46c580c6019479680fb240a3ccc0d686d70dd50eb60328e9511ba1394296854b0fbe238c27d88e88757000c03180651e5a044c1fe80bf0162007c00d80110fce1b147b28f670e8a136427984eb07fe3da47af83ab1596163448783ad1eaa3c1c799920503123a5428b836b013e30fa783c06300ca3cb407d80671e8a04fc36f91ed24620adc05880110dd63c7c3e0809f05263cfc7a581fd1bb51bae01c8197023d0eb61d68063018202fc6c68f330722018c0328f2d01f602c4008834d06d6027c78f8039032e3bb436dc11f0db61baa6c6c0bf003636326fac06300ca3cb405f801b036606b47aa8f331b1b0d640c4490f8756018c4874acb80ca018c336857d02de1fda1d5c01f0022149c1d5490f9b52051434346c58006018c0328f2d0fce243c79c80fb02260ff406180b1092e14a47b3816f09d61fa4269844d1e3e00e406886c4921f018c0328f2d0af63da426c8f66919f169c460c62f09a11f9e03180651e5a3d9c3c4c4d909de13cc3ef89168f0314ac25484d08ebf019c32c85c08b0b0aac1588f488af30c5c3aa43199b1a01aa18ac5950b4d07a60fe8236800f179c2da40058bce0ddc77f4003800600142968ef707fa007c00d8011000e14a429383f303d23fbc09c833d0265086e322866483d3006c00881e9027204cc1a090c111ba13e447c41e980c63ca42038fe8800f001c00180050a5a3bdc1fe80c30162019403184950a5607a47f787e7043605bc1a381f883d3000c1fe8007018602c424a867d0d021a148d29205089e14ac002852d1dee006c008926123c604e41a081e904370ff446090c111b907a60318f6721123eb482b81a381ae1e02003c003000a14b477b801b002215e400392610436068c8919089080615ac88a87ed0992170a0d1c3fd00ca2304203840d2226409426484d911b9001e00d80110b12149c0f44003800a001c00185790346018c2968ef700ca3d947b38f2d0ace1364478890f0b09068e2968ef700ca068c206902509b21fac1a4816911f2162427d88f08347491c8fd852d00ca448c872902708c20aac131924d03464984844856b0fa21d6a0d1c0bf0162160c2c286971595000e0028007034648542968ef707fa030c058806700ca000c85f8fd5201e101c20884d90ebe42e418c90c28007001400381a3242a000c29683fd018602c4032805b062a38048138fb92026101c208875f01b20aac80f902b04c6456c24b900b200e110c01a81ab204601ac78686b4862b001400381a3242a14b477b83fd018602c418a8fdd1c2643943af841109b243a418cc789092d0c5615581a301b200140da92150a5a) (ReplayFast.packedGroup 6 0x263a3a5c0cf0e951d5e0418e208e8f0dbc4534515838a14523a2c083010a38c2164c4750592032a380c083010e127c255850f11fd0f9e1f385468dc30d841b3836b0dc11bae080801500520fdc90f83f4839b00cc0e640a381d2028a373c1cb0abd06c60d88ffd206d1b7629384cc8daf193c322864b1b0d1b2e2e585cf1af51b1666c85e719a51aae92387568d3f491c7b987451ee917be5a58caf023629ba2f6cccf0b92332a0a1d1f7028505760fe82b7046d04ce023810102ba04ca2dbc4ab0a3516160e2813a8aff18d43cd857d8b3a00b22bbc64123861a322adc2110db914ee0198eda894b040419184a48a2f082412644bf8bda03242f7443d8bce1a3c3e287310e6e0c6c30885b6876307c479881ee875f0ebc47184f111b90ebe27b84ed11e10eae3f6806509d213dc3f587f723d613921d1c52b09a10d6e25184be86b31dec34643198d56199a186c31707350b86281855a852f145c0c5428d834e0374629426f818202c41a182e083f718e479841b18332064c7c4412182421faa0c0c06509ca030c05f8e950abd04861a488f881570e842ba87190ea5026631286330655016e380821c800702ac04c80030242060402d90e5081a438c0fd8f9d019e00cc0d886b700d506c606780330d86025a02dc1810156000c04c803300b606c40fd91fb087a1adc35382630f0e49320d8c0b100220a34050405b84de03ec06c811307fa02fc033805b061a491c18c81b10822430c89082ab087a1ad46ef813f22020e9c4c78297225d06c606c80bf00ce016c85f81b1223e0aac21e83a70d6a263c14b91288633007c00884430aba3a541f9430d84de036401983fd061a47ec21e86b70d86025c7d5830f881a3eb2186c0c30162125c22180d9006601ac35a86b70d86098c6e882ab012e1b4402d8faf1f520a5e0da8f0c84df03640198065204e1034812806b0d6e1b0c0fd80971efd07ee0588011089a02820c0c0ab0132000c14b92150af615fc03181450aee1b2c0c041b181b2019c0329027217e43f415587d283030484031814507fa030405f806700ca016c70980d90aee07ec81390bf01f610f415586b51bbe09bc09f90fd22fe456c2bd8d8d2252415c0d880830dce1b8c0a083130a760e2c1a6818083f70ff406180b100ce0194203901f217203ec21e86b51bbe126c032901f00ce42e409f90f300c605148ad857b1b1a445c82881b11ba50486090826703f50afe15f84030812449a15fd113081e446214bc297081a101c8894297a22a100c891412184ce0ec409082d3039e018c0a283fd018202fc058806700ca006c92382bf03de263c1d7828b06d60cd40c4838b052e385c20890c32056435c6eb9100857f030c0588778852f019c03290271f5a3ba485f80cf02f904860908267051b491c226832483f70ff49278eef08123b52090c0b100220282055c0990156048483681fb082242220fdc267211905f60d9922a8243000c03280ab200e03ec0339063013202fc00d843d05561ad438a8ddf027e41dc090817d1f0a3c0c0c49069069a3b220bec003013202ac0339063087a1adc353803301620044050817d211a103c2049087089a42020bec06720c61e1c131905c8243019480380fb00ce418c21e86b50d6e1a9c8f686c301b200cc1fe811f09760484843817d210210241e5908d012a3e34131905d1e32021c3e78447210905f600f801107e6113404a8f8c8243019c83183fd0806103c840908d0f7a1e1c82e40ab813201941d18121015605f40d39025081a409a0bec0990006035c019806700ca05f485e902521c603ec21e86b50632377c2b287470f12448a0bec0990006035c019847f063102ae1d180aa82430e8c04c800301ae02fc058806700ca006c00881990326048485e90251f5641540d3809f03120d340be8297051a429c869879f03fa0ac46e2417d803602fc0c4834d00ca409403390bd21c60d6421e8dff0d6a43ec38a8f031d92434a090c0030332026406b80b100ce019402d80110806103c15f8121201e3dfc80f902b01421124133902320260d64043845f087a1ad435e86e30d3a074416c4121803602fc00180990806103c15f8189033205f40588067002204847ca90b92186028404f8267089242c485d808708be07ec2c2835d213a42dc156875a83f7099c131829c8243069c001801b0132100c20782bf0326066406b81fb1f62099c7ce83591bfe3e8478181211f3107ee05f801b031605f41d18099000602c400880a1013e0c3414b828d081e100c1ad83ab0892099c18790ab21ae021c0fd43ab881e100c133911886b7118422f830f0892145c88b430f84ce4482186c35b06b202c400880a1017e006c0c58525034e100c06b8063028a112428b830d21be445c34387550ad611846ff8313061e43cc3e687d086b70d6405f801b034e062420680d706b60c3c22f911e86b7021404390d106ba37fc87c435980360aac15b82b121b63c0c865430f834e035c019805b24390afe0c980d70162019c032805b00223e1481e8fff20a2416405081a70892414c133808708be411421e82ab23b105f61d1867f0d0a16340be41fb85621d6a0bec3a30132000c06b8033018202fc033830f02fa02440cc83ab0afa1f5c23f90bd20aa0d0c19a806b0f321ad418b826f21f62b24776417d87460c3c04c800301ae00cc06080bf00ce)) (q (ReplayFast.packedGroup 6 0x3d8c946868e932f0dcc4cb529397fa0dfc5d3528f86ee4a361ba8ba0a513053c2735285991a14cc64a4105820a041c31a5283837e15825ccc2e705ca2e624c7c98f2425007e008801f00c60fe4212527b93aa13b44f04473a4f6275a219d17108e610cc8bb49cb89f2272a93fd27f09f213b465d527f996213cc68542ff85fe130a93dc9b709d6278a6dbc4e31b6e137293cc625099535263248d48a4ef02d40598392a4eb14b43b0526f86ee0e6a935d1a30d1d49861bb87a11ec5497605b8562890f123c24380caa4b713c44ee525589e23422927c6590c6a15f62cd857c8eb316743ac524d87ae1342921cb311b362cba6c3c6411b0d48e632d82470b361702917c07b084948a68cf91b8a0d3191c834522789da276a8f8d1f10e5148963b091ad208948761ce8eb39d660c12246c485091948562f083a8a41f14bc2b8520d816e15828a5d14b0cc948160638494a407176c1d451fd821a05520fbc0f303ee47ee0638498a3eb12cc31a51f1a33e142a8f6c2510b813a7e8c08e9f06c147ae238843aa3cb451c90947598482170234dc69b0eb20f3a8d9c64723660d6a8c6d18d0cc90eb60a583ac87e7005c01583f29d8318e42ca8ec0a2bf128c8af4ddb845616ba69fc3d90b59343627b84f9136110f6326843c98bf2f9c27a8bbe96930b94323831a8a8f151c26f4b4398be31e23e9c7d316a22dec27a8b648fa72d243e984fb16852d265a484f916c1317e27d8c5e9a0f2f2427c8bba996f27d44db84f513ad203e65b880f1bb63432663c2f906bd09f600e821704fa032a65bcd07196e331a683cd071a3a13cc6564cb789da13e465b4cc7998e13ac69f4d0d9a1a13bc65951e38b3208842d651d98b8216ec12285f0a3af173c5a751c78b9e2d221b1c36106c6023417c51c5811602341b151c389e213ec4d65079936213cc4ed45678ace44242b6907c8acf15a42b390788ad741ec883856b22150be617b82f900593b960438ee49f5f3ebc22c51c1877a10ea8dac60d0a1d46968e0850a8f1714dc278878b2425464e32d82470b2a17542de517f8c4a19ba8bed1b50d1d45d62e38ea6a2db044c42151498a6e13c42bb513d87c622622bfc673005a0bdc2bf4e9d8a463a72892c4a91c1d447e2e78ccca22f3ec418450f983ae15c2873c4f109f632ea7cec5331f39438e1bb9272a1bf196c2ce8634a1b714f42998d3ea1af46041b082c7050137460eb8dd08817102c2029112a1a714f469d50d19d9e1992860c3bd217701541fa50b98b3208842d44d018c82190c68050b18cb218d2563c0dd158d42ae0eb88bca13b148c255805700a6134283bd18d11c130f61bb8c3ca0d30b943d291c4a0c7075c764505d89ee2f8a82ac6170c3616ea6cfc18b1b3e0d8a2e6c5cd09e619943d9870f0b6939862d785a907da3982829c65b2049404e809914290cb1bdc432505183da161a822c2e50605410e27684f71a750e161b482f1070a0d8281ec4f72073046c776502989ee3bb2813c46b0b05409612385c09ddb202c7764ec986ee3b22811c11b2382130a6a1cd6d09d2350a781cf0317111e863d087c8a03f08a414e4d9f8316367a69ec4ed1a79404e1729276a01714ac221846b099612b425584409c7f19cc71f43e787ce13927fec46b09353fce05b84409fd3063418282e517353f8e0eb89ee9fab19642e24ccb86da332a7dcc5fb07353ec68e386669f5f1104235845a9f57031c1c94fa98c1a1a427d0c1d712a1033604784cb099a0ef40664f9d8a6e34ca714c73f0c8238a27ccc1030261381670285869f2b11fc2ba4f8d89f613cc69e48c9800623227c5c00311393dfe1bb87049187000c4614f7389a2044c4464f7186e20c6a246c48d01953bce31b8ef285130a243324f69829613927b1c64d06ee1a3a7a7c3c508813d2e32c84dc9e9346ac6b24f43831a471c3d74f338b92385c4c7c98f0f893cb62e48fc89e53173c3304f1f87be226278bc3c90b4d3c362f385c923ad3c260e08f078212062a781c37716293bfe8c78b4e9dfb171c3334eed8cca1f9e3d6872b04861f9a774c0f309353b6e93b86669d9718141cd4ec98e5a46a2722c371235d38862ee88aa862b174418a4e138e26384a449c2dd1125385e32492389c2713d42604e0f8caa13726ffc5e71a5137d608d89549bb713c427d8caa8d5712d431a469f8d561a7a6ebc11b1285374e08d91a91d660e826e8c3a1242e198a6e2c6170d0d363e3da87b70e321c9c6c6c5750c0e0e826c3c7bf0cc9333e1ba8c4e99970b741524cbd8916160a61fc3df0b592d2e2ea85a8959749548a14ac987da29be11785ac931f1db43d749178bce3bfa487c1b9019523c68cc91a891c7046c4a548df845216b2455c2290b5d229e11485a8912708a4152488d83ae066a439c5d90b7d212e03d816e858b08441628286903702d40598287004e0622407c4f509ee13a465e47f189e2272a3f6c2df05491f763ee85670ada39123f3d1c109811f76721856b1e151f4e27a84f716a11f4627b89708907036c24147cf81a2363a039c0db00e51d8e0698762800f192400347cd896239b23dec46d1ee11b8631886e08f7711dc15f47b98076025a3c4c5271c1d1e1e31d8f8a85830b0477e477b81fe3b2a288c4a70a211de61598dda852f071414b4181904a06021d9c0390765056e0dd815a8ec30ddc8db475b837e) (ReplayFast.packedGroup 6 0x6940bf429782120a5a1d7c46b088e028400c843a875700cc36c436181d211ac22380a1003210e2198d2e90e9d07e629185b68243036403640e180ce21ca061c0c3017e158448981f906c20cc4090836101c2030c05f8561109244a44778e9511ba4b74776436183f20484320891300060384032806309e20ebc45f8e950fd623bc0b781cf25be109421085c708ee198c24e85728243244c0fc80e100ca018c09083ab0a6e13a43ef87f711d223240b78e95039e241c3fc83710fd215cc3c6877d251605c43f184cf09a6208c319868502ee0d8444d47e989d223a403187e88ff3018c93987c70e3245ac3f4c47708421f8e1ee88d88757048407088f90fbe23bc74a88dd06920eaa090c1f9018602fc2b0812112260cc629b912883f3038403280630ff205bc0e781f9069224e20fcc003119623ec489806309e2086c3d687b504861c642b888ef1d2a210447540e18182006c00880e110be04c447d81f90226244c0338065104e0d2449c86451086086c17182e50f6e21fc39383310656391445c41f99226019427889390ff21f7c0b484d90ad2401a070c01b002204e4060891301c223bc3ef81f9109223e43f1886d0fd2044c8e58803a4a61f0a3f4c7e325da0d0c3f547e380ce01943f1837106560bc44478375114a0cc43f547e3800622fc03191cb24661f1c2e387eb0e32109c1988477102222940eb857283f3038447780c3017e15840fc87df125d07e63f1891281c3030c05f856101c207e425589130fc61f7c464873911b11f8e278912883f312ac97240e1922614dc2558003119a4b62060c0c125d619543ef891300ca018c0fc80e102de4b6a070c0c1003600441a4813081830304975891301c213c427b84fb0fc62294450889d1b36227a3f1c9130182038427892e325d607e448980c101c213ec27b801b002219743f1813103021fa23f1cef70a5a0194031801b002205bc09c88030fc6219c6cd88689007232c6cd88da8fc7019c03183770ec246ec91987c905a6171c393826b1006086491240e1a5d6244c91b80e08faf46b40c640e190ba4bac3f1882303f2038448980c3017e4b5c2b0908a81c3197443e89391d924b4c08d88e88183030407080c309aa02fc2b0912881834bac3eb87e301c21f7c06080bf11f2197443e893907262422070d2eb0fae1f8c48980c1017e14b445b80e10cae19541c992d511f624261bb90fc916f1f5c48984d525ae0d2448984d525b51f8e48988b70fbe195448447d7a5d61f5c3f1852d12263bdc484c8a50a6e22e2420d189121215d23ebcd8f1226075c3eb89130fc6210431f8d8f03ae45b4172884302262e5a977c06500c605ba8b6c9130a5a45b429b8826a2db45b48e6c06509ca21b28b6c65d1021363e31f89131b1e1992431c7b50e322116303857490831f8c420885e900746bc40148418a5a244c032853709ca21223f1c7e3066a18fc33287ab228e2114431885f0ec22102431c845122618fc33287b50e3243e43f192eb00ca018c0fc880702de0b948b648458fc64bac31f806500c6211443182e503f2473442152ed914a0ddc43647e392264bac31f87e30cca1ed438c90f90fad4bae1a187f2a5d31cf497052e7823646a2972c003119a22fa971c003117e18941d788cd8e722332970c2e706a54b7e1ee88cca5bb204408d81131d2a2372484c3c908ee1082477c913121214dc29988eea5b71fe429b87eaa5b322fc29b88caa5af24e429b88f8a5ab21b429b887ea5a719544648d9b11b14b4629584caa59f04e40b750d189ee4342000c00102814b3603284e2a59707e40b752c98bb21702963c5230d0d08e61748373063505760fe823902b9224e1b68892a58b14a465e52398bb248e23dcc0d30f7147be29091ee82b704040ad52c3834e431a904c08324114b06293858ca57f011c03e52bd8b4e42e41ea52bb82360632915c36f0d0d466e8cd818c9c7b38f43314eb39d662efa3dfc7bf11c140fe79a904d207e48ac80052b98112023c22c52b78116023c28f52b5864a3d9a959c14d09c50bbe8a582eea0a7165482952b18b2e0f6c2d34e0b9c16032a957c25506551b5e32086d6a55b14b42c34c5f86ea25d25dccbb918bd453625584af2299436e2cc82230b5104de02a81369233436c48c8d54a133426465251f58cba47d28f7c54b1d59047e8f7811ea557152c2c352a987b612b426852a58c1e1a42951c08b011a4602609c08f18254a860e58360a53f0dd41a9529d88da158294cc3731631497631285c09ef312c47bc4285850a1472902c0b3240943c60e0815298270ef401646ab8d56304c27c8c288d5713dc35550c781f60502683c2c7050d30d661a806e9773341c27d8bb88e5b1cb41814d4981664972282c73d0f4a14141a946d78dae3522818d047073240da3aad0971eea43bc8188755218d3a063268e80a133316c1b98bf6977f0dd41ce4bbba3d6147a146c0ff051909fe84c827f21e12ee65dc8bbb09ee2efa8e1c65b229618d2605d28f181541e61ba8b8e981f470c83c46ab89f6303a177c65d0d550bb617682ef0059452e17982f5005926c64d584f7136134de320914a86b319041ac4c0b98160dfc5da49198a6e34da484c919121214bc47d529587aa31a632e84b505ea18d25cac37506ee2e5262fcc5f179d2d0e5a18c6918fe13d464a4b43968613e427b8c62a51b))) (q (q (ReplayFast.packedGroup 6 0x41e24fecbd118620dcc640492f986e2f5c1b98c849257100489148db802e00ac1fb48c183ae474241dc4a921610896490883b0452229411285c9125506c60d8892e907f14ac1f492b88ffb0f8c6ea47e58a4e3a123f0cb970ec10a16047808908ad02f633880bd0172023c04582848e970224046867f054508963a5833f0e9602240468225107d1d2e49983490e951f661738eb2857f171c15f474b868a02e405781ef0026008409880bb0172022404587d90ffa0cdc1a287e107261f941bb88208e4b3e14392471f832a07722b6c67d0751120e29583e9118239d223cc029096e386c46d851888bf0dac22f827b198d117e016818706c50f1e1f78a6e81cf0a8c07380a0875f16641118e7487570dd49358bbe859b0dd41988bbe852f4a443a5427d81d6012211dc5c50bc5081630d86172049070606d80d91d61065e0fe8205060506460fe823a8213191c91e9044814b3ae47348dd90e3e3a32005c00b012b18e431d863d12d501ae30b861d0aae053c27040418d0219ec4fe80ca80170d0c00582cd04d23bba005c00b1b5201ac02086390c6e11e403886b5242202542f1825b04c6099c2d88e7d1cbe3aac051c1fd0556064204ac2cd1ddd01ae02083c9012a028c0b186d100d61ad46ef8e01093a3baa051c63b0c720fc422683c900d61adc3618dcf076638ea04ac63b0c720fc4771840d0146025474c845f1c750256340809508ad028e30b863b0c7a18740b184e319562d1408d8a68812b044c34086170cf618dc31d863d0c3a05bc2c687d3101e29cc04a84dd09ee0a5c0cb8a66812b32b408d8a6c80d718e431d807100d610340678ee31daa373c22683f0808300cc6d4400b80f62a4c04a8d8b0146002c71d80410ada3b8a020c07b152602546c580a3001610841fe84830d0219ec2c6863919dd002e1fe84171daa010425e8da91c7601c406b86b707561ba400583cc814701ec0898a93012a362c133826304b60cd40b780a5082e38ec074922500ca0ff430d861f0c3a064c0518485088e0f1c70f81c10f62042413e802d005e0ebc0388da8875f1adc3748ed5097a0f341db8ede814703a491286810d06028c050829d005e0ebc6ca80711b210ebe074806503823aec3d88f07075e09e470540a580f62a4c19a80951b16098c13383fd0d06108471d81930906029414e8da9006601c46cac6bd0d3a3aac70f82b91d6e3afa241ce3b089236a422fc0331dbe3b8c2b6845f0905362e03d8d7b884a109c8d98d09889a386204ac3fd059a01ec5498d09006601c435b86c3012a373c0cc8e3a812b00cc6e780cf0129342634186391b6a36546c5826304ce06641528a0e996706cc8634a938c7218ec6598a931a1132ce30b861d02c6138a549c639152532be340867b16d3079c2a9858694e718dc31d863d19662d4408d8a72891b072c2c344899e0e3a7a23ac6471c790b361668b810912173c23a44898c7218ec31e84f90bdd11d631c863b195d0b365b485c709120b3424684749a4318e431b863b1a4927f62a89152891b18e42e489f888eb18e431b89fc859b48dc31c861b0c2e18ec30e85bb0b82138c26e8247059a072423a8151244a005401480cb00f2109c212848d07f112262e3861b0c2e122469082450b8134869508d210c6e18e46bd4d218c7218f46908b7d02362a92950c5c917014a2e14e8af889132da42448b809a4318e431d85c91a4112262e3807b246e185c30e84e309ba109c0a58149244a12241a1852d0c7218ec94592a1179631ec44d8d26a54318e431e84f702362dda945c6390c762a2427b8a9ea4a7185c30e84dd08da109a5c0c6390c6e18ec31e8d251702046c55452258c3e1a0c91252378c2e18749665225a5460c825b4c639244a2a4e31e8b6902362a4a912c6390c7634228d9c0e901c6109a8d8c6810cf612440f5858c8a27196c19543c38786144c22051a38b0a14628bbc27b06c92b4600b8ad0a2db03643cf516b93de16542ea88a712b543c60898e78a08314ac1f484ca85df0bbc016502d84d601ec1a55027838a4a82216c2a90859119e233879ea00f19747e5c14b09c53f0631d8671258d3df629992128ebb0edc217875d079d3a6e61a83bd00dd39162548e79099601544774e11895239b26e5c4f7236536fe41285271b7b01542654db99b961c3264fc103020e146a5d8cc9f180e0dfc5d84d8f819e01b261cc52b09a52e5e8d188bc969741042c14197832e38440cc8dbc832f065c0c98dbe8e4b1c947bd492f9efa3f0c0ca8fce8e4b3f2c0ca8fc0847b00ec11e87b883c30784376c6ed0e4924260138130828303fc0a04907820a04c247dc5270b0d23e6281818a91df04046dc48eb8166031c24b410d821a0562474c46b2381236600a88d891bb0ba41a948db838a06221c0c1ff0701236601483f4919b00ac01482fb0f35232e221849691931a542c6456b81be30e22b3c5670ad522fe2ca85d10b5122e608490f0916f269c4fb81d712a922962ca8b4a863f017c030831e838f057c0aac10102a9055e0e381569143153481385188d5f4624357821a913b1a541d4489b8c0a46ea1e2c62f0a36147c1e291ea911f40b434848678c66189c27047f98a56116a3fbc4b509c51fae8bb84dc8fd3111c74d47e38d2a19ba36cc64d236246da352c1b90312006c71145b7876e010c352449d836a1364863443981fa) (ReplayFast.packedGroup 6 0x190412545bb8c020e82274d16308da02cc2b044dba366475a240cf291e5a2d3c8d98b84849725bc003848109aa15643648b4f04962e1c0038b7909e2086c3d5877516b23a8c5b184a109b5092e12583451679092e3648b4f000e120426a85590b761f0c3e382430e321c1c23b800716f21b545b184e923120f24125841e8e0f001c26a855916f21b545b184e90add1b5674e83e316fd1b26003848116f213bc8c78b87068e2cf436487c70e3243e451346c9967a16ee5c4800716f249cc19c8f028a8b17944c7448196d62e240038b7916fe10c45c384810b8e15145c285d31dfd15160038b790bce15dc27b8b631c362d62240c431170e2e240038b7910aa21642408b851c3e179c2bb84fb09ee2d3c5b1896f1d160f8c092812b1c96169a240c6590b2a461436485ba88f70d1c4b74007800e2e1c218c34912dd04360868d97099910be2ef8dda87970f4c26540079712121c003852d24660f2c594837519790f2e33988e1000e14b44c785e7170a48cc2f28b3d1e06464c5bf4007800e2d621bdc3df04ff177c455400783ce2dfc55e827f0452001c1bcc5df1f09001e5bf8abd114a2e1430185f917121a545c386410d2e2cf42b2885310ae2d3c71b847b09022d8c27c8f291e1a15dc3d687b306e20dec781837506f2090c3be870f16524a6c36a82f108621c1c3b28171000e15141ad8e25079610ba003d1890792001a13fcb7f03ce2e2434a8b8704fe3c7c2458b85097e387c2f385df226909fe71b827f16c538de55e8b7f0d5b08a42c0ce750c5e410213fc1e70d2a2e1c8eb8b4f157a2dfc5c486410d2e2cf427c8f290f661ab44528b85097e179c899860b0b020b4c13f4007914a08a45c285ad0b1e001a65ecb3d014e23865bf8639157a46b47984487a44a387a1d6c639229d079e0f3896e849717745bf41e79712215442c91ad16b2496465e8b4f1f722dac89185830b0e079c5b181cf03da121c59e824b170a3da42f392611629092e59e8349170e13e47bf88e1162a1edc736824b0e4e18cc71b83ac9f733ee48288b3d1e062c548d692590b0e073c1a48475170d49665ac8349170e495e8eb8e1f23673c7c5bf5051a35a41427dcd1ad1f7246cc59e4fb9971246b43258339170e495c3d591470f6e1c9c55e8fb906ea2ca471f863916fd3ee65c48fb90d1d495e5c4864b16b246b42c1848b169e13cc7944e479d3a23a472352378bae0ea2915c5270b0546ce05391b2a44f2e14912cb7f114a2af28eac37311ba064c38251b396fe07ec55e51ad8a522d62891ce11104a12a42a345ab844216aa053ca270ce619c40538b2902ee2dc280fd217177d38f671e91228d9b0db416e901e892f2d2c24b858283930724366835ea347046c0cd51699ace05dc55a51538bce36128a2c46f09351c3638686c30f71431e640811b14c9272e2ce8286935b26b427989ca935b26ac27689aca163021492b5099866a0cb409a4e07895620942a58e0711d20f9e1f385888a8f151c2c3507989c604046db44a585ce0c1a0e4c2cb049905462548e79099601541fa802907820ef426e84e30392057c92c8151094a01bc3c347a585d21e9217fc24305fe1e92566c6d90f861f24395873d0e4e06345df8acd253d205e40b91bea04b31fc19c899a9f4713c410d476786ea49ca1c0c9c70b3e465c00b8130830b0fb4117809d07020dac0c282a30ece0a927c2c3df0b5d3c1e8e587c30e7a1df48ea4eeb8312063c0e285189bf302d46fc4edf804e00ac1f98e6107ed3b164a7896d93a6046c4b6438188b614942208454869f03741cc834f07013af62d385971f5d3ade8d191549d67392c11685ac986b0394050c04d01410bb631e82ed186a18d25d4cb9517513a162998fa30a151b2e48c8d768bdb1b2c2f645ab9c9616aa6edd2bd2172392c1ea8dda9ce341148d68f629ccf0dbc17683109ca70fac1d14d618cfa116a439c24710e52da633f868516d117563208d5d0c82190c6b0864717c2091c31f85d52309271e0148019026126fe24591688fe31fc44fa89d709d2278a3f8c7f1244e273a3f8c4f70fe126ee4dd89bf09ee271a71ec4031ecd387e2e48b849c3712a48204e0b8236473c26246118c7a48aa180c6110b1e0fa473a830107450e46339926d072138061ee8c389beb188c7334dcda35a46da6e3c31d09b246da452c22911492616081818a92ef25dc4c2837706fe261a0aec31702b9037e06f8dc698ab484411b4715806a01b435a87151d791c2e0fe80351b9a31520c8c191006a1c2a6cac317046d364614387650501156e3b2855b06cd362e06b806c9a1b084c1434ccf88864812385c70b00d932de3cd8ec4993b07240a94009801208da62ac0db00d90f0e23883c291d3110c4744bf19ce24b820f0c2b9073206a40f049b1996e26c468684fb139d2ec64a3894b09ee254a5d7cccf19352e765d88c5506e62fc25cdcbef193a0dcc62849a7934e2ebc1bf8c04934f0ddc1ba8b9a932f2ec41bb8375173926164bb8997134d25de4bb8984995b302c84c436586d60d92655c4f7166e13dc08d8a5c990b31fc531811b167d29ce53989d88f3303643cc4c5fa2f616da61bc0cf22892e5e0268138968b015409c4a939cfa16cc778436586ca070c1af41e783ce161a4bbcc5f12ed29ce6fa897294df128c7298508817b157c05e80ca94d303bc95f4a6786ee)) (q (ReplayFast.packedGroup 6 0x436c1ea8fcb13760c8c5268d010cca1ed438c843713310f5633c88991d82464417a83d4886f0f1487c8c1c878b2f5c5348b4e876733e41acc2d109ce152c00e836f06f626b2194cab31aea40f469742d181ee19742588fcb06de03dc273854b003a1a14168833713620ca414d835922aa3a641e28acc86b30dac07b865d096210da194c36d06d60dbc00e80f709ce14b416883370a9626c419181f3026a1974258843703610c8e5228a57143a2a0c54082e718110b46342836b09ce152c1b780f7144e155c2aa8b6b06da07cc00e81350a5a197425892b70a061a0c27187b1029a455419b8323064e0ca44d88689076606c4149809b013a111c05e8e4b05a2179421c88b706b22dfc5a844398bde3f3a1d9c9b1128a111c0f98135211207cc7f783b3087241348238f8920620ab401c876287671bbc90d869d0d8e0ecc7d282b91f3d111e02284471d3211ea604c64114d2210c60d811b14892f5e58f8a6916b92dfe5bf8c57031a2e6e08d8d2c96ff1cbc38c8d7321f232825adca81149b337c5ad811b14992d8e5278b4f99ea2a0c81e8ce08f7f2cc458f8b5d16b60dd43df43c58d0a0f142d64b3d9c52232a566c96b19f6336c7768b5689cf03dc258836b0d0a3ab43d884e6949f407c8df48e1a336468a224c5dd114d0fee5298c31207a316a13bc9410236263207bc01d06de0dac1b683fb01ee3024342844904ee10d621a800684ef311c13b800720c6293a07bc3fb06d60db4342801d06de2b3465180f706fe31ac5988a57169e046c2968dcd031903de1fd836d159a328c1bf82e9096203dc311923b167a137207bc0f706f600741b5836d0d0a03dc56683fb06de328c1bf844905d212c45b18b430452229c2d685c7079223848db87bf0f8632147f88c7e96c7195426e84e3167b14b409e86d8959b0dac1b7801d0d0a0fec53e84d50a062d3c2968acd0a9609da566c37305d22b343b04a7d86de001a470c52d169d0fee1b7800706d6007407b88e10cfe29f45c98a2d207a0fec5d04a7d86d6007407b88e10cfe29f45e88a3f207a0fec5fb4a7d86da2ecc1b5801d11c229f451d811b179929f63ec81d7147523863428be50893152c5a740f7803a0dbc1b5836d0d0a19fc07b44378f62138a21aca4f023630b213bc0071aea2acc62c8bf51a5e0b940eb811b06e6487207bcd8119322dfc5f68c4d154e348c08d87d920c6073c9558d6a803b12c4342836f17122cf453e84350d0a0dac21b84b1256e0dbc1b6867f069639e45b184cb11c2391475b816b02d2007410f84490886137c2ab8b6b01ee0a7c13b80ca970b027409842c5850e0a7a12bc257058a0a7a59ec36f170929f61b586851d2a044c33f88e1167a0dac60f8b9b06da31bc53e8cfd0fb2075c6774b9b86de2d5a5c4c655170f39142714b859d2a12c432e882f09c6040426d4a4d96b62a046118c7319e629346824b3d8d0a3a741f48b3d1cf12de601a83a49037206c14f4b7183fa1c3415b4b6b85b60b7c05e4b6389624adc73c88e110aa030606091f896b30ccc4f94b4f89623ab43d884de967b12c434284cb07b60dac75b836f1c8a47ac26f4b298c4e138a1fdc65507f51f5e3eb920a962b064c5df4abd8792382a534c3751b0d29360eb87d8934f269c5cd4a27818247a24d6caa7000e35ac6bf903d1a4525be4468e35119523868f7854b1c09232e1ba92e091572c9c6158c45149a40f462748a191ba0d440a091f7082521ee775851e90b3191c3208bd690af24646b34855824a04ac0164577834a15da429c527224520ee2918e46856f0adc6ca44798c7620ea102c5d9040910de21b84788fd306fc6dd47cd8a4222823bac62f24b91c7e295924c8e1f00c46c746d588d61fa221cc19308711b262548dbe8d3703a4684468b8a4e134a2e6c6450b991a263388f7888e726b423945f98a5221ea2c9c2f321bd15de068871e89b704c409a80551d3905060d68140827f05ac5344009a4424944004813e890f01441de844907e9120623588ca8387070c770447b88f6120420383ff1ec91206889840d1ebd11ee71e911488bf149c34a8582886314a424583df08a50cce7d089a2814f17648d34007a44e001c5bc80a7167a0ccc0038b79014e2cf42188b8708be2d8c27b847b1f921ed438c85750c86181c144447b8862121c5c3445f88622e1c22f8e1f23ae44f45bf445f88be2dac5ac8e1b16fd117e2188b870c8a001c5bc84f10cc21eb437987b50e32289c0038b7908622e1c27880a7167a075c87c8575241e14b423f8b7103f22d645a784ab0a4605c41ee8f72868f1cc418d433383ae289a053c00716f2029c5b5833309e211ea199c00716f2029c5b58b890a6e0d145c38b5924ae15dc125c5f920ed06162c9869a814f029c36a8b4f030a2d8c6cd8b58830b029c0038b7909ee11ea053cb89030a179c5c2865916b20ccc5b884b10a4a092c1a291291d5a14645c386890d1605c421b84db0cc21eb455e873d014e215442c8b7f0c72165431a8ac905c60be41a98b28849714b41254333800e2de4299912904971b241258b870c9a0ccc58a418592de0d1c5c38b590c821b240038b7910aa216424087ab228e3df43478abd16e20dc42588525086a3ab428c843716fe0614594837f0f9a2c520c2c18508bd086e767821a8e0f14cc8ed46d5800e2de427d847b88f62e1a364c52d1712) (q (ReplayFast.packedGroup 6 0x46c5c94173965a294c08d8c3081f314b426a80f902e605741b990fc82e70dd45df904d220e40647ab874f0e9a020c07e81af01b61cf48a386930d22118c3078c53056a0d420aecb19147e046c5e840f99f863f9407f837506e605dc5f04033a3c2057407c8033145e2c1c5d58ba702361bba019c37f209a441c7f28f570066036c1bf82e90f4e1b620aed1e117fa290444288871636300408d80cb1f863cac7dd8ff714de0a9c0ba81731dc903e66478b411902431c377403b81fe093a01cc36b06da17244d388a5132d00c61a5833506d600741a58b6923c200c401c82991f120a5481d803b0aca0db41c6904d01f240dc0d487cf01a206c40af816b04aa40fa07cc34b06da03e201cc34b066a0d2c1b5801d16d2478401890470aca0db41c6904d007240c407cc75b00bd00e626a82ad007240dc0b4816302da3f0c8008f350a7647cc6594039835200e2034c21f044e00b2018c34b0cfe1a14018858700bf058c272403981ba0b6437681e2806300c42bd808303460d2c2b2801d06de00e402e805f00d23e447e7836105260a6c14c8b970d36423c835906120e203e484181ff006a3b4c8b640698aca0d2c2bd80310072017c26a81a501ae05740348f8102821b94910917b23ce1bfc35d81e3035a3e7c14a879f1f2506b61b5836d22da0e647c98fa5051e09441c68f9b1b263e5a034c57b069600e403480310aca154c2a8805f02ba05bc02e81a3003a13541b7836b06da02241b0829305360a645cb869b01d2006c07c80cb054e077c0d6923f00ba020c80c9105219e428c87a8141076e07fc01a8c3283bf020c866909f21da438480a81ff18be05020d6c0d7034a0e640f184670dfe4034910814082bb0dac1b6814b02be0e347bd8fe505260a6c14c834e80bf01a41b5836d022605bc0a5838d2112064c02f86fd240e150c87e80ff878a0ec4532405f834a064c06b81dc807300c42bd834b0aca135407f815d00be45ec0a0803882bb15941a5857b006203fc07e8083003a13541b5836d0dfe1bf437d9221240e05040ae8193035a052c0b2838d1e423d5c1498da31e9906b67978f8106c20a6c34d902f201a40841db803f1e320964808405f8aca0d2c2bd803101fe017c01cc15d034a064c0ee80dd007205947c082992029057679e81652011017e38d80fd022600c42bd855301060d2c2b2801d09aa0dac1b6805f027a06b40b7857705160d8414d82990d360cd412c838d02ba1dec0ef908f20c216dc84141df83ba077c06e83c521b90a2e0b8836b06da3e440d881dd01ba3e7c1458f9b0ef24a1c7d24577835a044c0b885650aee3e440d881dd01ba3e7c14582951f3607fc7c94577822604f40b781ad0aca0dac1b6836105260a6c14c869b066a09641c6815d0aee4184566909e8aef07fc0fe90ae81ff007426a87b1028248848bd86ff01fe15dc0b58f2105260a6c7a681ff1e8115de7bd829305363f640ff8fd281ff15dc3d881ad01fe017c0418a8102d63f3c2c28acd81ba0772540cf2106c20a6c34d8f6f1e8216dc7b04585810605c40d8836105361a6c7fa8fd30b6e3faa2bbc03902d63dec14c8fde80733c8414c8f5080630d2c2b284d50b0a06540d285770f9e1bfc01c8031244205043d8c7b102be05ac79747b19f76059479545858af613542b2809102e216140a0900902ca057c79e81b11b61161604881710dbe1614361816b04ca09840d89071012641820d1c34b06de0dac3428e4514ae19fc429857b104a15940b581a287630dfc51741a38d3613541d88fad0b0a050479781a320111616910917b0dfe1aec2bb8dad1e790ec62c2905686970db41b7834b076106be0d781ad20310d2e34288250d9204c408084a906950ec63d8801d06de04d41d885531fde0dac8f0836f132629dc0bb905694ef273408d896684ef09dc4b0415d8106064c07e900920f6423c830908320ce017c1db803f02b90d3e7e98fd9069e3f7a50ec587143a1c4252bc4a91d5d29560bb89ec949b066c37a86f12332467c8d247bf8cba08523d8c36f06d60db43df8a2b142e286434287b1145229344eb81348f631a1433f87b0949b209444e833714991c465a58710949b285c50c8375071a3f942ee896a944f0db453047bf86d6007433f868506da0dbc3df434b9712085432e834a876319fc33c86830d0a2d2c2c383b1143b06ec27249bb8952137a3dfc949128225543df89bb13af12a45c449bb928e47743774999866e24fa3dfc94312a61ec65278a690ec7073c95646c781ba1b1a377d1cf10191b1e1a9835102f207fc6ce46898d0a1a0c33c867f1696161c0dc83b08bfb275c4a9811b12e117be94c8b2c8aab2c6c9348b06886f466421b44e7a4164864465444785a60a7a21cd2a5253d10de642818d167d025e068809687ab0dcc46e43c586ea0dcc51f43b394aa13d452e4359977e27f41ce4323928e29cc4cd89cf05a3075c5df40f781ee41bc2ff909481ef18242fe9074803b03dc19b84e70a9614b41b580f7003a12c41b7836d06b20b441918b5b1376052c4188d01078a0ecc63584f718d90ece2e386630f56451c1d9920b169d0f1660d84f718390ece58f920b16b90c8e5ad85c70f7e0ecc1918c6b183629dc0eb8b62876731b41e28c1c8647171c3df903d06450b461ac82d109ce152c296836b01ee197400e84b10d0a4adc1b7836d0766) (ReplayFast.packedGroup 6 0x6bc00e803102ba05d41b58b9e82eb2fd41ba81750a5a0c0c0f387d7147a2f7c0bb853b1195079e1ba83030aca044c41281e686072c3c50a81df162d079e0f3811b04ee2f3c0c984e683cf0b9c1ba8a351012201451e8a330c82482c2518117023a1f0c3e287c90e861cac39e877d0e4e0c0c2848bbf25020eec363417586ea19fc3428587039e05d4089882503ce09dc51e83c10c8217dc1d5427782362f1c0bb82cc83cf044c412867f162e2c3427c8b09258a2c2a0bac7d903cd05760d7801d06de0dac1b686850cfe05d413b8ba317c228fc58c817702ba063421c872f10ca161a0aec113104a057221cc52d16320b9c51f8be102ee0634394919f2492142c1a9849f09462e244fe427782ea00e400e836f04ee0d244b9837306c206343949249088e23721b0c113104a29ca171c2e90e561cf418288dd022605dc41283b084ef05d444e836b0bba31420bac36d0d0a19fc0ba805f8a5a017a0bac65506de1a14171836b007213541b7817506ee1d8432691bb0f861f1439e873104ee0ba411c913f24d21b64155820302821dc436f42778ec21f0c395834904ee46a44b04175835e00e41b5817506ea0d244ba417586d606bc01c801d06de05d41b08349026905d60ba84b3161e285458681770946142c3c187170e421f1c21c44b385ce12cc5198bc702ee4a7c29dc7410e421c5c3e48fa90a1512ce08d8349127d0d861b581af173e00e40d7836f09660d8450a44b386d606bc1b6838d003a3f9c2a991e11f7e05dc1a4897c88cf154c9444463996a29d45a982951981111e52a895487c32ac41e2c1771a2a046c5b943c1873a485c3d743b19a2e046c5ba41af866a06ba1a7ca8d09f229d2153c26d088d0a3e1ba87d9073a1d3c3a686f3228e472c11fcb7323a228a20d7c2a7003a0dbc1b686850cfe085411f834f051e06bc388428f8a5a25544f689d9051e25ca1a7c36f14e508fe1b78039054e0cdc10a823f0bfa0d3c296837523961f2439392810c0a48ca1a7c36f0cba0db4342867f0b0e1c440a781bd10ce45bc195825b114e25aa11fc2a700720dd41b7836d003a0cdc10a81350cba0c4c342867f069e14b42c38ef70d121c4405c814f037a4a244338fbf1f6e0cac25a84b304b2095411f802d1e4e3f6c0178798869f0dd41d8834f12e10ec61ba8361831a1ca439591470e9e1a4c2fd9280842b197436488250262040410a434f927a077c4b3434b804204c2153c337066a0a9a159ce4b060d0a9e342865d06de0b8c1b582a7132a0dac4c6836b00621a1433f858d09f22624245898a854f0db4159875b003a0dac15381eb01ca10cc4c54111829a0442171c4a9170d0a9e153836d066a07ba159c2a706da1a1433f83350e210a9e2a981af829e139201cc67906da0dac01c82a705660b6433f86830d0a0dbc00e89d7104a044c36481af060a1ca438e92490f6e0b8c1a7834b14c50d3e182871d0f6e1cbc37b8729233e1ebc5328c8f23a205dc0e785870a5a142c30691c885c730343d7916685b30b8c17282e70f0e2e320d7c36d06d606bc16c8c0486973234652817725c2302c183cc69105e04c20d7c039104a044c1b6836b003a0a9c15981af031a1ca492482d9133e322419a8177134e4b8216cc5c70566229a0d7c5c706da06ba161c5d523910ace15980390c4647e452b83c10cfe19e4341868506da0dbc41286c9095222d416c859f0702084c1078b6910a608548c3858d0d360a7c16d82c285b3188c8fc8e4b020248ea159c36d0b2a3262153c36f06da00e45988e1b16710a6e2c3816303761c4201cc36d007206b214ac177023623820d6c6850cfe017e2c3805f143900e600e836f06d60db42968039133a266c4a181ad130d0a2e90a8bf8835b128c0bb850b0efe466495d8962834705dc145403986da31f401c8339034600c41b681ad052a13e4650429586da319a0d6c36d091631c201cc01d06d614b41b7836d035a0d2401c428f82ee128c145d1f10319093e0bb84a3051d00e61b5836f06da00e414580ff14b628bc5318a5924660ba432684a30b8e093c447428b852a2eac1458ba6852b0dfc14a8c7f03be31da14ac64d06fe0a2c59a86910236200a01cc36f06d60db48b38a41171a2c6c5fe81e30c820b9408d87292392451c01c91b68517128c0bb850b0efe1e0c8cc86f90e42155471892e105ce046c71c82b30f460c1a0d6cbb714ca30345a08c8f1902431c25181770a1623c43bf41a38a5a00741b7836b06da1a1433f858d039e06b433f836d066a00c4342858d039e00741b781a306920a2a147d03311b90a2e8b38a63167e323463f8bb502ee468c71a926883c72e349738b1a83470db4320852d003a05b40f181a301fe296c5178a592466472c25185c70f861e94127c58f035f229c52f41a386da0dac1b7852d035e48cc949837f03462c1a0d7c36d06de14b401c81ae83c70dbc1b5836d14822e3458d8bfd05ca13e408d91c917f2171c21341af835e2cd40efc1771e0d06be8e587c30e7a4b840d1817718ed06b65328c0d1682323c8638177149906a604e83e1137d068e08d818d1e861ca48a385f7242503e68128b3f191a3214377403180620cd41a54033823630ba018c34b0d0a19fc018858d03d6073c2c185510a5a0dac00e8b6923c213541b7836d071a05a40b1816d104a00cc07c8fef02e61f840bacb05145a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x171c3218aaf155606be341867921b622642ca929482ff046400e803102ea077402f8a3f0f6a1edc38c87271b1a00c41b68335116d05d61738813102a2a5c54e8375149e29a48df8539167a074c0ec87ad0f6e03f40f3817e822f04641738113006200743428e7902ea06bc0ea811b022e0ca41ba8a4f14d246fc29c8b3d03ba074c0ec87ad0f6e020c0bf881303cf1cf4393921b06a210b494041d5835e05d434281131cf2046400e81d5150a2a340eec53314d107560d78175003a1a140898e790232075c5278d1702ea04640d781d7149e007434281131cf20dbc0bb81d50b9e118a0eac1d705ce199c76d87ad0f6e0864379873d0e4e38b41ab83a101220a9a0d7c685022639e408c8031003a06bc0ea8d0f02ee2a1a0eac03102362a820d7c03102ea046459e81af02362a8a0d7c11900621a140898e7902ea2cf468f41758d0a044c0ba8e7900be197c018833517710616198839c82eb044c32f80310d0a05d473c89b082eb25440ba811903ae293c4ff8113023205d408d818503ae0db4018836f035e2294089896d1d1e270a0d7ca4f0226474c3db872713923a3c1914185936626ac74789a882eb0464018801d13ca252c0bb8b3d13ed046608986851cf204620b9ce97165904661b7836b0869017e018836f06d6017c0b9811909ee292c08d8b24823305cc25d868506da0dac1b7805f022a00c40ba811b02322c920bac4bb003a0dac018865f06de292c5248a171b96128c80983c920d20864455858f0b5905ce342836b00be044c0b98e79148d05ce342836d06d60dbc02f81150c8e044c018801d1cf230a461381d702ea198c02f836f06d606142998172830b1a141b6836b06de017c08a86030ae61e543938605074105d602f803106d60db41b78685022a30a40eb87b70e4e22f40b9411983ae3dfc0b941158226290458d811b1cf22ff202fc647006200741b7836d05d2017c0ba8cab035e0ff433287ad0f56090c3998a27063e045408d8119166a211c59c8b3109460d6c78f87a50772061459d41af86da0dbc018805f02ea32ac00e82e90c8e19943d687ab0f6a1cf412187330e320c7c51381150236046459b8b35108e2cbc0bb84a306b6463c23f88dd06ae1e941dc85310a6a15d41be820703aa48020bac05f02261a141b68e7918f9034e34290f080bf0ba432384d506e6034c8a1870510e21eb43d592c30e7a1ccc36f805f227d034e1b982e90c8e044c01884d506de1a1473c81af0e7a44fc46e80d305d2191c1b981af0e7a237489f865f03262ec40ee831d0d621cc43db875102e907760e7872b022604f4961816f0dbe1a9c03d87d3208a00fc0ff821c835f0dcc323874f0f5a05d61cd815d8c0a198a069c39d20961d440a087310dbe017e18d92310562080c138403996c214cc5af4031803a0dbc1b5836d006200e40d7815d02ea017c11f80d303ce0772127cddf2585079e1b986850cfe079c0e785870a5a0e3a0f3c64706e6079c1d541dd8cfe1a14089882501a6001c323837305d2077454e834f151a128c25e824f0b1a073c23a839d0e5a171c3a7821905fe163c2d48aaa849f122c54141dd8cfe1a140898825000e191c1b9838d05c60d8408d83b10e6a1d3c3d68b6906b205dc5a4839b0cc647840e7924b04660b4c2e3858d10420864816869b196a101482440d3822620941b9867f0d0a0e3426a85fd16d247840ee8b8b16e628a442d8b650c9a04640bb824f097a49a429685410a7e4124390873d0b06161c34d87c90e9e073c7c1928d073e034c157827283bb0774698811b156907760ee83e1059907761b982e90aca073c2c3852d0ec246ec36c87c301ba069c961873d2442237437f83c503b908fe0ba803900be0dcc174867f0d0a0dac0d7815d003a13541b783bb047e0c14394872b228e1ccc924874f227e23743a291690c9a1f6494687611d024a0423482b5051908fe5c58b73145205dc93487410e421bdc3e4823f0ec61d821ddc1750072017c00e867f0d0a057426a836f06060f0421c83bb039e0a3c825852d027a13921ddc64706e613542c3852d241617241dd443986e628ac5ba817711ba1cf43a78eca8783191c1b984750cc6073c3d687ab0b0e1cf48a3852d11ba482c515817716e90eee17487c30f8a1cf4398831b11420c72181c64706e60ba43c8830523921ca4399924916921724450405f82ea0dac33f8685035e057401c836f06060eec323805f07822cb417291c90872173c60c44398ffa31421e0c8250952151c2968377239648cc3e1872b0b9e0f043fe8fe9164d0f068d48b1c80bf00e40ba867f0d0a0dac1b7815d06da06bc18183bb003a10e402f438fa46617dc1c743bb98b62cac0d6cec92352073c3948587228e49d202fc05f06de0dac18181750c8e06b429685f72466498c59641ad86da06b202fc15d06de0dac18180390cfe1a141b681750782017c1dd44398c8e0ddc2f789fd18860b9425191a923921ca439785c70c2a1c4c2c784c31e2e269a1e0cc5b1656200c7b143bb86de0dac00e8303007205d4323838f18862cb461882e52352128c8e487290c2a171c2c788a718a10e3e44d898e86070dac01c815d02ea0dbc089882502e60ddc326803306061a3c1c787c90e4e1814937430386ee0c0c29691bb0bfe48ca019cb2b00662942181c6850cfe161c0e781e78bee11d20bac03906de) (ReplayFast.packedGroup 6 0xdcc39d83d4822f13d44a2405f8072017c4a980d18cfe48da02fc03906922294554403981a200e408b805f006204640ae8f431ae905762e780d08233063438e87b709f6173c33340d18072045c02f801d09aa1a140688119060605740ba817f0ffa05ca0bfca31105e25120bac18d0e561d3c39786f705a2230466086850ffa35720aec03900be045c08c818d0e5e1bdc068801d02ea23040ae417580be00e4068902915150576814818d0e561d3c54282d11a2d0466068803900be0db408c902918ca31ec6cd836d18dd04661b680d10072017c342811909521ff48208c5c823340a463e40d18072045c173805f006200741b68685023205746318c8714ba22a43fe817718f2128c0ba8bad031a0a54394872f233e492437b87131c4a142c1a9819f098611940db837d01a238520bac36d0062045c45789130072017c0ba8c930c860b9c2e491c882bb046401889130072045c173805f003a13540ae817f02ee32fc48085d523920c0c5ec81750b9235420bfc03900be045c0c6872f0e260464018801d0d0a29b454b87fd150e128c26183c904fd057601c805f022e063439492490062232c0bf815d154505fe01c805f022e0634394924907aa00c400e8bd9066a27920aec03900be045c0c687292492232c39786f7023200c40cf8091199200e402f8117031a1ca492482e71196467c018801d0d0a1ff45a7868507be3af422c85c7085646d48e441198072045c02f8031003a0db46488a9f1a9e05dc0c687292492232c6b7411786d600c4623815d06d6045c02f80390062046427b86ab0cbe0dbc455837b183504661b58eed148e075c08c415d822e0dac01c805f06da40a45fe411786d6017c01c86790d0a0db408b815d110e22140bf8c070c86210c16c89871cf204940958e4b180905fe1b6836b022e2294602415d89f62fe46cd8bfa822f0dac01c805f022e057427d8a431b3629120aec94102ba1eb4395830505ca20bc51641739b3633e20aed1bf14a5045e01c805f03ae045c08cc11907420a243a7860f2329046630281d710c6199a08bc4fb02321a1473c836b06de13ec0ae81250062030425484cb00aa00e402f86830cf2045c8d7874f0e5646a40b98b8f056630520b9c7fd105e3fa20aec9891b36262a08cc36b1112366c445411786d620bc08b8a671831045e342836b1b361ff460f403980be00c400e836f06d60db408b817f00722c9458d8b2302322c840ae84fb163a366c58f415d83ae05cc1ce87050ea62c1438c815d1c2105ce4178b0506ee2cb20aec52d21f104660eb84f71c9e05ca01cc031003a0dbc32f805f00722db408c8b6102ba1dac40687d316aa0dec5bb415d8d0a0dac1b7801d0062017c1b6811702fe00e459b811902ba2db45b084a302ee467c9248e250a160f54215852d1622063c3d686f3033e024422c8b54831f06bc73684b5031d06be32f87d3035d063e4268913085e2dda0aecb6d16c2128c0bb865f0792130c3b58773233e1be4712850b033e10ac296809116aa115c0ae81d3031e3f0c3e984f9186e106479141d3896a051c26f41afa38e199a0aecb45096a040426f4119822e00c400e836f00722db40bb836d166e05fc34286830cf212a473c8125025604640d7874f0f5a0e6c0e983071622191c0ae41d3909a244c7258b76835f1cf43be88dd06a62c4430983951cd904661b9882f162100e60bf8117003a0dbc1b6865f00be00e459a81d7023206bc296828f16e906be2548e11161e0dcc82584750e0a04f42e384fb09c22d1c6fa8b6e8233045c00e836f06da00e459a81d7006206bc5278b74807305fc08b8031003a0dbc1b6805f02ee00e40eb811903a62ccc27b880d234246e20e9c36d06de017c018811702fe007401c811903ae074c4178b0706fe2d020e9c36d06de045c0ef8b408233075c0ea4039a3a21bd437c86f70ede1e543a9811900722ccc0e981d58a662d020e9c57109f6490a01cc2d1073a0e841b980390a5a074a01cc0391c222c620e9c6070ae505fe08b8031003a0dbc1b6805f06d625844b3896912c605dc44686f70ea60b444b9410f821e3ef208cc4f71019045e018836f0d0a288c08b84fb09ee286c50f87fd1449045e00e836f144200c4511836b142e0db450c84d5022e28541b982e922861c1443887ad0f6a1edc0ec873d0e321c9c89f88dd07360aa4904853108fa15ba08bc36f066a24f2087c18f021e05fa02fc0d3022e00741b7805f03a6046453b8a2083a70dbc08b80d300be259208cc36f0062045c02f89690232197c1b687d112c607744b9405f866a017a0d7cb6d09ee2d7a01ccb6706ea00e40ef405f822e017c1b78a1501a62c3400e8b0f06da00c45838b1103ae04640bb84f709463a1458c417fa3c20714944411782261a1473c836d022e017c0bf8ba7066a266a0bfc36d022e046c5304117822e1a140898e7902fd06162e99240822f045c08d801d00621a140898e790232017c1b5836d17922f1c0eb8177030a09dc4fe417f866a46f20bac5d3035d045e08b81130d0a39e402f817509ee28cc19a894682eb00c408986851cf2017c51b8a87066a238a08bc11905ce00c400e8175022e206455183750c82293c53491bf0a7e205c59e81a50f5a1edc39e85050e4e0d441009281055203748584117803a00c408c8175022e017c0ee8827105628fc0bf86670cca)) (q (ReplayFast.packedGroup 6 0x30e0608063018621b41a4887d046b08d411f8426846b19142e38663046a08fe2458868846b1eb4121806308420f2411a886b07ba21a2061c87f0302019491d82071e6621da060c0c10186244c11c880703ae0d2443e84f1211106061a4887c8183030c11c891300ca018c43691cd0a5a05bc3ef811310fa030443584f71c9e43e440340c1825a0302061c91300ca073c0b480c310da473491d81810a5a21ac3ef887d21a213dc321857110ee1e3c3af876d1df9030e0b481cf1226135411f887d0682030a11fc0631f4613c43d687b504861c64907886f1d2a210443542399f16018c45885df084a0f7c44f423589da4622104c17f2031081e033875f1faa171c2a2420389561b3a0ffc1ff224d0806048911083ff1eec7b541e787d214ac46741e38bb60f8c337867d1d4d077e2cc82090b51077654b8a910a7a2a8a0ecc08b121d075633d86810b05074e0ea921f03a5075692083f683a749041fa41d183a243ac15a90ca83a30aa415790d8836f02040438f8683670dac1af41858cba138c91d862b0c6606120d7c64510b1063e8a084d0830b47d4177417fa1fe136487e41758ce218d40b9c4b9096e00b20aec5210d2a12c432a854b053613820a1c58d037e160a004c31705720ab40048722823b06cc18b8143056d046604682c8822f13640a040ff8166031c24d403b807603fc5294115a1a635ba087c63b1b4903e602583f881a70e3417c8e9e81a3303c4db4091a2a6362201ec7a1122d00e626c901680673abc2698e57095e04c2018c4af170900760198039156200c401c801d0066024453e836b007a312434280d11a3a034c089815c81a735540bb817f17ce20bc4fa40d19aaa05dc08d92bb0e521cbc92486f701a500f601e8039006600746b1403d81a200f404881d7007200cc1b5817701f2090c3c6810f182e13d47ca410f806600e41b58c23006600e41b5837b189d03e6019803906d603440bb803d094629f408d880d098613d41e48c1704fe313a068ca7d007a046c25d809103ae00e400e803306d6468c37a86f123321dbc8cf80d122be0fec0c784a481a34aec620403d8122075c01c801d00660dac01e8d15185e05dc1b5803900660244617817314f900f60488039003a00cc53e8685007a03440eb80f902ee2f7c73c8373022647fa07cce79022625bc0bf8bf681a300f40488039003a00cc53e8685105e27ac87881b6807b0dac0198039132a1a1473c811306d600cc01c809114fa20bc0e94033812229f4018801d06de0dac1b6868513ae00f407c8033069207cc09a867f069248540eb80d1022a046c08b898912f205dc08741178946075c27a84c104861e347ca411586920cdc4bd40d183ae0b9408a80d113190456251811b052a0c144c48e130e5d00ce07c803d0cfe1a141b5836f0066275c0488a7d242a0d244cc89471282253c08b86510dde047408c876b0ee61ccc924871d047244fc08a904482330d6c1e48e211299045611a83a481f3007407c8349129103e6342836f13ae007407c8349139903e633f801d242a0d244d7836f0d0a275c1a4813514fa046c01e809103ae0db401881f309ea3f3a01ec01d00620dac1b7809114fa00f404bc34913c900f634289d7007a0d244c8403d807a0d244a5403d807a0d244e7403d82ee1354251811b052a4aec0e887290e5e467c92486f70e26389428588cb1c72130c232803d012e15243c286c0812329f401c8031003a0dbc1b5836d0d0a03e46018c8714ba32540bb89d718f24aec08d84a30e521cbc8cf86f70e26389471c84c3085602441e4845918d903e600e836d01f2322407c801d06da19fc342836b06de00e464689d718ee300452d8a7d2406318427a8abd1c4103e61b68039194203e41b6868506de275c63e40f980620db453e836b0cfe03e427a81150caa19bc14581190bc20eca08cc177052a4aec2b492290e51045625d8039006200741b7836d22ce298c0bb81af237210dc3bf40f994fa00e400e836f06d60db425d8685022a046419c80f922cd046608c87730e3a375c0c689868233375c406411589760454377811919090456520811503c62004406411982360d244a140d182ee046202fc17707a900ce01c8031003a0dbc068803316f62dcc02f85331715017e1b7803901a20dac0198b2b00be00745b9817706da2cfc0188b7b03ae1acc5958b3f06ea2e2a019c03100720074068805f06de0db40199167191a05dc0ba8c8518fe06bc8dc877f23321dbc252880d04322d0c0c28c9a835f4a14652417586da00e406880331936386c6394033806200e4068805f06d600cc0d78c4902ea074e5d0906318b505d61b580d1007206bc0ba882f132906be0ba8033006200e400e80d100be06bc0eb81d30fb2359a0e9c05f003a00c401c80d1006605d40d781b7a33623020d7cd5502ee05fc5f3882f22d505fe8d491ab07a905d6019803100720074068805f06d605fc0ba418f894620348dc8e25098613d429880430eb905d60ba899482ff00cc0188039003a034402f836b02ea31246208c2f03ae05fc3a7839d07f60cd4947417f8946090c40684c309ea0f2460b8899189d05d60c687290e5e1cac92486f70e9e034c0bb8d5505a2359a069c8cb111a35da019c03100720074068805f06de0dac3428113023605740eb80d300660f140b9c2cd1a61057673c8d1c8233) (ReplayFast.packedGroup 6 0x10d419383a119fd10d619383c5227a1012193c3c5080a33e46cd8d6b0c0617dc1934405800e17242028434885f0f7c72b4405885e0f1478f8404885f17242178cfe886b34a4556903d1ae110be67c8423914a2b7a1d0c3e30b8e14ac22d842306f6497a1cfc11300c502a61cf83c5085e3c7c05483a0885f02a456f439f81522be2193cd810f163502120c6450c8e2f4a054c0a9078a122c19383dd0b8e109403d8240864f0f141bd843481530e7c21b83c5085e02a4120c3dd0a561ce47008ea3095a12bc5c28fae815312141128e010e7204942568069044a0adc120876901520c9a21cc9ff12fe0ddc4cf4437914a0f1421b848b19f110de45284358cbe26b2217c8a519f10f2e26683cb056d0efe1df8db6885b13dc2788d0a83070dac0148015051609bc13c8183019510a64cb8b9c863b410c18e44059a4635ac81e8aa687f723a4212437398ea0dcc61243c58b9e0f142e48cd2828f051c91d43f986723a52156c63b05590afe15f8f5f08023d921f0c4a90a5602c415b8e7887ab35742978d44878b447c45285cf15ad0f0625a838887770f8c2939174877312bc11543b387c648ba1d5c3df19fd0e561d585c919fe0e542e482e307630dec57f43ab85c6171c82943a5848e46120b9c1730a310e862e48afe873f172467f43958b92173c669422b845608840164137820e04da1c7c0b5019212620d8c8b903610e2632e92b2870f253c0eb89f086fb0fa4752904086c70f642d342398b5e0f6411c41f5816e031c0fa42e985d227721b0c9d309da277a1add19718d10d664f784f713a10d5e109829c822b04546a7435383f211c419c43518702241a1a7d0e719890ce6255852310f6040c28f433181664832194c63b0c6a19dc26643278b8e16fa191c2ff00590c7e1f28429008e134a18ed2551a310b1e16389ca86370e1c1c480ca862f007415140cd85fe0332093c12f024d0c362958307099a132c1eb82b6860f14ac2568157056e0fac26943038b3a0c0a0e2c561038a147a181c62f0b360adc26642ff9b7a133217cc1cb01950bbe0a68184824f049c01642ed82ae0adc36e42e989da2742173c5ff073502ae301860501550b8e19a89fa836304040d842d98c0617dc3c542d18952149c2a38824859f046c8e442cd8a5218420a0c4f1028106760ce850e855b12a415642c982ae1332160cc9f09b50af616d82df01950aee05a9160831f02dc06381ee8007000c0c74119800604620ecc00303b10616001818482eb000c0ba4173800605ca034c00300d10ade001885481a7000c06941c38006070a15ac0031ccd0ace0018eb28563000c76f42af800615f2156c003249d0a9e00182ec8537000c9114295800632da020c00300810a3e00191c2851b000c72540bd800602f2145c003198d0a26001842e84ef000c60942738006452a138c00305f109be0018362847f000c2bf423980063982066c003019908d600189368437000c15e420780063be20d0c0031dc1066e00182c08303000c711417f80060aea0b7c003059d032e00180ca805b000c0164157800645020a0c52f0435038619381568187000c2d540c1837207ba05fc00301122e5c016914101630f5c9684067986a04c4448813480074bac00140658c662ca2031c5231d25007e3f186250db9006e90886b50241000e3f983350006230a008c17f2035000e06080030022006c1a4833d0432007c07085e50472213c7388924803f248c48e85c90212213a00dc263045220cc03188a28023019c03280630036004400f80b1067a177c135826f04fe0f8c96740b191a6007c0328063067a02c42e3816f00c6006c008813907ba1092058c33d0692030405881131246191c33187ad0e5646a442740b1a5de007e06080bf0162073c0b481f5003e3a5436e87e50c6602fc00d818b0692030c49181410b9224720a0c23908ea0dc41b988370eca2252061c62f0c4a019c964401f91ca000e06080650282060411a80031022139491d852d104e081c799881c8007191c11c84bb00ca018c13884f7122608fc1d087510eda198c2e384270916007c001826f114e0cf491d8dd31091000e03182390c8e08fc1d087510eda198c2e384270e9e1bcc032800302de3f743ad84e502360cf4424400380060194031811302d2066c0d0900501863cda11fc4bb00ca018c00d8011047d09c611c864700ca018c00d8011051208fe0e785c302dd08d60a080c109da450c3db87270f5a090c250818100c608d41338ea9084908d611c806700ca42cc186901483030cf406081410976004400d813905a6191c11c80bf01620194031816f039e07d40c0823f046a171c33184750f5a0ddc39591a910bd08fe25d8011003604e4031806502de073c05f80b103ea0604323823f0b8e198c3d6872b235220b211fc4bb0022006c09c806300ca05bc21384250eb60f24272823f106908d60338063084e08d413541818976018c0c08271023621442ec882d084e2294245801e84e30b4c0338063103a1764213826b0ffe08d62458229003d060611c81810b9211d41bb8826830308e408d85c908ea0ddc42f4141818205041a4882304720cf442e811b23521ca48a380051271050625d806500c6006c0088349125a20f4452833d0bb2007c09c842709164b2a061c70f23e60502060c181018614b48e680c100c608d211fc4ed0d5d))) (q (q (ReplayFast.packedGroup 6 0x19e02680668187008c061425384a6095a160c52305823a5213bc4f90bb5023e4f984f113c1022e045808f0a3905ce13b81728bd7056c64e85868bd333942768cdc873f0e7c2c6434f9f1a0d3a10ac82f0429174e2e989c48987130c27c86c48ba70cd42e943bd87de0f6c16b433987f23a5474e83bd06710e262548e7905fe0e2409845db8236202c3f386608ba7017c1a189c48b8b3ec49734297852e36b22e1c267054916de34282a48b5713dc4fb4327864e26e22cdc0b323f516163cd857c8b072bec57a84f715cd15fe2958e011106055a2bec20f1bf915de6a18d248aeb149c954456f9a7a346a2aacd6d1552075c64d454b83e20ed22a4c05106a51516057807c8a6b149c29a922a8a832ebc6c1453f88fe29ea29dcad10f36167a29ccfaf009a48b404f8453016e3d3a29acd490a090cee9168452865b0cb419d433f87ba1fe219ec05f1a050cee19d833d067e14c602f8a06896712cc4a945218eea1332187c30f1e41142e025807c821b06ec0864505828607bc2c644e7a1e643f42038f5486ff139c1bf837717f5139e5c88375174913960fa8ee889bf3ff422c44c581923eaa261cdff1a5d12e62d990b68817102c49743478c9a1a3c1a387c488172ea41bf8b9517fd0ffe25c840b07fe446225cd12b125644521ffc3ff224d039e073829c8403178c2f68200896f44e4654447588ea360a259c9f503ae2692076c0ed05490e1e1c389a0893335cc29b8d4a88eb17246be43d5812244da08ac1151f3a0f52202c9190d96215c2978d4c855f196415785c4861f0c3c7d94325a56a0c943ea840488e300a41fb4383a47616b210bc21702321712068c0d1181e0e0a21bc52b08b110d68ad87a8885f3d1420690bc857f49fc6a58d2d09d6335a0f8c0b5018a07c20ffc2bf03fd10161928f6a873f11b42c3438393ea13bc4f1431187d2124a16bc28d04e61e1a167cd490b110ace0a1927c851f13cc4ee422f80f6122c210414187ba1012091cec3055e0a3a02fc22f00be28ec0918007056610dc1678465179a40e427c80f9177904a64658b150319048e02f843717ca0b3c159814109322f3427b80330cce1eb41218ac506de048c094414185660b3c02f8bb314762f940eb84370066001c81e8bcd1c360fa415a8bd5043213c40a09117073e2f72167c05f17850ad641f84831cea0494095828c8567017c5f6422da0ba2f2a02fc437067a08b402f86470066001c17282b30212472410c81130906284408d8ae88567017c56f422f867a10da116caf900bf10dc19e805f0c8e10dc019800705ca08bc234822d0cc647243d587b7228e1c9c159811b086a34ba159c81f0c8e00cc33187b70e4e1eac39991470f5a1cac1728ab3000a0ddc7b1926f1d02462c1ce85eb0bd20b5c0d38197070508b621b805f000e08bc23482e50c8e00cc1168a60845f001c172805f0c8e00cc64c91c9045e2a9c08d8d22845f191c01986630f561ccc3d6873d000e0b948e48113021208642958e011cf22a9c11786dd18720fac1598ccd1a82313427991d4856718cc1b592a3085d08be32380330cc61ed438c87ab228e35ac238822e845b0b3c63e405f886e0cf402f86470066198c3d6872b045a001a02fc2b30c8e31c401986630f5a1cac00391a90226042410c82e50f561ccc39e85271d2a1b742698cf907de29fc46b842f19d2017c61042b38c8e00cc33187ad0e56001c1168cf90c8e31c401986630f5a1cac00391a90226042410c87b50e3211d453f8cf1194e075c6e884fb108908be0eb88451ba108b653f92e719b9000e24183e9075e08bc0014129845a0c4415a86311a7d048e089812902460acc26242b5845a1d1c18882b50c622b22252ce0714ad1266096847d87d230e223ac3e30f2e133a17bc36b25460bdc15b447188e234ec27d8cb888e313cc66190e319a111a641f83af060e4102232c83f07d241048f1830688c70dac17b42b387920aca17bc2f704f646041b28984888f12ac5dd81f8886f260c32380331346198c3db87270f56451c50484359ec617ec937442f82ae18cc1e2827b04663dc40d94423844616b21b3cd9106cd10162458eaf0cfe38741e1922a87a3177c1f1842504c216ba1e2c15704f61da21dfc94d1fc6267a07cc5df01f1060e01081828357008c0d54137898e04da1ddc5db1be90d8e07987e88563165c1b141b7810606da151c4ad0e3d076e33c82a503b60a8a0f0c64b1b8d054632a81508357005c15840df8356037a06ec0dd03c10d861b08a0285671d1c159428ba38a0a2a04dc09b0fd90ec600c809d00aa3eba1d5c09d06a70a9415182db050d0ce619c843b018e04ec1a943a189e62782193c4f913b10c7e34c8fc0848b496c4f740338066091419e89fa848b17241e285c7048a3c7c920822915bd09161d88cfe81f3122c21740a99d3a3a8c25587cd07f20f4c21d4033800e0c9c1e280f90b8e02a4293831f077600cc1ee8cf881f303e42e48a0101520f142e38e570b920f141d58d7881f30f1407c8f1f084503e61d0896b077e0e541d0896b064e02a41e282250b8e0ba420f84270cb203e41e8804b00f21d6401684b51e96138c29685510a96154c78491d9019609142df85e51b861b847f489ff23ca1ca21dfceed1a450e862e383c50152469a0f6c69703da17e207cc1e5084e19641df80f8864f10142e480a9078a) (ReplayFast.packedGroup 6 0xe0e255851b00c642747cc435d8ca61b3a191cf550822440218ac01119750bbe87490c32056423488085791ed50afe0588322856b11f41f4852b025602c4234809f9f5e027c7f9833a855301347cc42999076117a149c11b14710a4619a8ac2851b16442da427981b21c52129c021004e0bba11ec35d1a0d07160e285588327140c22040fd81fa064c36d85428473140c2ae422b806e362a105c07b0fe1041e09a8131020e132a0e8c32d02610726148820a836337c46f7868681a3174406841758e5246a20a3c2b1045608e2068c6570c6e19c418a859507da0f6431a817503be1dd2062c32d114a08a41bd80c5114e188c06881470cde1abc09a801d08e603748ee8ff8828f03140688349003a08a4357837b114a0afc89580dd806636142e58cd681a318e43828229018a16bc06883ed114e18c435790db06f622941968687075a026c225845106a6037409a807d028e0cdc4d891dd1fdd051e19681c9028e04d40f98ec5070e3f147e68fc71e4a3f44207870a828f04d40f991dd16b23f447e28fcd1f8e3c942e5870a81bb08a406285af0c721c1434385250bea0eb40688147069203720a3c33500bd037611486af114a08e4453837b04f103461b682dd0e1903161bd8229114a0cb438286390bba08f406280d106da224c34383ad021e17d404e8525051a094c0a380dc81a306c406880c50bba22946c2823d0b1e171c3828639012207442928687003a362436b82930d1e1f1439b85b485270cd465641d18bba229411e84bf018a024411485a10b2e0aa43428faf05320a4c88d90ad03a236cc86c42a9836208a406882b5018a08f42cc85dd06f6229438283ad0bea0eac13cc14704a7203c1ea41b18c7238fc292870506d60eb411480d1056a22942ee80c5047a1684318837b04a606c4407425387aa06c61c1833502921222068c5dd018a0dec11487050c7203448a78581003a0cb409a85fd08e63fba068c32d0bba031411e85a10c5e0dec0d88685003a034426581350bfa3fba0d8c0c50bba0dec452832d0e0a043c06ec1350bfa26c431940c5847a16641148705018a00741d685f501ba0eac0d883c100bd06c62cc82dd0d9a341c14383430a95037611480c5003a1c1408783ad0c721a1c11e85a10b3217741bd88a5065a037444986cd089e09e4134832f049a0d0c09a89b123ba3f5c7e98f2b1fee3fac201870a81bb031400e82290bea08f402f8267054a02741e0828c818b08a42c088a506f6177438280c5097e03741b683ad101e44b206ec4bf00be0cb419a909908e647747fd40c584ce229411e837b09861b142d085990c4618c4114832d05520a7c15288930d0a0dac02f845908b6094c683828708d60cd419580b5018a37e4134909909361a240a981b12112139c2b280dd1fbd0aa6452823d06f6130c36285a1065a1c1431c826908f6113c343836d00be0cd484c86891fdd08f611485ad047a18e438282670e1a0a4c73a837b0bba0aa400e82be8553439485490d5055209a45bc8f66847b099c2ee823d04d208a431c87050b5a1c341b5836d114a017c25f838d195a02447d382971eb908f611482670c721c142d6870d003a39d42ee837b047a0cd4239423d845239d4196826904b60cd484c870f23ba3dec11e8fd28e1f1c3c7c981fd1f2d1c3e38781fd052e3d02387c2971e8d08f611e8fde8e1b1a1c22882a48e0b18a445288a7097e1206133923485b308a41a9422f816214ac1b58765045e09ba104c4430aba120456883f111b245cc74a401180220822125c53705b2092a17cc46d05f11bfe00b89088dfb0cb400346fba10e3ce42069088885f10bc85f46ef8a0615622d5c5ab157d1bb60e581a08dcb3d240c646e1875e0f1c82046df8b2a174432991ec8db342a4853840d1e7d1b3e2eb87e28a8b004c2a241298e4e1c7439081288d97198c3d7864319a91b1e85f84d9201d07a615581e88a93015c2a44231a102102479c420b84160cb41184445871a01ba01cc4450d0d004601c80108d8300a424c42cd8d2a0b32238c01508e11aee0c782748d6702d46d546ab85561aaa358c52b15b911be23785f286f30de42e946af87d216ba241c4830ba51aae38681e88d2748f4184468994e6179c76240f781ee424c84d860120e50f562ac83d48b9b108c1e38eae880b060415242b789960f6c15b43ab851a168c1d543d5880a0f52299c5330b9914fe29f8a6c8847166421143c78c5e0f1c0ab424ba29213c4125465180d20a7a176c52705da055c1ed84ca80eb0bd403a4633812212fc7fd4615856a174a1dcc0b10b020ee482043a58cae17441d245f9955617e45c143d987b20fb4139460f8bce36022fcc11b1a4d17de5cd8ab08b572bac08d8a1289bf137c24942a3938e0a8a267c2dd15f50f5625f83d48933357c1fa84ce886f084c073433b8a560cec21b41118932362203ac4b50221016603a8058845f18cc17f4025802600941fb92b880b3027409583eb00b100c619683dd0e7238044df822f006115be02583f6885b10b42b744558b5627621e5c6211b890c1e295830707950f0e245852907ba48ac757868b0b1a0f0c93384548bdf28442ed8ae88b9b14dc54741e1a28e1ccc0f0451d865a2d5a223c5e70b990eee26682ff0996236409843b38a46111a061c017018502c625680b083c70eec0f140bf809a02fa12bc5df0765)) (q (ReplayFast.packedGroup 6 0xa1c00c8021066e033c2c28a5703e6098c2f68b592119033e196821503e6098413186a1019e0e5425940cf84c21862010c019044e065c07680cf0042048a067c0ed019e14ac0cb882f055a220c0e8882481db0064314865d04a2098c2e04019905e00646cd80cf850e33e203ac32d07010066197818100320cdc3c080518ba6340a00cc075003216c40cb8181104a0cdc18984a90c7603b433b852b1d8607cc2e981d3096601440258247092612dc067909121263cec82f906508220642076c4a90302133203ac181050e007425480750cee13442e1831301da121c037839118961202076c39705ba0a741529297008a121c35486a30d7201bc0f482ab074e49148c14075803a01d4133829c80eb00742fa8019032e1e1c2dc84a90c76164c1438337030201d41568e53040d01d632e814d00ea08f41954019850e0cdc2f18019095206046af4019803a065c0c08825050e0cdc32e84a90c760a4c26880630ba619dc666878706b607640ff80190d66481421a80ed01ce062c6868385096608c2149c181050e0cdc0cb82af0bda0a4a157c65d0c7614ec3c34293803a12a433b861909a2012c07641ff850e065c32e863b0f0e14ec0cb8787050e197400e84a90c7607fc076801903b106060c087be824712a431d83c1024506060c082928427084c18b4293850e0cdc74e8289040e14ac1d84289829a0742143c705066e00742548229050e0fbc36482891c82134402683d485130cdc33e852b0896340a143c01d045217d40cb87050f0e165c1e082d684fb0cb41e0813083b3167c2be8017086d065e31881d911be065a103c5d31afd065e17582f105e60bd40ec8cf90a564ae40cb83e102621e020ecc1d905e60bd41038089005a0f5c31683bd19f1081e175821505e60bd41038cf905e60bc400e82d8840f12a46cd852b11060afa0ecc2f305e200742a44197803a12a404e8e5300a60d4a076c04501da01f20c0c32d028304d42648388826f196400b81970b160aba085c4d503ba14dc28d404789a6011c1e740f18a2a0bfc7cc84cc805312a46db802909c5039600386e5132500a608584b50052005474483290b421262054c29316250286050867f06da07cc34280a90dba12b425780e50a0a02bc03440e586da07cc33f86850af61c4405c80688153028433f867906da37e40f986850c2200740ad8053079e02a42bd80ad0e2206f4072867f0d0a19e43088053079e08a41b68711026e0c2c4e3836b003a18ec62580f106ba0cdc2be851704c60c52078c263074209442df40e582820d3a054c67f0d0a19e430880a100a60f3c1b6818f0152271c22087c103e645c41a7867f0d0a19e430889c7088245c411490ba8153028433f836d03e60dac054878904fa19fc1b580a904c61a7c4da40a18cfe19e41b68df9031e07cc1b586850c22076405087cb03f2153c1038181053e3a54143802709b5028614480e5014219fc33c836d1bf207cc1b586850c2214141e780f1002e0b12144c0e50cfe19e41b681f30d0a18442bd83cf0d161c441d8834f11d503961b681f301ca15ec144867f0d0a0db438888eb06470fa44fd43158c4e10b419b846912ee0c8c18a4469934e43f2216c5310a260e862f683a1011e44aa1d0c54104010a261f1814119f103961b6867f03e6007429a40a186da07cc14480e501410a2633f836d1bf2063c0c081bf03e60274144869b24550a2633f86790d0a18441e740a18142386434541d983b21a94078881a824b18ac74d8eae811f0a2404781251a821194672412589e60494144808f07423334653846915ad0e86018834f99f2235c11b8ade80630f740184289869e13b41448d22869f3504144d27f024a023c07c85e8824b10b419680330742044c1a7812509e2152c10c83b91ad50496047812511ee0a246a0454b8c8a1a4c00343a18a960e84678454b89f613c465d8e0119c90e86700834e811f023c4fd927b074226d43fa823712bd00c63458031059d150e0c68c468a3714bc54e40db895241e206ac93b12ae075c4ad40cf819e036c06a8f1c819f3cec0678f8e89cf49c462344c386922752244ce9504061b040c5448387d211f42c08053079d11ce1ca866288a300cc33143cf820e134a1dcc5810ba50a3602a89c7026242ec2d08104846308c484642538c9e0a32121c01504a508de1f185cc8457101c1154003907e000a10bc83f0771030e01380c2840312fc10041978b3a085a0b9c57f1abd040608085ea8117022c0b9401b8ada39e2006cbbd199a0cdc0068cd700362b5c45283e907920e5436587ad04861cac658902314e1006e2e98cd6801b33345de82370b2a0cdc36284bf032e16bc1e7825b001a09a47b6400da18a0aac00d90a5006e0034090401b806a006c0f443cf8b8e33342ca826704d2096c8508f53216a0f3c3ce876d0d96335a1e7c70b0c15065e2ca84bf0d8a0cdc11485a3032e097c8754197897e1b14130825115b20e54365911d1eee43243d6803702420aac39586b5032e315211bcccd0b5a098c2d3400d8d6a1adc90886e9046e00341e7444f8432044c241444b818a174a201c3950f5d0fb613b8d1a8787293c62342cf87ba366c2458eaf078635842558df724ce0b3a0e6cff921de3dd47da910d039a425a001c52b00050f662e58aa4839b06640e643d599961a621d5c8cd21750e1e083862f22ad) (ReplayFast.packedGroup 6 0x3832100c4d50d021a0c33d81ff0362002c78741ff8c7618f409a41fb806612fc78d86391af218e430741f18c7224820f0c25f1cd106761bb82e509420c14394872f03c21c4c260400d999a00340f881fb065a06745a641f183f60e940f841fb83e20d146338cd9177a07ec0f881ff15aa22fc10c8201065a2ada100ce710bf630f20ffc1fb114a33320fdc00d19a5065e2938196801b00341a281f0801b1bf40068ad703f61cac0f88ca7199a2ef45388e2125ce0fa465841fb8f86003466c8bbd000a319a006c313001a1bf20f8ccd703e22b5c37e8ccd194e04dc0ce805e82130424227926483e32b5c6668cd7065a231c6628ca714e207c43708cb081cf09ec11180e683e340f400341dd800e0fb454f41d984c209a42d4406989f201a202dc32d1571003e02d800e804b14a4012848b0509074e57b84f715d107460088d47035306a4881410b821607742998a94839b139c00341a9897244020a5d10f0ad241fa09bc5290e0a07ea032c39500ca023c333406580ca00641ca87af15fa019470d806500320e543d78ae280d313ec68d4065839a11cc32183950cce1ebc0328d2b09f233540ae8d7c80cb0e5433387af00ca0cd41934065a4720e540e987af03a2073403489ff003a17d4239863f02963da403287f70aa606a40168249026d06a60d485d280d3074c1ca87af039a0814121892700d1074e45281cc83a30e5433387af066a11520e6c3950f5e2c0a0dbc61b0c7208ea03fc07f158d037e03f80de833f01fc371400f80fe003a0cec3130019022604481cc832f0f1c15b84cc8323344454c818d82360b0a0c2cd53153640f4689418195822834932811b02262b9470085d282bb08a41bc415182ba05360a68af300660544660890d1aba18e40c08d170ba60f7c54e84230bb6046c81e84ed24ca355c4f68d3917c206a40a581848317046c18485d5247906066ae8ced02a2330448683e308460f1c39c415182a205766b3834913d905465798151065a2dd454e90391a2e27b46ae82290c2905464f681510692359a0a8cd5d121a13e427d84f31a2e355c69c83b90d920884176414d865a2dd209ed00b0875034633d8683076a29aa043cc3f0ba502161b490d6810707c40bf408187d216bc2d382b1070614e203fc08701020e5c02f807f0106021448f893508061eb4379872b0e7a0d5444b867305e2034441c832d000e04f440f88e71c5e00641d7891511ea0f1c11b8ec106022314223892881a3174c04340818102021c22880870c82191c06888808103247c41c86fd0f5a1bcc0418081103e38e40cf811311ce000c46a413d81061bcc04080071c72207a068c32f1165033e09a863b120d021e043815d0fb5021e06889310106021c040813d121620a406788ed1c4a1e0c37c8e390ff60d0443040cf9262062c09e891b0d2a20a4068890b029a020c04380810a4e033c47e84a70a1e06743c181cf0df2067c0898180827b062c068893102a2020c043881f031a22b447f81911a36065c37a86f10e62467c288850d0a1e1c04479852d0c1a184c32a801909c221d409e8e7e832f062c0c6881f01060204068819f0226064468d8911000623420c8c8ff1262020c04380811c4a1e0c37c8e390fde0d04003418d92621a54068818d0106021c4828e250a22143447388f50a5a0064168418d923e1e0c39089310d2a05340a88083010a22cc1aa889706d60eb446a418b903e054406889310106021c040818b121622ec71781d70de206748cf84a3094e143447688fd0a5a44920c5c0d10106021c0c58e2f0de2467c72d890481a3034449a415d869224c2068c0d102ba207c0418085031638bc378924906aa225a0c5c151116505760a880d1126205340418081010a207c44b88b3122a0d541ba815d0e821c8447a86f70f92192c348852d11aa0b340038e390532239a068c8d502a222cc4988525029a0dac77980d10962245447a85370c960632068c0d1031614b44988525029a0dac779818c831724c4292814d06d63bcc0c580d1031b207c48a81d71c5e1bc437c86f7228e1e543a9868d0b7615ca068c6490c9a24a4498807f10f2034448f418b8a4a24c40a6836b1de6245429b8e0f11e9060629392c10d161b7434d855d0b0e14540db4151868a24c20a6d2a70ead048e6f58de50c0237ca082c013069503b6003818d1325034e2a1800680eb01d400c8e1b067901d667c84a5104a295c03a84a901a6121c221843307cd034e00c807519f21294412812302a2154c4c2801d0d9202c404480d3045e15440a6852700be32b410080ed060614c2076c6590d922094254863b020a0a9c15e80ec82a333e452b844d104a12a41f341238032053467c801d0a4e18ec22b915900be048a0a6c6730889048e29384a50d92209452b80750032007425489bb0a8e1bac78486750246023405c80bb1b3e0c82091ccf9016201d400c84a90c760afc02b838d195a080432c820f042503b600c801d095218ec32c847905f608341ab40cf803a043c03a8e4102a101d603a8d9b04fe33e203acd9b07c633e202bc02d04e245da00cc4a90cba065c1438019105e01d402b80cf0c5209f419440cf8042065c1438019105e01d41e980570cba12a431d820f0b0a20c40a6829522f202ec2f8887280eb3754744867700a61e1c03a84a9051220c2010c32f105e18ec254865d032e)))) (q (q (q (ReplayFast.packedGroup 6 0x13c130816d01d6003403e8045002a09a412c807102c2173c0208dd91d7239a47468b711c1901c601280410c2e187c1898395014a0caa035c06b004a013c0b686390c2e18ec30e84dd05d101ae2f2852d00d600cc4c7406b80821a0c012804f04c203ac0df8119053a18e457e404f8c76179431e804f0a5a01ac039898f14e60174038407380e2013c0128041044a0e5403c816f00f60342038c00d0b9e01ac0068071004a09a4787407189e6002a035c06b001a009434086830cf601c413485cf036101ae027852d0c76179401286810d0619ec0388ded00d600cc0d8898f083a163422a406b80e2020c012404f80d6185c30e804f00e2137403980710c76009431c863d12d6020e0b2884a80e7009431b863b041637b2038c0250c7618f40b58134809f01ac31d80250d0218e430b863d0c3a0034034804f1e163c0403887dd1db2346c003804b08e20fdc5a2802b09ba37b4045811b021501c631d80690c7218f478087dd08020772027c04f004901ae340867b0b0d017603d8024809f03bc8a2404389d6002a012c0410c72185c31b863b0c3a0094027807100e601740e080931cf61ad4035816301060b5404a804309c205247808e091e1611840da819e80870094021807100e6024c1a1806b02d2058c04a833500be0234006809103ea4a0a048c63709aa029c00584bf01223c4a04ac083012601ac0b18169039e0d0c19a80730086009431c863b0c7a0754296808d0bf21f840548bca811b01040e08de10246377456780ca8107024c03581690686009431b863b0c7a31f40418deb1e020234642406b809e181c0218071004a01ac0208073038239ec35e869d009e378c741406b80e200340208043012a09ac2ec802500e6070473d86b70d4e1ad402e804f00d600d410e81fd0c0e3a0a035c2d51c56398c1cc860101be01aa04ac025009e098c30286071e09024e012808303fe02546f540838c0e013a039c04f004a181c6d740719b520094771840d1dcd013e01280411d623684038804f004a01046d080431ce618ec31e8135066a044c0208eb103821a0431c867b0c6e0d0c0af81691d6a37ec719858d02fa069c039839b000e1d3c3958555235208b2027c0410c7218ec31e8de512d601046f2804f01262e02027c3350082013c6e48de5004a3ac46d081c101061ad46ef86390c7618f42fc8a8917960664719816306863ad46fd8c7d093a1f82027c0411bca013c5c04093811a3ad2027c0411b42009475881c101061ad490880431ce618e404985c704d6013c2e4841303923a42049c0411d72098c3858e54811b13b400540839cf60104038c40d1d69010e021825b1ddd010e0208043004a180c75840438c123b8c012c0250b8e02e42128043004a171c6bd80b88087010c0f880410d060a9431c863b03ca18dc31e8b450ba616ac6f4406b9cd639645058e64808711346e782971b51009601280b90c72121467c40259dce36a405c83fd004a07c40358083082e010c0578093011a01c4020921101763aac05182791cdd02ee72684131ca1024e1fe80930d6a484405d8e5e815f07c405c80251b5201ac12d8082812701046c581211c650236079823480e31ad4038408387fa010475c8e6901b200d403686b50d6e377c90886c301463a3405782cb1cd2010475c86830422020c07980e91c920a946ec86d3012606547134083811a0be46e081c31e2a383408b8e2680d718e431b863b01060524041811d0c3a01ac803834300bd020e0f88025017216c424880830396068431c80410d064a2a05dc0411d56028c73e4025817200942ec8eee80e30ff403840b99dce36a400686390c76101c76a83f1089a0a5c6e740af84f23a82012c025010712fc30b86370c3a13747788091011e3b9a012c6810c7218dc31d846d010602bc05c80bb017a00942e98932810707c402082050086020c76e8db51d7239a406c814f0da215ec1fe806d0d6e1b0c37487b91bb21b5477d83b7079a1a04341867b0c7a3c3c25e81b100cf05a4033414f8082020c75c8db503e203641028edd008639240bf86bd0d3a053a0bfc06d045607820a7c0411d720ae4766408383e2081402186390c6e178c1fe8083029e36a406c806d0d7a1a7475f82b91c75053e0208eaa8087053c6d380431b31020e2bd817f01060d0c15d42058c7218dc77784170bc507c613182510c6e185c30d85c103e2361425f81fb95263bba0f8c26300663bba0f0ced908123c3a0a7c037006a39720a4c31d0aed01061338040823b18e431b8d7e8083010431c86371afe023c0198f0e819705f46f340418082186c30b826704aa1702020c267008101ae31c863b06b1010631c863703f6133c0fd80410c6e12fc0488f1a8083010431b81fb1b0a07c431c86170c3e1a0c30e85ed08ea01ac12a826514d6494c8ae8201057a052427090270aae1b9c6058e770b663b42035c11d05b60b7c02081f10c2e187c30e81e10196053c03592890dce4aba0f0c6390c6e17b41329252823b18e431b81fb15f501060fd81f10c7218dc30e811d0bda0784535846704020b7c16d8040840318e431b8afa83c318dc0fd8d850c72047423a86490bda07c4169861f0d0601ec65783352362494c76b821b057a0d7c8a98c0b22fa2b4a08ec4d50d021a0c33d81e104aa3a340fe8201066a32bc7878ed700163b340d8811d02be) (ReplayFast.packedGroup 6 0x194424781010b0e1bb404c407f804a016c05e82470cb61d2c05c83eb07ae09cc33f809b0cea017c1ca803100420034019832d017e02ec14780cb026223bc06781030a260dc43c9808d054a1a6c03f408d80660b4c18c899e80ff091c28985b1053a0b1c18d86d9085e439437d845d011a01fa065c02500b600c4010874b01720fac1eb8273017a091c05d80bf0cfe017c03287ad0e7a14ac19684990592148425783c50ed2099c13682a50d36032c2898371000e35944c940cb801a00cc64e815303761bec2c483be817f009402d80b907d619fc04d8031017d02f601280b907d619fc04d805f00b600c405e80bf866a01f205ec0bb004a00c402d8021072a003432f828f0bc6003434f8f750d360a5c7da40bb804a0cd402d40b9804a016c295832d1d3a134c1d88335020d01a6255804280bf085c0124033865e009402d85d2804b017c4ea802500d20574019800d00be1bf413b895080d327ec02fc02500d20d0c171805e80d30cd403440258dfa00940e980b8804b2ba40128adf12be03e400684f901721bf2012cae7017a009405d40bd8dfa046c507402595ba197c2c189fb09f200340f68025052102ee77686fc80d30574034409780ca1ed438c83bf0176006412281150ae2025a05dc3bf00860d644ff8e97012d02e601985ee815f0c94006406380c6010a054c5190085029e0fc8042814b0c4c1bf83728137026c2e940a3837a066c202409f87fe003204bcc91078635ba04ac269212d024e23d8421001902461ec800c811b069c0d28ffe81170acc2c640098012380a043c00906a1020e00483aa810300241464039801200e203dc009047d01e60048e3e80bb00243434031865a00c2020cbf1188d00c6018834900f100c6196808100f6366c018805d04823a8c020824500860f7429581150cca1eb43be8082810301041ee852b09960e1c700405d940e0106040807b00620f74700812b00ba0cec21580410a56132c24f81131d46010c6cd8217022a14243bf91991fd10206700812d00ba085c55d405d8a560f7495c830708463804089812d006201ec6cd8d7f011e0174565800680833a8c1ee80811c02010475780b1137e118c257808b017d021619686fe81033a8c03d83dd0a564ae40428081010e14c4700830708c62bea043c32d010d022e097852b2572049c231809e810f14ac040808507ba021c70083cf00a601346658afa810f14ac1ee92b91d4638041838463160102067518d9b0ab20cb404083dd04fd020629582570bbe02040f34085801214ac03d80852006017a042c07b1b3606bc29583dd25723a8c0218699011e00cc33087ad0efa021408a80831c020c1c2318af8810b3a8c232832d08fa14ac1ee92b90dfe0a8c7d7804d055209c413f8084810709144f7918d08ee114c215913b13b901ee19a832d00f30f742958079002a0f3a03cc32d1c0214ac1ee8131009a0cfc805845880e714ac1968335079d01c64e3857480d308a4034405b842e016a035c69f001901a602d83b900d2017c1a189d480d300cc00684f900be0cb400385db147649941a191bc80cf1494021405b80b6017a02ecbef17c6092c5e9405b868627ea027c5cb0019010e4f4804f0692010c578404f8086013c02d86951ac5016e021805b1ab6010c0628cea80b70d244f440578a52120a021cd5900ba2a6c0218d13072a1bf40279039031613e410c800d0ba6021c218862f0c46165c3f5808e80870cb4003804f0baa010c4a48a990c2a086401986630f5a1cac18481130d160fa453c40438086016c56d846512b1010e576806713ce240c673830d05e601943db80431912015c61d81290299015e1868027002e02c417b827b00ae0d94700848880cf010c0128bda80bb010c02f404f809e025c02e404f865a001c0a8804f15360174021806719160b940eb837721561cb43a68219228e22fc1418f6280cf01741a489e6809f013c5ee405d8086013c02f8d62809f013c19b8d62809f354c1968aef000e05441258d3500320612021c32f068a358c19680070ba601740278043026e061202ec04f0086016e35685d2809f0cb4027805b15722b045068ae505ca06344ac8adb0b9e07b4006405b80ba00342e7805b00d22b0450685c515c90176019818100b5013e021832d00662b040848ab880872f6c576803306da0cb45b782e502a2064493281130ba614ac73c8d330496353c34b91510db901061678e00804b0c4c02f400b8e521cac8a3874f05ce1a3a004c61d0c76185c01280410016010c012805d083a002482a807b009d017601282690086107c01280410c2e18ec30e805d00171354271800b026637a202ec025008601ec20d800920aa013e02086370c760d8412c81fa8087002401286390c36185c31b804f1dde17b412c85bc8083010c0208eb500123c4c2ff8f0e809f002401286170c6e09740db404384d20092004c637009e281c02e802500ce05ac6f4804f1a42019c01281f100821a0c03882a50686096407182a102ca01ac006804f0d0218e433d86370086390c75a8e091d0e0024763816f0b0e1552038c04f0401019e0278067004901ae027802502da019e130804500821a0c1528200809f0094027816d00ce18e44ff406780e201ac012804f04c205b431c863b0c7a01cc033896b1bd901ce0208683054a18e44ae40718bca01ac69b8371004a)) (q (ReplayFast.packedGroup 6 0x2b407784de81770a6c00540b986d60352033c0670085023e8798f55011e43f2054c003068a035204ec08d02aa47f4266408d8a56149c046809d00b22b7204ec003013a023429580a900d6078c56e40a9800619f404e866f0a56188c0ec808d15b9027600185dd0139028e1a48002813f175c001409d8d620236001852b069202342ee89c0811b000c1a4852b0cfa19bc3118449138101be134809280b3000c0f1849280a719ac001404d80060d14293869500b20dac1b780a11192161c29680f100de023404e84d3079e3abc0898053009a127c31287e304ce0a7c1368007132603940d1895506ea250a04ec32300dd026e4bb9100811b01a4021904104124b42037c00300b20dbc29386950142161c023c0f100a2011a02cc0030d2a149c1a280591d5e024c03491510d76014202cc003068a149c34a832d011a120c72083db079600e402c87e300a201bc2d28df9031e028a046c32d011a051400187e30d2a149c1a2810f0102025c028818f04ea125c0a1805e80a3000c34a88c911d60142046c0030d2a149c3128621021e0eea03dc64b0d2214b429e80a680b701c4895400b80d2002a014c48d00a1006e85d84ca8033000c1a4805b1cf219f490a801b0caa0064014405b8692195406d8019866e006470d805a80330064046405b865a0cdc02d852b040d016e73c8dd5105e0502028c587073e017a023c069014e010c7578051238100368438f39001a4232019c3450005004e2e380050026194c3f1804f006600c467c403380f611b404d85c70026001432987e3044a19bc07f8493041219f42b0805b07ae00cc254801b008e04ea03dc5c70026001432987e300f60d14272407b80f6004c04e8349002502761a285c70026001432987e3077d01ee009912500f6029c11c908b210a141c81a407b8b8e004c00286530fc6124c07f809b00f623e4013810302e501ee2e38013000a194c3f180ff0406082494e800a808f011c03d409b8b8e004c00286530fc60f941f584928027004c1f48005114a0232005c041015100160058005009e026c2f64095a4ee131424d404f87c60c42005c00b009e00c41f183371781013e0058005009e124c1f4833717d5002e0028477012a013c24983e907ae0fac6b4804f065a2df41a28d7d192e19341bb800b2352044c90f84991a8e01a40388706812b00141f180948133044c04bc0690082133204ac34500621474637803119ee00c42e3838f08de0c4c2cd834507260b9467e85e706ee0d1c11981a8800b025c1f18099000a00c428e40058136171c00f8113068a1a54293809d02ea171c1a286950752451c04f80051c2e320c296853d0692025447d409f869227fa04ecc97035a35f204cc09707c6026419b809b8062081a04cc0311781025e06e834901ba0d142e3832d003e1f8c32b863f009e26845028113000e26048d48377001502562bd80f30182029a036c3fd00d9022e1fe808a81130ff4044400d881e0032047c407001901d623f800c80e71034006407189de0032032c4f50019017e281856280b7140c2af40598a0610fa021c51f008501462a68042808f061c02140418a46010a01cc671008500d6235813c806715848aa855e804b00cc0128ef480673bd426c912c804b1b1c26c85b322550086118800c803b107c04f40098082001a001c025004200240198003008e01d400e831e800701cc0198065006a192c001805100720dd434887c902521bf2028c009004a148c2558021002600cc02c80790d320cb402d807100a2410407883b280b70dac02d400389aa002401285230956008400980590a5a023c001836b00a2016e232819705fe039a028c009004a0cb416040038012009429681f902e21bf401a803300ca00e41ba8025002600840048bf100060ce2012c0090026009415a80508013008402f809500b600cc032803506ee004c004807323324b9c37e4009806a1f1448b88a50011025619a8024801300246c2408f80120442046c00915c1022e00484fc81130024280407f801213fa039c009156101960048ca080bf0024696405b80122fca02cc0091265011e0048d4a8073002462b403580123622001c0090226000c2fb4033868600960048a068043002458040139afe00260128009042e174a004caf90ba6004c11480250062003402d802101760a3c113821f072a0c4c295832d04a2097c131826100121d5447780e101120b22004c02500b60e5400982290062003401080bb051e09841318f751e2200cc92380a10011004e0238025006a016c01c8059066a004a02cc02500b60c4c018800d0d3e1b6412d8267085e1aac8724013804a14ac01a801300fe017c02d8395006200cc03e80eb0b1a0efc04a4039806a009402d83950062003405d8039061e09a47da4039865a0094009852b079e00d403f807900be016c01880330116121c1fc8096806b004c012805f00b601943d98709072a0c4c0188021001a11dc01c83c90d3602ec147841500b23ed47c9825b04ce00d47cb8f9f03fa36e40f44059804a00c4006805b072a004c0108039079211dc03287b30e12017c05d828f052e1052023c02500b600c4010808e80730094039805a80270094058807f00be016c0188021001a14ac019832d002e004c00a805907d6027417f828f008e116c22c84d303b60c9423580390142422412d8267077e) (ReplayFast.packedGroup 6 0xcc42f98022803b000c00b810f011a189426580010aca039c00c80730026006c02d81448037052c8864017803200042b280e7002e001400d86ef0ace019c0518019009e277200dc08d00021594073801900d2025c134801b00e6029c0058ccf0275005e04680010aca039c00c84cb00d209a4377808f028a01c4297912880030004002c0a30255000607380050002012c01684bb0a4e009400e857b002e025c26986dd0472015402991052216141c826405583724532029c07f0eee377c87f9017093a3f8200bc039002d012e00080e700aa00b402980170026012c880405380a6007a02ac021005b006400280a313b5000600c800500620004016802119c500b6046800300ea132c312806f021d000600280e70196023400180190976043c31284cd0996071c02a80130832443480e8f5b20fe022c06b81a70eee01b46ef8000800b039c0018019000a00b403b808d0022071c26984cd082e0452008c03100321ef4008407780ce0012039c46d253a333c0e24067803200b407380a3013a13a4008402d81ce00b4009910100a7028c06189fa8097105c196805301ce000c293839f024a044c05180c304ce098c072808304da113414f895c805b039c001868b1d5e189408780cb002f04fc047400581ce001400b801d8102007c00e80670071005e00280e70032009400b80750022006c198816d0a15005e0468019099601a43778010800b1bf40108c4701ce12ec17e8b99002e0014016804b02ee05e40bd8d750a7a01ec885907d22121f0c39581cd01a600fc08f856a8097413482792e10a7a135c26c873f233a2fa2016c0191d760042002c021014e025c0b881130009008600192c0802f0064377852d05fa35d432586910f861cac04c80d28007000c01883d119f100260a080f6800b159c00440038cfa04240518003008a02f4001826104ca19fc0518045054a151412c8019019e02740858109003a142c02580b5016e045c198801702ae17c403b80230042001495882810515008633f867d0162115c066826e800b042c05180030a16005c2a2804b02ae0cb433e83ba8007008408480050006028c039810b02820032010c0050006028c039810b0212041c3ac802d02820082016c1090cfa124c44180b1003203fc94e810b07d6004c221802d0592002c081805e800b033c051810b021201ac04a849306fa02bc0028149220101ce05180728007042c00192408103032c134801a80eb028c06d806780aa023426686250196048202ac16900aa106407580c10126029c0df80de80ab00e401883d307a2032c8b28169006201540808627024e03cc00c832d00ea12fc0b480c102b604bc37f814f049a0d9c01140558242053201cc05507d2059c1968169027a09d4049806b0072014c040405580ea059c033806b00a60cb402a8169013600e4043409b80ce05a4049c01901b6035409b40678126059c2638169011a03cc2218013024e0304033805f0e92042c02e80a112b9024e19684c702d202341dd4075813e01d203bc0f923bd01d605180f9021e01ce08480da80bf4484897850720b101461b5811080770234266402b8212161a012c08d00320432011c0e70049006e87d90fd00e63d5200bc01b002e03bc015801d017e15ba00dc017065a006c0118096804b07440968145004a44c200dc01b018642e2013c0750a7d006e00d8ad1016e005c077808d0056038c0c98456804701dc37f401b802e03bc134801c802f005c0678116802f009c00d802b0046005c0648af8804f030c0578017065a009c01d83f300d6124c00f80a3026100ee01d8023004e02e201dc02b015e2b4446d801900d6110c05980b700be023407485610016008c00980f5002e006c1388027019e045c0ac88f90ab60bba00dc0a3028e006c01d806b015e0464059802702a6014446d8005019e026a028c06b015e014405f8005013501460158023002e040413981df065500ee00d80af003206ac11088da8037033c015805f002e030c01d8019011a03841fa801b0126014424940e18166017c061803b0032028c0138159011a0cb405a80e1016e03a437f809705c204ac00889dc81d3123c091403b91b6024c07480b3016a0384047832d00be009c00b818902721c9401d40a5814a050c5e2405f81e602dc0aa8019065a02cc0ae813703d6017c37f809682bb028c06d415581e603ac05f88db0125054607c810e817f030c11080be828f03e404f87588173030c0a34033806602e204dc033013502560198094814b00cc052414f80661e4a0a6c03303ed000e36f8002829300cc21c41458066102a0a1c03306fd050601983be827b00cc0c740c18066030200fc01f000500ee019803a826f117c001413380660cca097c0331bf104b60198428825700cc4bb4129806622da093c03306c5048e464800282431f8c001411d913a000a08cc0331821045e0199276822b45fc001411180663a7a087c66f0005042e336800282131a5400141078cd2000a080c657000503e6329800281cf00cc1c640e180660e2a06fc03303dd0376019899e818b03144e240db806607ca00dc08d00d2006c04b40898066268a036c06d0d7e0222064c27104f606ca05dc0c7016e032423680ba81b3171c009806a81ab00cc0c781bf00bd03462618002819f0cdc00140cb8bc2000a061c5dd000502fe0d580c2817b))) (q (q (ReplayFast.packedGroup 4 0x160518019065a0014009808d05fe13343778f99011a002c00280130022132c03580d90046017a005c011084e002c0018011021e189c080803107a200042cd805115f1002e009808d099a00c400281030b3623e2002c011001a002c002842507a600d42134005801a002c02080130036001426580238886016486040058026004426880050411006e008806a801b004400680bb00d60044213400d8002006400d836b06621584006802307a2028c4ae402380221254035400d8002005c008803101fe028c019800c8037010400180010ce6017200bc013011a132c26680750071004e008800302290046051808d01860004001807912b900160f380588003033c0518001000a159406d4005802e004400b83d10146037400080050032159437780970026028c0898993065a03b4394872b228e1d3c3b381290739004e00b80190062028c4de4005802e000407380050196004a002c005011a000400c81450a5e01a4053800b019a028c0428096802300c40524005802e00040738005011a159400c84bb0ace442c83e801d1eb2035c009841709a643dc0e38037002201b2009c567011a000c087801b0c4a004c265401d811a000c20e841924f2043a00bc0010aca000c00c808d002e043c31280f9099a071c00e806b02d6096495f80b5016e) (ReplayFast.packedGroup 3 0x7c082804d00ae2be2004c017000a00640518001065a149c023802a8003005c00280210022004c75780a3015a0fec248852707a2006400f82ff00060e7c0158001065a03c409880430052060c57c400580260014004816b007500260058009000a0054132800c802b004c09f80ef015a0e8c24a400d800a002413080450002000c00680a90b6e01e2006c017001a421c00b860920d9003600b80112119002e0048005002e004c0088001069a12ec05b80c70146012403e850b257e01142d78015005e394c03188f90e4a124c01380911fda416c07e90928013023400984cd000a0044132816b003a0f4400b84bf0011)) (q (ReplayFast.packedGroup 2 0xfc07d821d001e1c0c129824e8003028c4af800300020424062400192be000c044832d000227544f989c5026a036c8ee81331fa202ac1bd806480070cb44a680cf0006001c08d89ff01ba25fc831819d13de04744ee400381a20006001801102a2002400b80050042004c75780a3015a0064000832d0022) (q (ReplayFast.packedGroup 1 0x171c00280cf0146001c06e8149000500260028d80800700f40018e70800b030c000400386ee179c21e891700c207f43e187c50e561cc439b91a91d02) (ReplayFast.packedGroup 0 0x19680050002027c00180a313f1000e0008005019e028c4bf80090bce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29023 : (runProg 6 (evenMask 217) (s29023,get4 s29023 0) p29023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h35 h46 h54 h56 h64 h78 h84 h92 h99 h108 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s29023 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4056 u22 22) u78 78),(R Z7184 u108 108),(R u1 Z5 1)⟩,⟨(R u1 Z821 1),(R (R (R Z4894 u12 12) u53 53) u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1830,Z5513,Z1830,Z1830⟩,⟨(R u56 Z2888 56),(R (R Z6206 u35 35) u99 99),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4367 u127 127),(R (R Z7461 u35 35) u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5010 u38 38) u78 78),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u56 Z2049 56),(R Z5616 u127 127),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3205 126),Z6428,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4624,(R (R Z7780 u35 35) u99 99),(R u65 Z415 65)⟩,⟨(R (R Z1309 u28 28) u30 30),(R (R (R Z5308 u22 22) u53 53) u117 117),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R Z2266 u12 12),(R (R Z5746 u38 38) u127 127),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3472,(R Z6674 u108 108),Z3472,Z3472⟩⟩,⟨⟨Z625,(R Z4808 u12 12),Z625,Z625⟩,⟨Z1574,(R Z5406 u50 50),Z1574,Z1574⟩,⟨Z2500,(R (R (R (R Z5859 u50 50) u53 53) u117 117) u127 127),Z2500,Z2500⟩,⟨Z3739,(R Z6913 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4108 u53 53) u78 78) u117 117),(R Z7268 u108 108),(R u65 Z28 65)⟩,⟨(R u84 Z894 84),(R Z4944 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R (R Z5538 u38 38) u53 53) u117 117),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u121 Z2954 121),(R (R Z6268 u35 35) u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z295 u78 78),Z4430,Z7521,(R Z295 u78 78)⟩,⟨(R Z1126 u118 118),(R (R (R Z5038 u53 53) u78 78) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2086 57),(R (R Z5648 u53 53) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3320,Z6486,Z3320,Z3320⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z4680 u50 50) u53 53) u117 117),(R (R Z7821 u35 35) u99 99),(R Z464 u12 12)⟩,⟨Z1367,Z5330,Z1367,Z1367⟩,⟨(R u126 Z2377 126),(R Z5774 u50 50),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3546,(R Z6727 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4833 u12 12),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5429,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2589,Z5986,Z2589,Z2589⟩,⟨Z3830,(R (R Z7002 u35 35) u99 99),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4254,Z7334,(R u1 Z44 1)⟩,⟨(R u84 Z947 84),(R Z4966 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1923 u117 117),Z5564,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3019 57),Z6332,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4486,(R (R Z7615 u35 35) u99 99),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),(R Z5214 u22 22),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5686 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3372,(R (R Z6576 u35 35) u99 99),Z3372,Z3372⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4737 u12 12) u78 78),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u92 Z1436 92),(R Z5351 u127 127),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨Z2417,(R (R (R Z5803 u50 50) u53 53) u117 117),Z2417,Z2417⟩,⟨Z3595,(R Z6802 u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4853 u12 12) u38 38) u50 50),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R (R Z5458 u38 38) u50 50),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2663 u99 99),Z6044,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3881,(R (R Z7061 u35 35) u99 99),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4311 u127 127),(R Z7407 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R (R Z4987 u53 53) u78 78) u117 117),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u7 Z1986 7),Z5590,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z6376 u35 35) u99 99),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4560,(R Z7708 u108 108),(R u7 Z344 7)⟩,⟨(R Z1232 u120 120),(R (R Z5266 u22 22) u38 38),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2238 u108 108),(R (R Z5716 u38 38) u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3425,(R (R Z6632 u35 35) u99 99),Z3425,Z3425⟩⟩,⟨⟨Z577,(R Z4785 u12 12),Z577,Z577⟩,⟨Z1496,Z5375,Z1496,Z1496⟩,⟨(R Z2452 u127 127),(R Z5831 u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3656,(R Z6859 u108 108),Z3656,Z3656⟩⟩,⟨⟨Z782,(R (R (R Z4872 u12 12) u53 53) u117 117),Z782,Z782⟩,⟨Z1751,(R Z5487 u127 127),Z1751,Z1751⟩,⟨(R u84 Z2712 84),Z6118,(R u84 Z2712 84),(R u84 Z2712 84)⟩,⟨(R Z3992 u12 12),(R (R Z7138 u35 35) u99 99),(R Z3992 u12 12),(R Z3992 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4063 u78 78),(R Z7198 u108 108),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R (R (R (R Z4900 u12 12) u53 53) u117 117) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1834,(R (R Z5517 u53 53) u117 117),Z1834,Z1834⟩,⟨(R u56 Z2897 56),(R Z6218 u108 108),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4376,(R (R (R Z7470 u35 35) u99 99) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R (R Z5015 u50 50) u78 78),Z1103,Z1103⟩,⟨Z2061,(R Z5626 u50 50),Z2061,Z2061⟩,⟨Z3228,(R Z6436 u108 108),Z3228,Z3228⟩⟩,⟨⟨(R u65 Z424 65),(R Z4646 u127 127),Z7788,(R u65 Z424 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5315,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5755 u50 50),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3495,Z6688,Z3495,Z3495⟩⟩,⟨⟨(R Z646 u78 78),(R Z4814 u12 12),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1591,(R (R (R Z5414 u53 53) u117 117) u127 127),Z1591,Z1591⟩,⟨Z2504,(R (R (R Z5871 u53 53) u117 117) u127 127),Z2504,Z2504⟩,⟨Z3756,(R Z6928 u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4119 u78 78) u127 127),(R (R Z7275 u35 35) u99 99),(R u65 Z32 65)⟩,⟨(R u84 Z903 84),(R Z4950 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1870 u108 108),Z5544,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u121 Z2958 121),Z6292,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4441,(R (R (R Z7548 u35 35) u99 99) u108 108),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R (R Z5045 u50 50) u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2112 121),(R Z5661 u38 38),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3326,Z6504,Z3326,Z3326⟩⟩,⟨⟨Z480,(R (R Z4695 u53 53) u117 117),(R (R (R Z7827 u35 35) u99 99) u108 108),Z480⟩,⟨(R u92 Z1375 92),(R (R Z5336 u53 53) u117 117),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u126 Z2388 126),(R (R Z5779 u53 53) u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3563,(R (R Z6741 u35 35) u99 99),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4838 u12 12) u38 38),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,Z5434,Z1640,Z1640⟩,⟨(R Z2608 u118 118),(R (R Z6002 u35 35) u99 99),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3854,(R (R Z7016 u35 35) u99 99),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4278,Z7362,(R u65 Z64 65)⟩,⟨Z958,(R Z4971 u78 78),Z958,Z958⟩,⟨Z1957,Z5570,Z1957,Z1957⟩,⟨(R u57 Z3029 57),Z6342,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4506,Z7632,(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R (R Z5224 u22 22) u38 38),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2180,(R Z5692 u127 127),Z2180,Z2180⟩,⟨Z3378,(R Z6588 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z526,(R (R Z4743 u12 12) u78 78),Z526,Z526⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5356,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2426,Z5809,Z2426,Z2426⟩,⟨Z3610,Z6818,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4858 u12 12) u38 38) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,Z5466,Z1712,Z1712⟩,⟨(R u56 Z2671 56),Z6058,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3886,Z7073,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z141,(R Z4326 u38 38),(R (R Z7427 u35 35) u99 99),Z141⟩,⟨(R u92 (R u84 Z1016 84) 92),(R Z4993 u78 78),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u7 Z1997 7),Z5596,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u92 Z3104 92),Z6394,(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨(R u71 Z364 71),Z4582,(R (R Z7716 u35 35) u99 99),(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5273 u22 22) u53 53) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2243,(R (R (R Z5728 u38 38) u53 53) u117 117),Z2243,Z2243⟩,⟨Z3443,(R (R (R Z6640 u35 35) u99 99) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u92 Z584 92),(R Z4792 u12 12),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u126 Z1530 126),(R Z5384 u50 50),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2461,(R Z5838 u50 50),Z2461,Z2461⟩,⟨Z3691,(R (R Z6866 u35 35) u99 99),Z3691,Z3691⟩⟩,⟨⟨Z794,(R (R (R Z4879 u12 12) u53 53) u117 117),Z794,Z794⟩,⟨Z1755,(R Z5493 u127 127),Z1755,Z1755⟩,⟨(R u56 Z2833 56),(R (R Z6142 u35 35) u99 99),(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨(R Z4010 u12 12),(R (R Z7145 u35 35) u99 99),(R Z4010 u12 12),(R Z4010 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4086 u78 78),(R Z7223 u108 108),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R (R (R (R Z4933 u22 22) u53 53) u78 78) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1838,Z5524,Z1838,Z1838⟩,⟨(R u57 Z2946 57),Z6234,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z247,Z4390,(R Z7479 u108 108),Z247⟩,⟨Z1108,(R Z5022 u78 78),Z1108,Z1108⟩,⟨Z2074,(R Z5632 u50 50),Z2074,Z2074⟩,⟨(R (R Z3234 u61 61) u64 64),Z6450,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z436,(R Z4651 u50 50),Z7796,Z436⟩,⟨Z1339,Z5320,Z1339,Z1339⟩,⟨(R Z2321 u61 61),(R Z5762 u50 50),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3503,(R Z6696 u108 108),Z3503,Z3503⟩⟩,⟨⟨Z651,(R Z4819 u12 12),Z651,Z651⟩,⟨(R Z1603 u127 127),(R Z5420 u38 38),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2521 57),Z5966,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3762,(R Z6942 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4196 u22 22),(R Z7288 u108 108),(R u1 Z36 1)⟩,⟨Z915,(R Z4954 u78 78),Z915,Z915⟩,⟨(R (R Z1895 u38 38) u53 53),(R Z5550 u127 127),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u121 Z2962 121),Z6304,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4446 u50 50),(R (R Z7581 u35 35) u99 99),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5052 u53 53) u78 78) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2121 121),(R (R Z5668 u53 53) u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3339,Z6514,Z3339,Z3339⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4715 u53 53) u117 117),(R (R Z7831 u35 35) u99 99),(R Z487 u78 78)⟩,⟨(R u92 Z1426 92),(R Z5341 u38 38),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2403,(R Z5788 u127 127),Z2403,Z2403⟩,⟨Z3570,Z6770,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z720 7),(R Z4842 u12 12),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u92 Z1649 92),Z5438,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2613,Z6012,Z2613,Z2613⟩,⟨Z3861,(R (R Z7020 u35 35) u99 99),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4294,(R (R Z7370 u35 35) u99 99),(R u65 Z68 65)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z4977 u78 78),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1968,(R (R Z5576 u50 50) u127 127),Z1968,Z1968⟩,⟨(R u57 Z3033 57),Z6354,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4527 u38 38),(R (R Z7667 u35 35) u99 99),(R u7 Z336 7)⟩,⟨Z1177,(R (R (R Z5243 u22 22) u53 53) u117 117),Z1177,Z1177⟩,⟨Z2187,(R (R Z5697 u50 50) u127 127),Z2187,Z2187⟩,⟨Z3386,Z6598,Z3386,Z3386⟩⟩,⟨⟨Z540,(R (R (R (R Z4747 u12 12) u53 53) u78 78) u117 117),Z540,Z540⟩,⟨(R (R Z1469 u30 30) u61 61),Z5361,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2432,Z5818,Z2432,Z2432⟩,⟨Z3616,(R Z6835 u108 108),Z3616,Z3616⟩⟩,⟨⟨Z761,(R (R Z4862 u12 12) u50 50),Z761,Z761⟩,⟨Z1739,(R Z5472 u127 127),Z1739,Z1739⟩,⟨Z2694,(R (R Z6076 u35 35) u99 99),Z2694,Z2694⟩,⟨Z3947,Z7080,Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4340,(R Z7440 u108 108),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R (R Z4998 u53 53) u78 78) u117 117),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u71 Z2018 71),(R (R (R Z5604 u38 38) u53 53) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6404,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4594,(R Z7729 u108 108),(R u71 Z368 71)⟩,⟨(R u121 Z1274 121),(R Z5290 u22 22),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2248,(R (R (R Z5734 u38 38) u53 53) u117 117),Z2248,Z2248⟩,⟨Z3451,(R (R Z6650 u35 35) u99 99),Z3451,Z3451⟩⟩,⟨⟨Z599,(R Z4797 u12 12),Z599,Z599⟩,⟨Z1553,(R (R Z5393 u53 53) u117 117),Z1553,Z1553⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5843 u53 53) u117 117),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3713,Z6875,Z3713,Z3713⟩⟩,⟨⟨(R Z806 u78 78),(R Z4884 u12 12),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1759,(R Z5502 u127 127),Z1759,Z1759⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6164,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨(R (R Z4026 u12 12) u50 50),(R (R Z7155 u35 35) u99 99),(R (R Z4026 u12 12) u50 50),(R (R Z4026 u12 12) u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4093 u78 78),(R Z7261 u108 108),(R u65 Z23 65)⟩,⟨Z864,(R Z4939 u78 78),Z864,Z864⟩,⟨Z1857,(R Z5531 u127 127),Z1857,Z1857⟩,⟨(R u121 Z2950 121),Z6248,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4408 u53 53) u117 117),(R Z7485 u108 108),(R (R Z272 u22 22) u38 38)⟩,⟨Z1116,(R (R Z5030 u50 50) u78 78),Z1116,Z1116⟩,⟨(R Z2080 u120 120),(R (R (R Z5639 u50 50) u53 53) u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6472,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z458,(R Z4670 u127 127),(R (R Z7801 u35 35) u99 99),Z458⟩,⟨Z1361,(R Z5326 u127 127),Z1361,Z1361⟩,⟨Z2342,(R Z5768 u50 50),Z2342,Z2342⟩,⟨Z3521,Z6708,Z3521,Z3521⟩⟩,⟨⟨Z663,(R (R Z4827 u12 12) u38 38),Z663,Z663⟩,⟨Z1614,Z5424,Z1614,Z1614⟩,⟨(R u121 Z2542 121),Z5974,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3789,(R (R Z6975 u35 35) u99 99),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4239 u22 22) u53 53) u117 117),(R (R Z7313 u35 35) u99 99),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),(R (R Z4960 u50 50) u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1919,Z5559,Z1919,Z1919⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6320,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4466 u127 127),(R (R Z7605 u35 35) u99 99),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),(R Z5200 u22 22),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),(R Z5674 u50 50),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3353,Z6526,Z3353,Z3353⟩⟩,⟨⟨(R Z491 u78 78),(R Z4730 u127 127),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u92 Z1430 92),(R Z5346 u50 50),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2409,(R Z5795 u127 127),Z2409,Z2409⟩,⟨Z3579,(R (R Z6786 u35 35) u99 99),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4848 u12 12) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1669 1),Z5444,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2643,Z6028,Z2643,Z2643⟩,⟨Z3866,(R (R Z7046 u35 35) u99 99),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4300 u53 53) u117 117),(R (R Z7381 u35 35) u99 99),Z87⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z4981 u78 78),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R Z1975 u118 118),(R (R (R Z5583 u53 53) u117 117) u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3058 121),Z6366,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4546 u38 38),(R (R Z7672 u35 35) u99 99),(R u7 Z340 7)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5256 u22 22),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2196,(R (R (R Z5704 u53 53) u117 117) u127 127),Z2196,Z2196⟩,⟨Z3413,(R Z6614 u108 108),Z3413,Z3413⟩⟩,⟨⟨Z545,(R (R Z4776 u12 12) u22 22),Z545,Z545⟩,⟨Z1476,(R (R (R Z5369 u38 38) u53 53) u117 117),Z1476,Z1476⟩,⟨(R Z2448 u127 127),(R (R (R Z5824 u50 50) u53 53) u117 117),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3632,Z6853,Z3632,Z3632⟩⟩,⟨⟨Z778,(R (R Z4867 u12 12) u127 127),Z778,Z778⟩,⟨Z1744,Z5481,Z1744,Z1744⟩,⟨(R u84 Z2702 84),Z6094,(R u84 Z2702 84),(R u84 Z2702 84)⟩,⟨(R (R Z3976 u12 12) u78 78),(R Z7114 u108 108),(R (R Z3976 u12 12) u78 78),(R (R Z3976 u12 12) u78 78)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4355 u53 53) u117 117),Z7456,(R u84 Z186 84)⟩,⟨Z1051,(R (R Z5004 u38 38) u78 78),Z1051,Z1051⟩,⟨Z2035,Z5610,Z2035,Z2035⟩,⟨(R u126 Z3199 126),Z6416,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z387,Z4614,(R (R Z7776 u35 35) u99 99),Z387⟩,⟨(R u121 Z1280 121),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2256,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),Z2256,Z2256⟩,⟨Z3458,Z6664,Z3458,Z3458⟩⟩,⟨⟨Z615,(R Z4801 u12 12),Z615,Z615⟩,⟨Z1562,(R (R Z5399 u53 53) u117 117),Z1562,Z1562⟩,⟨Z2488,(R (R (R Z5853 u50 50) u53 53) u117 117),Z2488,Z2488⟩,⟨Z3732,Z6892,Z3732,Z3732⟩⟩,⟨⟨(R Z810 u78 78),(R (R Z4889 u12 12) u50 50),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1763,Z5509,Z1763,Z1763⟩,⟨(R u56 (R u54 Z2881 54) 56),Z6188,(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,⟨(R (R Z4046 u12 12) u127 127),(R Z7168 u108 108),(R (R Z4046 u12 12) u127 127),(R (R Z4046 u12 12) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4058 u78 78),Z7185,(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R Z4896 u12 12),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,Z5514,Z1831,Z1831⟩,⟨(R u56 (R u54 Z2890 54) 56),(R (R Z6208 u35 35) u99 99),(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4368 u127 127),(R Z7464 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1073 u117 117),(R (R (R Z5011 u38 38) u78 78) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z2052 u38 38),(R (R Z5621 u53 53) u117 117),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z3206 126),Z6430,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4628 u50 50),(R (R Z7781 u35 35) u99 99),(R u65 Z418 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R (R Z5309 u22 22) u53 53) u117 117) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2295,(R (R (R Z5748 u38 38) u53 53) u117 117),Z2295,Z2295⟩,⟨Z3488,Z6680,Z3488,Z3488⟩⟩,⟨⟨Z637,(R (R (R Z4809 u12 12) u53 53) u117 117),Z637,Z637⟩,⟨Z1578,(R (R Z5407 u50 50) u127 127),Z1578,Z1578⟩,⟨(R Z2501 u108 108),(R (R Z5862 u50 50) u127 127),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3741,Z6923,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4114 u78 78),(R (R Z7272 u35 35) u99 99),(R u65 Z29 65)⟩,⟨Z897,(R Z4945 u78 78),Z897,Z897⟩,⟨(R Z1867 u99 99),(R Z5540 u38 38),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u121 Z2955 121),(R Z6280 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z297 u78 78),Z4432,(R Z7535 u108 108),(R Z297 u78 78)⟩,⟨(R Z1127 u118 118),(R (R Z5041 u78 78) u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2089 57),(R (R (R Z5649 u53 53) u117 117) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3322,Z6488,Z3322,Z3322⟩⟩,⟨⟨Z469,(R Z4686 u50 50),(R (R (R Z7823 u35 35) u99 99) u108 108),Z469⟩,⟨(R u92 Z1370 92),Z5332,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u126 Z2380 126),(R (R (R Z5775 u50 50) u53 53) u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3547,Z6732,Z3547,Z3547⟩⟩,⟨⟨Z705,(R (R (R Z4834 u12 12) u53 53) u117 117),Z705,Z705⟩,⟨(R u92 Z1633 92),(R Z5430 u127 127),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2590,Z5988,Z2590,Z2590⟩,⟨Z3833,Z7003,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4256,(R (R Z7336 u35 35) u99 99),(R u1 Z45 1)⟩,⟨(R u84 Z948 84),(R Z4967 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1951,(R Z5565 u127 127),Z1951,Z1951⟩,⟨(R u57 Z3020 57),(R Z6334 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4498 u53 53) u117 117),(R (R Z7616 u35 35) u99 99),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R (R Z5216 u22 22) u50 50),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5687 u50 50),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3373,Z6580,Z3373,Z3373⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4738 u12 12) u78 78),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5353,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2418,(R Z5805 u50 50),Z2418,Z2418⟩,⟨Z3596,Z6806,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4854 u12 12) u38 38),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R (R (R Z5460 u38 38) u53 53) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u99 99),Z6048,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3882,(R Z7064 u108 108),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4318,(R (R Z7416 u35 35) u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z4989 u78 78),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u7 Z1987 7),Z5591,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6382,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4562,(R (R Z7713 u35 35) u99 99),(R u71 Z361 71)⟩,⟨Z1235,(R (R (R Z5267 u22 22) u38 38) u127 127),Z1235,Z1235⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z5718 u38 38),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3427,(R (R Z6634 u35 35) u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u92 Z578 92),(R Z4786 u12 12),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨Z1497,(R (R Z5378 u53 53) u117 117),Z1497,Z1497⟩,⟨(R Z2453 u127 127),(R (R Z5833 u53 53) u117 117),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3663,(R (R Z6863 u35 35) u99 99),Z3663,Z3663⟩⟩,⟨⟨(R Z783 u12 12),(R Z4874 u12 12),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1752,(R Z5488 u50 50),Z1752,Z1752⟩,⟨(R Z2713 u120 120),Z6120,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨(R Z3998 u12 12),Z7139,(R Z3998 u12 12),(R Z3998 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4064 u78 78),(R (R Z7208 u35 35) u99 99),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R (R Z4923 u22 22) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1835,Z5519,Z1835,Z1835⟩,⟨(R (R u56 Z2903 56) u64 64),Z6224,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4380 u38 38),(R (R Z7471 u35 35) u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1104,(R (R (R Z5017 u53 53) u78 78) u117 117),Z1104,Z1104⟩,⟨Z2067,(R (R Z5628 u53 53) u117 117),Z2067,Z2067⟩,⟨Z3231,Z6440,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z427 65),(R Z4647 u127 127),(R Z7791 u108 108),(R u65 Z427 65)⟩,⟨Z1322,(R Z5316 u38 38),Z1322,Z1322⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5757 u53 53) u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3498,(R Z6690 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4815 u12 12) u38 38),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1600,(R Z5417 u127 127),Z1600,Z1600⟩,⟨(R Z2505 u108 108),Z5954,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3757,Z6937,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4120 u78 78) u127 127),(R (R Z7276 u35 35) u99 99),(R u65 Z33 65)⟩,⟨(R u84 Z906 84),(R (R Z4951 u78 78) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1871,(R Z5545 u50 50),Z1871,Z1871⟩,⟨(R u121 Z2959 121),Z6294,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4442,(R (R Z7550 u35 35) u99 99),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5046 u50 50) u78 78) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),Z5663,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3333,(R (R Z6506 u35 35) u99 99),Z3333,Z3333⟩⟩,⟨⟨Z481,(R (R Z4696 u53 53) u117 117),(R (R (R Z7828 u35 35) u99 99) u108 108),Z481⟩,⟨Z1393,Z5338,Z1393,Z1393⟩,⟨(R u126 Z2391 126),(R Z5782 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3564,(R Z6744 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z714 7),(R Z4839 u12 12),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u92 Z1643 92),Z5435,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2610,(R (R Z6004 u35 35) u99 99),Z2610,Z2610⟩,⟨Z3858,(R (R Z7017 u35 35) u99 99),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4286,Z7364,(R u65 Z65 65)⟩,⟨Z961,(R Z4972 u78 78),Z961,Z961⟩,⟨Z1961,(R Z5571 u127 127),Z1961,Z1961⟩,⟨(R u57 Z3030 57),Z6348,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4510 u127 127),(R (R Z7636 u35 35) u99 99),(R u71 Z333 71)⟩,⟨(R u71 Z1172 71),(R Z5227 u22 22),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2183 u108 108),(R Z5693 u50 50),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3382,Z6592,Z3382,Z3382⟩⟩,⟨⟨Z529,(R (R Z4744 u12 12) u78 78),Z529,Z529⟩,⟨(R u92 Z1443 92),(R Z5357 u50 50),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2428,(R (R Z5812 u53 53) u117 117),Z2428,Z2428⟩,⟨Z3613,(R (R Z6822 u35 35) u99 99),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z751 71),(R Z4859 u12 12),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1714,(R Z5467 u50 50),Z1714,Z1714⟩,⟨(R u56 Z2672 56),Z6060,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3922,(R (R Z7075 u35 35) u99 99),Z3922,Z3922⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4330,(R Z7430 u108 108),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1019 84),(R Z4994 u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u71 Z2007 71),(R Z5598 u38 38),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u92 Z3106 92),Z6398,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4586 u127 127),(R (R Z7717 u35 35) u99 99),(R u71 Z365 71)⟩,⟨(R u121 Z1265 121),(R Z5275 u22 22),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2244,(R Z5730 u38 38),Z2244,Z2244⟩,⟨Z3445,(R (R Z6642 u35 35) u99 99),Z3445,Z3445⟩⟩,⟨⟨(R u92 Z586 92),(R (R Z4793 u12 12) u50 50),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u126 Z1535 126),(R (R Z5386 u53 53) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2463,(R (R (R Z5839 u50 50) u53 53) u117 117),Z2463,Z2463⟩,⟨Z3707,(R (R Z6867 u35 35) u99 99),Z3707,Z3707⟩⟩,⟨⟨Z802,(R Z4881 u12 12),Z802,Z802⟩,⟨Z1756,(R Z5494 u50 50),Z1756,Z1756⟩,⟨(R u56 Z2834 56),Z6150,(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨(R Z4014 u12 12),(R Z7148 u108 108),(R Z4014 u12 12),(R Z4014 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4089 u78 78),(R (R Z7241 u35 35) u99 99),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R (R Z4935 u22 22) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1839 u35 35),Z5525,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u57 Z2947 57),Z6236,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z268 u22 22),Z4394,Z7481,(R Z268 u22 22)⟩,⟨Z1110,(R (R Z5023 u50 50) u78 78),Z1110,Z1110⟩,⟨(R Z2077 u120 120),Z5633,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6452,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4658 u53 53) u117 117),(R (R Z7798 u35 35) u99 99),Z440⟩,⟨Z1341,(R Z5321 u50 50),Z1341,Z1341⟩,⟨Z2332,(R (R Z5764 u53 53) u117 117),Z2332,Z2332⟩,⟨Z3505,(R Z6698 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z653,(R (R (R Z4822 u12 12) u53 53) u117 117),Z653,Z653⟩,⟨(R Z1604 u127 127),Z5421,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2522 57),Z5968,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3763,(R Z6955 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4214 u22 22),Z7298,(R u1 Z37 1)⟩,⟨Z917,(R Z4956 u78 78),Z917,Z917⟩,⟨Z1898,Z5551,Z1898,Z1898⟩,⟨(R u121 Z2963 121),Z6306,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4455 u53 53) u117 117),(R Z7584 u108 108),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),(R (R (R (R Z5053 u53 53) u78 78) u117 117) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2123 121),Z5670,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3341,Z6516,Z3341,Z3341⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4716 u53 53) u117 117),(R Z7845 u108 108),(R Z488 u78 78)⟩,⟨(R u92 Z1427 92),Z5342,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2404,(R Z5790 u50 50),Z2404,Z2404⟩,⟨Z3572,(R (R Z6772 u35 35) u99 99),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4843 u12 12) u50 50),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u92 Z1651 92),(R (R Z5439 u53 53) u117 117),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨Z2620,Z6020,Z2620,Z2620⟩,⟨Z3862,(R Z7027 u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4297 u53 53) u117 117),(R (R Z7377 u35 35) u99 99),(R u65 Z69 65)⟩,⟨(R u84 Z1000 84),(R (R Z4978 u78 78) u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1971 u118 118),(R (R Z5577 u53 53) u117 117),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z3046 121),Z6356,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4530 u38 38) u50 50),(R (R Z7668 u35 35) u99 99),(R u7 Z337 7)⟩,⟨Z1182,(R Z5245 u22 22),Z1182,Z1182⟩,⟨(R Z2188 u108 108),(R (R Z5698 u53 53) u117 117),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3388,Z6600,Z3388,Z3388⟩⟩,⟨⟨Z541,(R (R Z4749 u12 12) u78 78),Z541,Z541⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5362 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2434,(R (R Z5819 u53 53) u117 117),Z2434,Z2434⟩,⟨Z3618,Z6838,Z3618,Z3618⟩⟩,⟨⟨Z768,(R Z4863 u12 12),Z768,Z768⟩,⟨Z1740,(R Z5475 u50 50),Z1740,Z1740⟩,⟨Z2695,Z6080,Z2695,Z2695⟩,⟨Z3967,(R Z7091 u108 108),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4342,Z7442,(R (R Z166 u12 12) u20 20)⟩,⟨(R (R Z1047 u22 22) u53 53),(R Z5000 u78 78),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u71 Z2019 71),(R Z5606 u38 38),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6406,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4595,(R (R Z7769 u35 35) u99 99),(R u71 Z369 71)⟩,⟨(R u121 Z1276 121),(R (R Z5291 u22 22) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2250,(R Z5736 u38 38),Z2250,Z2250⟩,⟨Z3452,(R (R Z6652 u35 35) u99 99),Z3452,Z3452⟩⟩,⟨⟨Z603,(R (R Z4798 u12 12) u127 127),Z603,Z603⟩,⟨Z1554,Z5395,Z1554,Z1554⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z5848 u53 53) u117 117),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3715,Z6876,Z3715,Z3715⟩⟩,⟨⟨(R Z807 u78 78),(R (R (R Z4885 u12 12) u53 53) u117 117),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1760,(R (R Z5504 u53 53) u117 117),Z1760,Z1760⟩,⟨(R (R Z2876 u120 120) u127 127),Z6166,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨(R (R (R Z4034 u12 12) u53 53) u117 117),(R (R Z7156 u35 35) u99 99),(R (R (R Z4034 u12 12) u53 53) u117 117),(R (R (R Z4034 u12 12) u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4094 u78 78),Z7262,(R u65 Z25 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z4940 u78 78),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1860,(R Z5532 u38 38),Z1860,Z1860⟩,⟨(R u121 Z2951 121),Z6252,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z289,Z4414,Z7488,Z289⟩,⟨Z1119,(R (R (R Z5032 u53 53) u78 78) u117 117),Z1119,Z1119⟩,⟨(R Z2081 u120 120),(R Z5641 u50 50),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3317,Z6476,Z3317,Z3317⟩⟩,⟨⟨Z459,(R Z4671 u127 127),(R (R Z7802 u35 35) u99 99),Z459⟩,⟨(R Z1363 u28 28),Z5327,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2344,(R (R Z5770 u53 53) u117 117),Z2344,Z2344⟩,⟨Z3522,Z6710,Z3522,Z3522⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4828 u12 12),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5425 u50 50),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z5976,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3823,(R Z6978 u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4240 u22 22) u53 53) u117 117),(R Z7316 u108 108),(R u1 Z41 1)⟩,⟨(R Z941 u20 20),(R (R (R Z4962 u53 53) u78 78) u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1920 u117 117),(R Z5560 u50 50),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6322 u35 35) u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4467 u127 127),(R (R Z7612 u35 35) u99 99),(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),(R (R Z5202 u22 22) u50 50),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,(R (R Z5676 u53 53) u117 117),Z2136,Z2136⟩,⟨Z3355,Z6528,Z3355,Z3355⟩⟩,⟨⟨(R Z492 u78 78),(R (R (R Z4734 u12 12) u22 22) u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5347,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2412,(R Z5796 u50 50),Z2412,Z2412⟩,⟨Z3589,Z6788,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4849 u12 12) u38 38),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1678 1),Z5447,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2660 u99 99),Z6036,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3868,(R Z7049 u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z88,Z4305,Z7390,Z88⟩,⟨(R u92 (R u84 Z1005 84) 92),(R Z4983 u78 78),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R Z1976 u118 118),(R Z5586 u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z3059 121),Z6368,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4550 u38 38) u127 127),(R (R Z7698 u35 35) u99 99),(R u7 Z341 7)⟩,⟨(R u84 Z1209 84),(R (R Z5260 u22 22) u38 38),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2210 u35 35),(R (R Z5711 u38 38) u50 50),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3415,Z6620,Z3415,Z3415⟩⟩,⟨⟨Z573,(R (R Z4777 u12 12) u22 22),Z573,Z573⟩,⟨Z1481,(R Z5371 u38 38),Z1481,Z1481⟩,⟨Z2449,(R Z5826 u50 50),Z2449,Z2449⟩,⟨Z3633,Z6854,Z3633,Z3633⟩⟩,⟨⟨(R Z779 u12 12),(R Z4869 u12 12),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1746,(R Z5482 u50 50),Z1746,Z1746⟩,⟨Z2706,Z6100,Z2706,Z2706⟩,⟨(R (R Z3983 u12 12) u22 22),Z7119,(R (R Z3983 u12 12) u22 22),(R (R Z3983 u12 12) u22 22)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4356 u53 53) u117 117),(R Z7457 u108 108),(R u84 Z187 84)⟩,⟨Z1054,(R (R Z5005 u38 38) u78 78),Z1054,Z1054⟩,⟨(R u56 Z2036 56),(R Z5611 u50 50),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3200 126),Z6420,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4618 u127 127),(R (R Z7777 u35 35) u99 99),(R u1 Z389 1)⟩,⟨Z1282,(R (R Z5301 u22 22) u50 50),Z1282,Z1282⟩,⟨Z2259,(R (R Z5741 u38 38) u50 50),Z2259,Z2259⟩,⟨Z3469,Z6666,Z3469,Z3469⟩⟩,⟨⟨Z618,(R Z4803 u12 12),Z618,Z618⟩,⟨Z1563,Z5401,Z1563,Z1563⟩,⟨Z2489,(R Z5855 u50 50),Z2489,Z2489⟩,⟨Z3733,(R (R Z6894 u35 35) u99 99),Z3733,Z3733⟩⟩,⟨⟨Z811,(R (R (R (R Z4890 u12 12) u50 50) u53 53) u117 117),Z811,Z811⟩,⟨Z1764,(R Z5510 u38 38),Z1764,Z1764⟩,⟨(R u56 (R u54 Z2882 54) 56),Z6190,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,⟨(R (R Z4047 u12 12) u127 127),(R Z7169 u108 108),(R (R Z4047 u12 12) u127 127),(R (R Z4047 u12 12) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4061 u78 78),Z7191,(R u1 Z7 1)⟩,⟨(R u1 Z825 1),(R (R Z4897 u12 12) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1832,(R Z5515 u50 50),Z1832,Z1832⟩,⟨(R u56 (R u54 Z2891 54) 56),Z6212,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4370,(R (R Z7468 u35 35) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1074 u117 117),(R Z5013 u78 78),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2057,(R Z5624 u127 127),Z2057,Z2057⟩,⟨(R u126 Z3209 126),Z6432,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4635 u53 53) u117 117),(R Z7783 u108 108),(R u65 Z421 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5313,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2308,(R (R Z5752 u38 38) u127 127),Z2308,Z2308⟩,⟨Z3489,Z6682,Z3489,Z3489⟩⟩,⟨⟨Z641,(R (R Z4812 u12 12) u127 127),Z641,Z641⟩,⟨Z1580,(R (R Z5408 u53 53) u117 117),Z1580,Z1580⟩,⟨(R Z2502 u108 108),(R (R Z5864 u53 53) u117 117),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3750,(R (R Z6925 u35 35) u99 99),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4116 u78 78),(R (R Z7273 u35 35) u99 99),(R u65 Z30 65)⟩,⟨(R u84 Z901 84),(R (R Z4946 u50 50) u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z5541 u38 38) u127 127),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u121 Z2956 121),Z6284,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z298 u78 78),Z4434,Z7545,(R Z298 u78 78)⟩,⟨(R Z1128 u118 118),(R (R Z5042 u50 50) u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u57 Z2091 57),(R Z5652 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3323,Z6492,Z3323,Z3323⟩⟩,⟨⟨Z470,(R (R Z4690 u50 50) u127 127),(R (R Z7824 u35 35) u99 99),Z470⟩,⟨(R u92 Z1372 92),Z5333,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u126 Z2382 126),(R Z5777 u50 50),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3548,Z6733,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z707 7),(R Z4836 u12 12),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u92 Z1637 92),(R Z5432 u38 38),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2602,Z5996,Z2602,Z2602⟩,⟨Z3835,(R Z7005 u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4262,(R (R Z7346 u35 35) u99 99),(R u65 Z62 65)⟩,⟨(R u84 Z950 84),(R (R Z4968 u38 38) u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1952,(R Z5566 u50 50),Z1952,Z1952⟩,⟨(R u57 Z3021 57),Z6338,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4499 u53 53) u117 117),(R (R Z7617 u35 35) u99 99),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5218 u22 22) u53 53) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5689 u53 53) u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3375,Z6584,Z3375,Z3375⟩⟩,⟨⟨Z519,(R (R Z4739 u12 12) u78 78),Z519,Z519⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5354,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2423,(R (R Z5806 u50 50) u127 127),Z2423,Z2423⟩,⟨Z3608,(R (R Z6811 u35 35) u99 99),Z3608,Z3608⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z4855 u12 12) u38 38) u53 53) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R (R Z5463 u38 38) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2665 u99 99),Z6052,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3883,Z7068,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4320,Z7418,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R Z4990 u78 78) u127 127),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u7 Z1992 7),(R Z5592 u50 50),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6390,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4574 u53 53) u117 117),(R (R (R Z7714 u35 35) u99 99) u108 108),(R u71 Z362 71)⟩,⟨(R u57 Z1239 57),(R Z5269 u22 22),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R (R Z5721 u38 38) u53 53) u117 117),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3428,(R (R Z6636 u35 35) u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u92 Z580 92),(R Z4789 u12 12),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨Z1498,Z5380,Z1498,Z1498⟩,⟨Z2454,(R (R (R Z5834 u53 53) u117 117) u127 127),Z2454,Z2454⟩,⟨Z3665,(R (R Z6864 u35 35) u99 99),Z3665,Z3665⟩⟩,⟨⟨Z790,(R Z4876 u12 12),Z790,Z790⟩,⟨Z1753,(R (R Z5490 u53 53) u117 117),Z1753,Z1753⟩,⟨Z2825,Z6126,Z2825,Z2825⟩,⟨(R Z4000 u12 12),(R Z7141 u108 108),(R Z4000 u12 12),(R Z4000 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4072 u78 78),(R Z7211 u108 108),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R (R Z4929 u22 22) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1836,(R Z5520 u127 127),Z1836,Z1836⟩,⟨(R u57 Z2940 57),Z6226,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4382,(R (R Z7472 u35 35) u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R (R Z5020 u78 78) u127 127),Z1105,Z1105⟩,⟨Z2069,Z5630,Z2069,Z2069⟩,⟨(R (R Z3232 u61 61) u64 64),Z6442,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4648 u127 127),(R Z7792 u108 108),(R u65 Z428 65)⟩,⟨(R u92 Z1326 92),Z5317,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5759,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3500,(R Z6692 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R Z649 u78 78),(R Z4816 u12 12),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1601 u127 127),Z5418,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2506 u108 108),Z5956,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3759,(R (R Z6939 u35 35) u99 99),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4190 u22 22),(R (R Z7277 u35 35) u99 99),(R u65 Z34 65)⟩,⟨Z908,(R Z4952 u78 78),Z908,Z908⟩,⟨(R Z1893 u38 38),(R (R Z5547 u53 53) u117 117),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2960 121),Z6296,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4443,(R (R Z7551 u35 35) u99 99),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5047 u53 53) u78 78) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),Z5665,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3335,(R (R Z6508 u35 35) u99 99),Z3335,Z3335⟩⟩,⟨⟨Z482,Z4702,(R (R (R Z7829 u35 35) u99 99) u108 108),Z482⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5339 u127 127),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2401,(R (R Z5784 u53 53) u117 117),Z2401,Z2401⟩,⟨Z3566,(R (R Z6757 u35 35) u99 99),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z716 7),(R Z4840 u12 12),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u92 Z1644 92),Z5436,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R Z2611 u118 118),Z6008,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3859,(R (R (R Z7018 u35 35) u99 99) u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4288,(R Z7366 u108 108),(R u65 Z66 65)⟩,⟨Z969,(R (R Z4973 u50 50) u78 78),Z969,Z969⟩,⟨Z1963,(R (R (R Z5573 u50 50) u53 53) u117 117),Z1963,Z1963⟩,⟨(R u57 Z3031 57),Z6350,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z334,(R Z4518 u38 38),(R Z7639 u108 108),Z334⟩,⟨(R u71 Z1174 71),(R (R (R Z5231 u22 22) u53 53) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2185 u108 108),(R (R (R Z5694 u50 50) u53 53) u117 117),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3384,Z6594,Z3384,Z3384⟩⟩,⟨⟨Z535,(R (R (R Z4745 u12 12) u50 50) u78 78),Z535,Z535⟩,⟨Z1447,Z5358,Z1447,Z1447⟩,⟨Z2429,(R Z5816 u127 127),Z2429,Z2429⟩,⟨Z3614,(R Z6825 u108 108),Z3614,Z3614⟩⟩,⟨⟨Z754,(R Z4860 u12 12),Z754,Z754⟩,⟨(R Z1734 u38 38),(R (R Z5469 u53 53) u117 117),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2674,Z6068,Z2674,Z2674⟩,⟨Z3923,Z7077,Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4334,(R (R Z7437 u35 35) u99 99),(R Z163 u12 12)⟩,⟨Z1023,(R Z4995 u78 78),Z1023,Z1023⟩,⟨(R u71 Z2012 71),(R Z5601 u38 38),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u92 Z3115 92),Z6400,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4587 u127 127),(R Z7719 u108 108),(R u71 Z366 71)⟩,⟨(R u121 Z1270 121),(R (R Z5286 u22 22) u50 50),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2245,(R (R Z5731 u38 38) u127 127),Z2245,Z2245⟩,⟨Z3446,(R (R Z6644 u35 35) u99 99),Z3446,Z3446⟩⟩,⟨⟨(R u92 Z589 92),(R Z4794 u12 12),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u126 Z1541 126),Z5390,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2472,(R Z5841 u50 50),Z2472,Z2472⟩,⟨Z3708,(R (R Z6868 u35 35) u99 99),Z3708,Z3708⟩⟩,⟨⟨Z803,(R (R Z4882 u12 12) u127 127),Z803,Z803⟩,⟨Z1757,(R (R (R Z5495 u50 50) u53 53) u117 117),Z1757,Z1757⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6154 u108 108),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨(R Z4022 u12 12),(R (R Z7153 u35 35) u99 99),(R Z4022 u12 12),(R Z4022 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4091 u78 78),(R Z7244 u108 108),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R Z4937 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1844,(R Z5526 u50 50),Z1844,Z1844⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6240,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4398 u50 50),Z7482,(R Z269 u38 38)⟩,⟨Z1113,(R (R Z5028 u78 78) u127 127),Z1113,Z1113⟩,⟨Z2078,Z5636,Z2078,Z2078⟩,⟨(R u126 Z3302 126),Z6460,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z447,(R (R Z4659 u53 53) u117 117),(R (R (R Z7799 u35 35) u99 99) u108 108),Z447⟩,⟨Z1355,(R (R Z5323 u53 53) u117 117),Z1355,Z1355⟩,⟨Z2334,Z5766,Z2334,Z2334⟩,⟨Z3517,Z6702,Z3517,Z3517⟩⟩,⟨⟨Z654,(R Z4824 u12 12),Z654,Z654⟩,⟨(R Z1605 u127 127),Z5422,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2535 121),Z5970,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3764,(R (R Z6964 u35 35) u99 99),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4218 u22 22),(R (R Z7300 u35 35) u99 99),(R u1 Z38 1)⟩,⟨Z935,(R Z4958 u78 78),Z935,Z935⟩,⟨Z1899,(R (R Z5555 u53 53) u117 117),Z1899,Z1899⟩,⟨(R u121 Z2964 121),Z6308,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4456 u53 53) u117 117),Z7587,(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R (R Z5056 u78 78) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2125 121),(R Z5671 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3351,(R Z6518 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R Z489 u78 78),(R (R (R Z4719 u53 53) u117 117) u127 127),Z7848,(R Z489 u78 78)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5344,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2405,(R (R Z5792 u53 53) u117 117),Z2405,Z2405⟩,⟨Z3574,(R Z6775 u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4845 u12 12) u53 53) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1656,Z5441,Z1656,Z1656⟩,⟨(R Z2634 u35 35),Z6022,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3863,(R Z7032 u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4298 u53 53) u117 117),(R (R Z7378 u35 35) u99 99),(R u65 Z70 65)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z4979 u78 78),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R Z1973 u118 118),(R Z5580 u127 127),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z3047 121),Z6358,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4539 u38 38) u53 53) u117 117),(R (R (R Z7669 u35 35) u99 99) u108 108),(R u7 Z338 7)⟩,⟨(R u56 Z1191 56),(R (R Z5252 u22 22) u50 50),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2189,(R Z5701 u127 127),Z2189,Z2189⟩,⟨Z3390,(R (R Z6602 u35 35) u99 99),Z3390,Z3390⟩⟩,⟨⟨Z543,(R (R (R Z4750 u12 12) u78 78) u127 127),Z543,Z543⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5366 u38 38),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2438,Z5821,Z2438,Z2438⟩,⟨Z3619,(R (R Z6849 u35 35) u99 99),Z3619,Z3619⟩⟩,⟨⟨Z773,(R (R (R Z4864 u12 12) u53 53) u117 117),Z773,Z773⟩,⟨Z1741,(R (R Z5477 u53 53) u117 117),Z1741,Z1741⟩,⟨(R u84 Z2696 84),Z6084,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨(R Z3971 u127 127),(R (R Z7100 u35 35) u99 99),(R Z3971 u127 127),(R Z3971 u127 127)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4343,Z7443,(R u84 Z181 84)⟩,⟨(R Z1049 u53 53),(R (R Z5001 u78 78) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2023 71),(R (R Z5607 u38 38) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3195 126),Z6408,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4607 u53 53) u117 117),(R Z7772 u108 108),(R u71 Z370 71)⟩,⟨(R u121 Z1277 121),(R (R Z5292 u22 22) u50 50),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2253,(R (R Z5737 u38 38) u127 127),Z2253,Z2253⟩,⟨Z3454,Z6656,Z3454,Z3454⟩⟩,⟨⟨Z606,(R Z4799 u12 12),Z606,Z606⟩,⟨Z1557,(R Z5396 u127 127),Z1557,Z1557⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R (R Z5849 u53 53) u117 117) u127 127),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3716,(R Z6879 u108 108),Z3716,Z3716⟩⟩,⟨⟨(R Z808 u78 78),(R Z4887 u12 12),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1761,(R (R (R Z5505 u53 53) u117 117) u127 127),Z1761,Z1761⟩,⟨(R (R Z2877 u117 117) u127 127),Z6176,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R (R (R Z4036 u12 12) u53 53) u117 117),(R Z7159 u108 108),(R (R (R Z4036 u12 12) u53 53) u117 117),(R (R (R Z4036 u12 12) u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4102 u78 78),Z7263,(R u65 Z26 65)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R Z4941 u38 38) u78 78),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1863,(R Z5535 u38 38),Z1863,Z1863⟩,⟨(R u121 Z2952 121),Z6260,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z292,Z4422,(R (R Z7494 u35 35) u99 99),Z292⟩,⟨(R Z1124 u118 118),(R (R Z5035 u78 78) u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2082 u120 120),(R (R Z5642 u50 50) u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3318,(R Z6480 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z460,(R Z4674 u50 50),Z7817,Z460⟩,⟨(R Z1364 u28 28),Z5328,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2345,Z5772,Z2345,Z2345⟩,⟨Z3524,Z6716,Z3524,Z3524⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4830 u12 12),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5426,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z5980,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3828,(R (R Z6985 u35 35) u99 99),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4246 u22 22),(R (R Z7325 u35 35) u99 99),(R u1 Z42 1)⟩,⟨(R Z942 u20 20),(R Z4964 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1921 u117 117),Z5561,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6324 u35 35) u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4468 u127 127),(R (R Z7613 u35 35) u99 99),(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5204 u22 22) u53 53) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2151,Z5678,Z2151,Z2151⟩,⟨Z3357,Z6532,Z3357,Z3357⟩⟩,⟨⟨Z493,(R (R Z4735 u12 12) u78 78),Z493,Z493⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R Z5348 u53 53) u117 117),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2413,(R (R Z5798 u53 53) u117 117),Z2413,Z2413⟩,⟨Z3591,(R Z6789 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4850 u12 12) u38 38),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),(R (R Z5450 u53 53) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2661,Z6038,Z2661,Z2661⟩,⟨Z3875,Z7053,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4306,(R (R Z7404 u35 35) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1006 84),(R Z4984 u78 78),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1977,(R Z5587 u38 38),Z1977,Z1977⟩,⟨(R u121 Z3060 121),Z6370,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4554,(R Z7701 u108 108),(R u7 Z342 7)⟩,⟨(R u84 Z1219 84),(R (R (R Z5262 u22 22) u38 38) u50 50),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R (R Z5713 u38 38) u53 53) u117 117),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3422,Z6622,Z3422,Z3422⟩⟩,⟨⟨Z574,(R (R (R Z4778 u12 12) u22 22) u50 50),Z574,Z574⟩,⟨Z1487,(R (R Z5372 u38 38) u127 127),Z1487,Z1487⟩,⟨(R Z2450 u127 127),(R (R Z5827 u50 50) u127 127),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3635,Z6855,Z3635,Z3635⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4870 u12 12) u50 50),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1749,(R (R Z5484 u53 53) u117 117),Z1749,Z1749⟩,⟨(R u84 Z2707 84),Z6102,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨(R Z3986 u12 12),(R (R Z7121 u35 35) u99 99),(R Z3986 u12 12),(R Z3986 u12 12)⟩⟩⟩,⟨⟨⟨Z189,Z4362,Z7458,Z189⟩,⟨Z1060,(R (R (R Z5006 u38 38) u50 50) u78 78),Z1060,Z1060⟩,⟨(R u56 Z2038 56),(R (R Z5613 u53 53) u117 117),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3202 126),(R (R Z6422 u35 35) u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4619 u127 127),(R (R (R Z7778 u35 35) u99 99) u108 108),(R u1 Z392 1)⟩,⟨Z1288,(R (R (R Z5302 u22 22) u50 50) u127 127),Z1288,Z1288⟩,⟨Z2263,(R (R (R Z5742 u38 38) u50 50) u127 127),Z2263,Z2263⟩,⟨Z3470,Z6668,Z3470,Z3470⟩⟩,⟨⟨Z620,(R Z4805 u12 12),Z620,Z620⟩,⟨Z1564,(R Z5403 u50 50),Z1564,Z1564⟩,⟨Z2490,(R (R Z5856 u50 50) u127 127),Z2490,Z2490⟩,⟨Z3735,(R Z6897 u108 108),Z3735,Z3735⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4892 u12 12) u50 50),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,Z5511,Z1818,Z1818⟩,⟨(R u56 Z2884 56),Z6192,(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨(R (R Z4048 u12 12) u127 127),Z7179,(R (R Z4048 u12 12) u127 127),(R (R Z4048 u12 12) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4062 u78 78),(R (R Z7195 u35 35) u99 99),(R u1 Z10 1)⟩,⟨(R u1 Z830 1),(R (R (R Z4899 u12 12) u53 53) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1833,Z5516,Z1833,Z1833⟩,⟨(R u56 (R u54 Z2894 54) 56),Z6216,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4372,(R (R Z7469 u35 35) u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1075 u117 117),(R Z5014 u78 78),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2058,Z5625,Z2058,Z2058⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6434 u108 108),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4642,(R Z7787 u108 108),(R u65 Z422 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5314,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2310,Z5754,Z2310,Z2310⟩,⟨Z3491,Z6684,Z3491,Z3491⟩⟩,⟨⟨Z644,(R Z4813 u12 12),Z644,Z644⟩,⟨Z1590,(R (R Z5413 u53 53) u117 117),Z1590,Z1590⟩,⟨(R Z2503 u108 108),(R Z5868 u127 127),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3754,Z6926,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4118 u78 78) u127 127),(R (R (R Z7274 u35 35) u99 99) u108 108),(R u65 Z31 65)⟩,⟨(R u84 Z902 84),(R (R (R Z4948 u53 53) u78 78) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1869 u99 99) u108 108),Z5543,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u121 Z2957 121),Z6286,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z303 7),Z4440,(R (R Z7547 u35 35) u99 99),(R u7 Z303 7)⟩,⟨Z1129,(R (R (R (R Z5043 u50 50) u53 53) u78 78) u117 117),Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R (R (R Z5659 u38 38) u53 53) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3325,Z6500,Z3325,Z3325⟩⟩,⟨⟨Z476,(R (R Z4692 u50 50) u127 127),(R (R Z7825 u35 35) u99 99),Z476⟩,⟨(R u92 Z1373 92),(R Z5334 u50 50),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u126 Z2386 126),(R (R Z5778 u50 50) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3550,Z6739,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4837 u12 12) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u92 Z1638 92),Z5433,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R Z2607 u118 118),Z5998,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3837,Z7008,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4263,(R Z7349 u108 108),(R u65 Z63 65)⟩,⟨(R u84 Z952 84),(R Z4969 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1954,(R (R Z5568 u53 53) u117 117),Z1954,Z1954⟩,⟨(R u57 Z3022 57),Z6340,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4500 u53 53) u117 117),(R Z7628 u108 108),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),(R Z5222 u22 22),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2171,Z5691,Z2171,Z2171⟩,⟨Z3376,(R Z6586 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z523,(R (R Z4741 u12 12) u78 78),Z523,Z523⟩,⟨(R u92 Z1439 92),Z5355,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2425,(R (R Z5807 u53 53) u117 117),Z2425,Z2425⟩,⟨Z3609,(R Z6814 u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4857 u12 12) u38 38),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1706 u99 99),Z5465,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2666,Z6056,Z2666,Z2666⟩,⟨Z3885,Z7069,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4322,(R Z7419 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R Z4992 u78 78),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u7 Z1993 7),(R (R Z5594 u53 53) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6392,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4575 u53 53) u117 117),(R (R Z7715 u35 35) u99 99),(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),(R (R Z5271 u22 22) u50 50),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2241 u99 99),(R (R Z5726 u38 38) u50 50),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3441,(R (R (R Z6638 u35 35) u99 99) u108 108),Z3441,Z3441⟩⟩,⟨⟨Z583,(R Z4791 u12 12),Z583,Z583⟩,⟨Z1499,(R Z5381 u127 127),Z1499,Z1499⟩,⟨Z2459,(R Z5837 u127 127),Z2459,Z2459⟩,⟨Z3689,(R (R (R Z6865 u35 35) u99 99) u108 108),Z3689,Z3689⟩⟩,⟨⟨Z791,(R (R Z4877 u12 12) u50 50),Z791,Z791⟩,⟨Z1754,Z5492,Z1754,Z1754⟩,⟨(R u56 Z2830 56),Z6134,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨(R Z4002 u12 12),Z7142,(R Z4002 u12 12),(R Z4002 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4082 u78 78),(R (R Z7220 u35 35) u99 99),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4931 u22 22) u50 50) u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1837,Z5522,Z1837,Z1837⟩,⟨(R u57 Z2941 57),Z6232,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4386,(R Z7475 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1107,(R Z5021 u78 78),Z1107,Z1107⟩,⟨Z2071,(R Z5631 u127 127),Z2071,Z2071⟩,⟨(R (R Z3233 u61 61) u64 64),Z6448,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4650 u50 50),Z7794,(R u65 Z431 65)⟩,⟨(R u92 Z1328 92),Z5319,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5761,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3501,(R Z6694 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R Z650 u78 78),(R Z4818 u12 12),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1602 u127 127),Z5419,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2507,Z5964,Z2507,Z2507⟩,⟨Z3760,Z6941,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z35,(R Z4194 u22 22),(R Z7279 u108 108),Z35⟩,⟨Z909,(R Z4953 u78 78),Z909,Z909⟩,⟨(R (R Z1894 u38 38) u53 53),Z5549,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z2961 121),Z6300,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4444,(R Z7574 u108 108),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),(R (R Z5050 u78 78) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),(R Z5666 u50 50),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3337,Z6512,Z3337,Z3337⟩⟩,⟨⟨Z486,(R (R Z4714 u53 53) u117 117),(R (R Z7830 u35 35) u99 99),Z486⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5340,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2402,(R (R (R Z5785 u53 53) u117 117) u127 127),Z2402,Z2402⟩,⟨Z3569,(R Z6760 u108 108),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z719 7),(R Z4841 u12 12),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1646,(R Z5437 u50 50),Z1646,Z1646⟩,⟨(R Z2612 u118 118),Z6010,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3860,(R (R Z7019 u35 35) u99 99),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4290 u50 50),Z7367,(R u65 Z67 65)⟩,⟨(R u84 Z997 84),(R (R (R Z4975 u53 53) u78 78) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1965,(R Z5575 u50 50),Z1965,Z1965⟩,⟨(R u57 Z3032 57),Z6352,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4526 u38 38),(R Z7656 u108 108),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R (R Z5234 u22 22) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2186 u108 108),(R Z5696 u50 50),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3385,Z6596,Z3385,Z3385⟩⟩,⟨⟨Z538,(R (R Z4746 u12 12) u78 78),Z538,Z538⟩,⟨Z1461,(R (R Z5359 u53 53) u117 117),Z1461,Z1461⟩,⟨Z2431,(R Z5817 u50 50),Z2431,Z2431⟩,⟨Z3615,(R (R Z6832 u35 35) u99 99),Z3615,Z3615⟩⟩,⟨⟨Z758,(R Z4861 u12 12),Z758,Z758⟩,⟨(R (R Z1735 u38 38) u50 50),Z5471,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R u56 Z2683 56),(R (R Z6074 u35 35) u99 99),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨(R Z3931 u38 38),(R Z7078 u108 108),(R Z3931 u38 38),(R Z3931 u38 38)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4338,Z7439,(R Z164 u20 20)⟩,⟨(R Z1044 u22 22),(R (R Z4996 u50 50) u78 78),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u71 Z2013 71),(R (R Z5602 u38 38) u50 50),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3118 u108 108),Z6402,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u71 Z367 71),Z4590,(R Z7728 u108 108),(R u71 Z367 71)⟩,⟨(R u121 Z1271 121),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2247,(R (R Z5732 u38 38) u50 50),Z2247,Z2247⟩,⟨Z3447,(R (R Z6646 u35 35) u99 99),Z3447,Z3447⟩⟩,⟨⟨(R Z594 u108 108),(R (R (R Z4795 u12 12) u53 53) u117 117),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u126 Z1544 126),(R Z5391 u50 50),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z5842 u50 50) u127 127),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3710,(R Z6870 u108 108),Z3710,Z3710⟩⟩,⟨⟨(R Z805 u78 78),(R (R Z4883 u12 12) u50 50),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1758,(R (R Z5498 u50 50) u127 127),Z1758,Z1758⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6162,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨(R Z4023 u12 12),(R (R (R Z7154 u35 35) u99 99) u108 108),(R Z4023 u12 12),(R Z4023 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4092 u78 78),(R (R Z7258 u35 35) u99 99),(R u65 Z22 65)⟩,⟨Z859,(R Z4938 u78 78),Z859,Z859⟩,⟨Z1856,Z5530,Z1856,Z1856⟩,⟨(R u121 Z2949 121),Z6244,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4407 u53 53) u117 117),(R Z7484 u108 108),(R (R Z270 u22 22) u38 38)⟩,⟨Z1114,(R Z5029 u78 78),Z1114,Z1114⟩,⟨(R Z2079 u120 120),(R Z5638 u50 50),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3306 126),(R (R Z6468 u35 35) u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z450,Z4666,(R (R Z7800 u35 35) u99 99),Z450⟩,⟨Z1358,Z5325,Z1358,Z1358⟩,⟨Z2336,(R Z5767 u127 127),Z2336,Z2336⟩,⟨Z3519,Z6704,Z3519,Z3519⟩⟩,⟨⟨Z657,(R (R Z4825 u12 12) u127 127),Z657,Z657⟩,⟨Z1606,Z5423,Z1606,Z1606⟩,⟨(R u121 Z2541 121),Z5972,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3787,(R Z6967 u108 108),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4230 u22 22) u50 50),(R Z7303 u108 108),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),(R Z4959 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1902,(R Z5558 u127 127),Z1902,Z1902⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6316,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4462,(R (R Z7598 u35 35) u99 99),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),(R Z5196 u22 22),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),Z5673,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3352,Z6524,Z3352,Z3352⟩⟩,⟨⟨Z490,(R (R (R Z4720 u53 53) u117 117) u127 127),(R Z7850 u108 108),Z490⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5345,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2407,Z5794,Z2407,Z2407⟩,⟨Z3575,Z6782,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z725 7),(R Z4847 u12 12),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),(R Z5442 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2635,Z6024,Z2635,Z2635⟩,⟨Z3864,Z7044,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4299 u53 53) u117 117),(R (R (R Z7379 u35 35) u99 99) u108 108),(R u65 Z71 65)⟩,⟨(R u84 Z1003 84),(R (R Z4980 u38 38) u78 78),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1974 u118 118),(R (R Z5582 u53 53) u117 117),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z3048 121),Z6360,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4540 u38 38) u53 53) u117 117),(R (R Z7671 u35 35) u99 99),(R u7 Z339 7)⟩,⟨(R u56 Z1202 56),(R (R (R Z5254 u22 22) u53 53) u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2195,(R (R Z5703 u53 53) u117 117),Z2195,Z2195⟩,⟨Z3412,(R (R Z6604 u35 35) u99 99),Z3412,Z3412⟩⟩,⟨⟨Z544,(R (R Z4771 u12 12) u22 22),Z544,Z544⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5367 u38 38) u50 50),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2440,(R Z5822 u127 127),Z2440,Z2440⟩,⟨Z3620,(R Z6852 u108 108),Z3620,Z3620⟩⟩,⟨⟨Z774,(R Z4866 u12 12),Z774,Z774⟩,⟨Z1743,(R Z5480 u127 127),Z1743,Z1743⟩,⟨(R u84 Z2701 84),Z6092,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨(R (R Z3974 u12 12) u78 78),(R Z7103 u108 108),(R (R Z3974 u12 12) u78 78),(R (R Z3974 u12 12) u78 78)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4350,(R (R Z7454 u35 35) u99 99),(R u84 Z184 84)⟩,⟨Z1050,(R (R Z5002 u38 38) u78 78),Z1050,Z1050⟩,⟨Z2030,Z5609,Z2030,Z2030⟩,⟨(R u126 Z3198 126),Z6414,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z386,(R (R Z4608 u53 53) u117 117),Z7773,Z386⟩,⟨(R u121 Z1279 121),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,(R (R Z5738 u38 38) u50 50),Z2254,Z2254⟩,⟨Z3456,(R Z6660 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z609,(R Z4800 u12 12),Z609,Z609⟩,⟨Z1560,(R Z5397 u50 50),Z1560,Z1560⟩,⟨Z2482,(R Z5852 u127 127),Z2482,Z2482⟩,⟨Z3725,Z6883,Z3725,Z3725⟩⟩,⟨⟨Z809,(R (R Z4888 u12 12) u127 127),Z809,Z809⟩,⟨Z1762,(R Z5508 u127 127),Z1762,Z1762⟩,⟨(R u56 (R u54 Z2879 54) 56),Z6180,(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,⟨(R Z4042 u12 12),(R Z7163 u108 108),(R Z4042 u12 12),(R Z4042 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4107 u53 53) u78 78) u117 117),(R (R Z7265 u35 35) u99 99),(R u65 Z27 65)⟩,⟨(R u84 Z891 84),(R Z4942 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R Z5536 u38 38) u50 50),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u121 Z2953 121),(R (R Z6266 u35 35) u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4426 u38 38),(R Z7518 u108 108),(R Z294 u78 78)⟩,⟨(R Z1125 u118 118),(R (R Z5036 u50 50) u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2083,(R Z5646 u127 127),Z2083,Z2083⟩,⟨Z3319,Z6484,Z3319,Z3319⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4679 u50 50) u53 53) u117 117),(R (R (R Z7819 u35 35) u99 99) u108 108),(R Z462 u12 12)⟩,⟨(R Z1365 u28 28),(R Z5329 u38 38),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2346,(R Z5773 u127 127),Z2346,Z2346⟩,⟨Z3545,(R (R Z6724 u35 35) u99 99),Z3545,Z3545⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4832 u12 12) u50 50),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5427 u53 53) u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2556 u117 117),Z5984,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3829,(R Z6988 u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4248 u22 22),(R Z7328 u108 108),(R u1 Z43 1)⟩,⟨(R u84 Z945 84),(R (R Z4965 u78 78) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1922 u117 117),(R (R Z5562 u53 53) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3018,Z6328,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z327 71),Z4478,(R (R (R Z7614 u35 35) u99 99) u108 108),(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),(R Z5206 u22 22),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5680,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3359,(R (R Z6574 u35 35) u99 99),Z3359,Z3359⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4736 u12 12) u78 78),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5350,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2415,Z5800,Z2415,Z2415⟩,⟨Z3593,(R (R Z6799 u35 35) u99 99),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4852 u12 12) u38 38),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),Z5452,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2662 u99 99),Z6042,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3880,Z7059,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4310 u127 127),Z7406,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R (R Z4985 u50 50) u78 78),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u7 Z1981 7),Z5588,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3071,(R (R Z6374 u35 35) u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z343 7),Z4558,(R (R Z7705 u35 35) u99 99),(R u7 Z343 7)⟩,⟨(R u84 Z1220 84),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z5715 u38 38),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3424,(R (R Z6630 u35 35) u99 99),Z3424,Z3424⟩⟩,⟨⟨(R u92 Z575 92),(R (R (R (R Z4780 u12 12) u22 22) u53 53) u117 117),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1495,Z5374,Z1495,Z1495⟩,⟨(R Z2451 u127 127),(R (R Z5828 u53 53) u117 117),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3653,(R (R Z6856 u35 35) u99 99),Z3653,Z3653⟩⟩,⟨⟨(R Z781 u12 12),(R Z4871 u12 12),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1750,Z5486,Z1750,Z1750⟩,⟨(R u84 Z2708 84),Z6116,(R u84 Z2708 84),(R u84 Z2708 84)⟩,⟨(R Z3990 u12 12),(R Z7124 u108 108),(R Z3990 u12 12),(R Z3990 u12 12)⟩⟩⟩,⟨⟨⟨Z194,(R Z4366 u127 127),Z7459,Z194⟩,⟨Z1070,(R (R (R (R Z5008 u38 38) u53 53) u78 78) u117 117),Z1070,Z1070⟩,⟨(R u56 Z2047 56),Z5615,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3203 126),(R (R Z6424 u35 35) u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4623,(R (R Z7779 u35 35) u99 99),(R u1 Z398 1)⟩,⟨Z1296,(R (R (R Z5303 u22 22) u53 53) u117 117),Z1296,Z1296⟩,⟨(R Z2265 u12 12),(R (R (R Z5743 u38 38) u53 53) u117 117),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3471,Z6672,Z3471,Z3471⟩⟩,⟨⟨Z621,(R (R Z4807 u12 12) u50 50),Z621,Z621⟩,⟨Z1566,(R (R (R Z5404 u50 50) u53 53) u117 117),Z1566,Z1566⟩,⟨Z2495,(R (R (R Z5858 u50 50) u53 53) u117 117),Z2495,Z2495⟩,⟨Z3737,(R (R Z6910 u35 35) u99 99),Z3737,Z3737⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4893 u12 12) u50 50) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1829,Z5512,Z1829,Z1829⟩,⟨(R u56 Z2885 56),Z6200,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨(R (R Z4054 u22 22) u78 78),(R (R Z7181 u35 35) u99 99),(R (R Z4054 u22 22) u78 78),(R (R Z4054 u22 22) u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29023 ok29023)
