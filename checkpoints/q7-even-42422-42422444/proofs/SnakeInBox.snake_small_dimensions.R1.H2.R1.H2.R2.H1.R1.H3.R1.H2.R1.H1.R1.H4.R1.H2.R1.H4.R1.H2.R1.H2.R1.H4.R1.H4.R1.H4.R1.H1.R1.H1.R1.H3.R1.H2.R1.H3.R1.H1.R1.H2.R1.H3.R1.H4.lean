import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s24144 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8043735278220454035508) (lf 155653) (lf 155653)) (node (lf 1369129474381414416) (lf 1130488178260787212) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 117112082825364) (lf 108864805060676) (lf 117112082825364) (lf 117112082825364)) (lf 3277119)) (node (node (lf 139273) (lf 1035927976967716918) (lf 139273) (lf 139273)) (node (lf 16711622809) (lf 1130514568285077542) (lf 16711622809) (lf 16711622809)) (lf 1859747) (lf 102261695397895)) (node (node (lf 101165338624136) (lf 9371909865326282195008) (lf 101165338624136) (lf 101165338624136)) (node (lf 15235342531) (lf 5534689829625983565832) (lf 15235342531) (lf 15235342531)) (lf 2056403) (lf 8486466127796380549144)) (node (node (lf 126456052375714) (lf 8265105231896812109908) (lf 126456052375714) (lf 126456052375714)) (node (lf 120410282221763) (lf 84672461881366) (lf 120410282221763) (lf 120410282221763)) (lf 2105569) (lf 7822338316140471222316))) (node (node (node (lf 872488965) (lf 9150593965840568942644) (lf 872488965) (lf 872488965)) (node (lf 12282388627) (lf 1130500273425743892) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 1071978764487688286) (lf 52232909840411) (lf 52232909840411)) (lf 3375445)) (node (node (lf 3556941843) (lf 900822187169611834) (lf 3556941843) (lf 3556941843)) (node (lf 12953559221) (lf 1130534359763107882) (lf 12953559221) (lf 12953559221)) (lf 131407143526599) (lf 7895981166252251250712)) (node (node (lf 1269911) (lf 9371864833728054919240) (lf 1269911) (lf 1269911)) (node (lf 7822338331541218279556) (lf 107761266884616) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7986667575) (lf 6862999537914772619308)) (node (node (lf 1400875) (lf 981902373625217110) (lf 1400875) (lf 1400875)) (node (lf 936861435992506508) (lf 101165405372442) (lf 936861435992506508) (lf 936861435992506508)) (lf 3326217) (lf 963864885371519020))) (node (node (node (lf 13221798021) (lf 7527136373262611120182) (lf 13221798021) (lf 13221798021)) (node (lf 846777897163456660) (lf 1130517865746268182) (lf 846777897163456660) (lf 846777897163456660)) (lf 1826911) (lf 3490145)) (node (node (lf 954862087049461892) (lf 8486511182484352008250) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 140200686117051) (lf 16845832296) (lf 140200686117051) (lf 140200686117051)) (lf 7181262891) (lf 7822239225953552613400)) (node (node (lf 3422871587) (lf 9371927884122838220872) (lf 3422871587) (lf 3422871587)) (node (lf 126458200121538) (lf 765688909446594572) (lf 126458200121538) (lf 126458200121538)) (lf 25233924200) (lf 7822239236948668891180)) (node (node (lf 1417261) (lf 9371981937213971415130) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 11140923430) (lf 53331750395977) (lf 53331750395977)) (lf 3522845) (lf 9372062976718496792620))) (node (node (node (lf 614411) (lf 7896161326730020814902) (lf 614411) (lf 614411)) (node (lf 9076626847213796245654) (lf 1130534358689366042) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 17114587351) (lf 3424633)) (node (node (lf 118209782145171) (lf 7896125303430559924288) (lf 118209782145171) (lf 118209782145171)) (node (lf 869299194305118384) (lf 138001997692998) (lf 869299194305118384) (lf 869299194305118384)) (lf 17181819088) (lf 8265042148516679974936)) (node (node (lf 1417381) (lf 9150548943038434689100) (lf 1417381) (lf 1417381)) (node (lf 114912455614601) (lf 7305604288900155785236) (lf 114912455614601) (lf 114912455614601)) (lf 69826438225983) (lf 7527136367765052981292)) (node (node (lf 3288719399) (lf 1130488177992351752) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 12752191550) (lf 14295916739) (lf 14295916739)) (lf 3260721) (lf 7896071253637961613364)))) (node (node (node (node (lf 286739) (lf 9150539922645040398388) (lf 286739) (lf 286739)) (node (lf 1581233) (lf 1130500272888872972) (lf 1581233) (lf 1581233)) (node (lf 52232641372183) (lf 114362497499206) (lf 52232641372183) (lf 52232641372183)) (lf 3522881)) (node (node (lf 663569) (lf 1144014369366818870) (lf 663569) (lf 663569)) (node (lf 1414164371814629418) (lf 137999850209318) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1851556) (lf 105560230330375)) (node (node (lf 6107389979) (lf 9371927879724791709760) (lf 6107389979) (lf 6107389979)) (node (lf 13490495683) (lf 7453151213295266594824) (lf 13490495683) (lf 13490495683)) (lf 1728691) (lf 981868288764755992)) (node (node (lf 12416589991) (lf 9150566961834990714964) (lf 12416589991) (lf 12416589991)) (node (lf 14631395522) (lf 108861718052886) (lf 14631395522) (lf 14631395522)) (lf 3187075) (lf 8486421102795223040044))) (node (node (node (lf 2483134469) (lf 9371981916323250487348) (lf 2483134469) (lf 2483134469)) (node (lf 1482805) (lf 1130525562193559572) (lf 1482805) (lf 1482805)) (lf 9224371956933029675210) (lf 3539285)) (node (node (lf 5704687637) (lf 918836585679126586) (lf 5704687637) (lf 5704687637)) (node (lf 1564735) (lf 1130512369932877872) (lf 1564735) (lf 1564735)) (lf 1108016365720846534) (lf 7084360455804573614104)) (node (node (lf 1826967) (lf 8486457146985404858440) (lf 1826967) (lf 1826967)) (node (lf 98530627489893313900199942) (lf 9127657480) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16712130743) (lf 7822230229749414133804)) (node (node (lf 58827831894059) (lf 9150593984532266614870) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465227) (lf 10335617050) (lf 5436465227) (lf 5436465227)) (lf 3162383) (lf 981879283881033772))) (node (node (node (lf 581639) (lf 8265006136212335362102) (lf 581639) (lf 581639)) (node (lf 11437512784544503578662) (lf 1130493676758532122) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 69825364451415) (lf 3178857)) (node (node (lf 47832446984211) (lf 1035930175990972474) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819325111) (lf 1130514569895690302) (lf 12819325111) (lf 12819325111)) (lf 630829) (lf 9150422813661565763608)) (node (node (lf 15235063971) (lf 1035937872572366920) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 12349177868) (lf 40136939708425) (lf 40136939708425)) (lf 17181909176) (lf 819749697295401004)) (node (node (lf 26941055082509) (lf 9150621011627589025888) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556937) (lf 792726999885283370) (lf 123709085556937) (lf 123709085556937)) (lf 3178789) (lf 819754095341912116))) (node (node (node (lf 112711552835717) (lf 9371900852629469298742) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107974297) (lf 138001058660388) (lf 101717107974297) (lf 101717107974297)) (lf 193520556818512) (lf 3539321)) (node (node (lf 1677910037) (lf 9150503900445091135552) (lf 1677910037) (lf 1677910037)) (node (lf 1153027620231119024) (lf 1130525565817438282) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 17181573296) (lf 7896125281440327368728)) (node (node (lf 12148121765) (lf 9150566957436944203852) (lf 12148121765) (lf 12148121765)) (node (lf 110514207752328) (lf 90169885884436) (lf 110514207752328) (lf 110514207752328)) (lf 1720444884026638398) (lf 8265006130714777223212)) (node (node (lf 7449468971) (lf 1130500272620437512) (lf 7449468971) (lf 7449468971)) (node (lf 14430134419) (lf 108864000032838) (lf 14430134419) (lf 14430134419)) (lf 3424565) (lf 864790091615698996)))) (node (node (node (node (lf 1204357) (lf 963869283418030132) (lf 1204357) (lf 1204357)) (node (lf 3959873587) (lf 1130514566540247052) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856248573974) (lf 8781650087062056714310) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3260743)) (node (node (lf 10134659219) (lf 7822284280641524072506) (lf 10134659219) (lf 10134659219)) (node (lf 105016045559979) (lf 1130507971483648042) (lf 105016045559979) (lf 105016045559979)) (lf 57731273482279) (lf 954873077803057163)) (node (node (lf 14698373275) (lf 1035933474525855808) (lf 14698373275) (lf 14698373275)) (node (lf 117111747322053) (lf 828744803935240200) (lf 117111747322053) (lf 117111747322053)) (lf 8121147495) (lf 1008889886529028120)) (node (node (lf 11879620745) (lf 9150593983432754987092) (lf 11879620745) (lf 11879620745)) (node (lf 114912724082885) (lf 122055857782806) (lf 114912724082885) (lf 114912724082885)) (lf 3318163) (lf 8043735273822407524396))) (node (node (node (lf 10000343173) (lf 7527109351664846848054) (lf 10000343173) (lf 10000343173)) (node (lf 169328347742228) (lf 1130494776001740822) (lf 169328347742228) (lf 169328347742228)) (lf 9224371956382669815962) (lf 3391835)) (node (node (lf 99516071190661) (lf 954865382698156090) (lf 99516071190661) (lf 99516071190661)) (node (lf 69823350956087) (lf 138000521297968) (lf 69823350956087) (lf 69823350956087)) (lf 1108016365720617126) (lf 7896017195049270280216)) (node (node (lf 794649) (lf 8043744296414825070664) (lf 794649) (lf 794649)) (node (lf 98531217821735768159698950) (lf 82472767504396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16577781975) (lf 8486313016404165951532)) (node (node (lf 90068884532267570048622602) (lf 9371981935014948159574) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5302214727) (lf 792723701350400036) (lf 5302214727) (lf 5302214727)) (lf 3293455) (lf 1008900881645305900))) (node (node (node (lf 9740205138888510980100) (lf 7822320307239519846454) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 105015777091751) (lf 138001058578458) (lf 105015777091751) (lf 105015777091751)) (lf 140202833862875) (lf 3285391)) (node (node (lf 10268893331) (lf 1144016568390074426) (lf 10268893331) (lf 10268893331)) (node (lf 1144019871287689398) (lf 138001460822078) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 69826438324303) (lf 8043645190834743672856)) (node (node (lf 1315075282931302404) (lf 1144024264971468872) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 57729796874309) (lf 909804097522712588) (lf 57729796874309) (lf 57729796874309)) (lf 2105595) (lf 7379535393577343860780)) (node (node (lf 95119232770189) (lf 9372063005305799114848) (lf 95119232770189) (lf 95119232770189)) (node (lf 123159329734856) (lf 122057199960106) (lf 123159329734856) (lf 123159329734856)) (lf 3227943) (lf 7822257255745224917044))) (node (node (node (lf 13691617421) (lf 8265123229802647207990) (lf 13691617421) (lf 13691617421)) (node (lf 12416639129) (lf 1130514568150859812) (lf 12416639129) (lf 12416639129)) (lf 140752589668572) (lf 3359103)) (node (node (lf 101715094462613) (lf 8265096213702441074752) (lf 101715094462613) (lf 101715094462613)) (node (lf 5033746499) (lf 138002668781648) (lf 5033746499) (lf 5033746499)) (lf 811091) (lf 8043735262827291246616)) (node (node (lf 10846928735012479320070) (lf 9371954907919625748556) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 50033081294923) (lf 96766955749396) (lf 50033081294923) (lf 50033081294923)) (lf 9445881521099733975230) (lf 9371810775139363586092)) (node (node (lf 1450033) (lf 1130512367248523272) (lf 1450033) (lf 1450033)) (node (lf 186922681647124) (lf 13960151120) (lf 186922681647124) (lf 186922681647124)) (lf 3408183) (lf 8486403092794760036404)))) (node (node (node (node (lf 1597587) (lf 981883681927544884) (lf 1597587) (lf 1597587)) (node (lf 12148170915) (lf 1130485979774369812) (lf 12148170915) (lf 12148170915)) (node (lf 1108007568553951382) (lf 122059750096976) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3195211)) (node (node (lf 10403111059) (lf 9150449853951027707962) (lf 10403111059) (lf 10403111059)) (node (lf 9224227823600260169882) (lf 1130517867088445482) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 61029808136231) (lf 7084324427007554584600)) (node (node (lf 221197) (lf 9372062987713613070400) (lf 221197) (lf 221197)) (node (lf 14295867589) (lf 84671522357256) (lf 14295867589) (lf 14295867589)) (lf 8523800663) (lf 1116976278525526040)) (node (node (lf 96768164659336) (lf 9371981933915436531796) (lf 96768164659336) (lf 96768164659336)) (node (lf 121510062301381) (lf 96767358402586) (lf 121510062301381) (lf 121510062301381)) (lf 3178761) (lf 9150539918246993887276))) (node (node (node (lf 11074117765) (lf 8486340043499488362550) (lf 11074117765) (lf 11074117765)) (node (lf 846777897163571364) (lf 1130507970141470742) (lf 846777897163571364) (lf 846777897163571364)) (lf 15101305045) (lf 3318163)) (node (node (lf 810731505810817156) (lf 8265123232001670463546) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11732696719620923932718) (lf 138002266783818) (lf 11732696719620923932718) (lf 11732696719620923932718)) (lf 197919140266056) (lf 810731502924365848)) (node (node (lf 1335331) (lf 9150548940839411433544) (lf 1335331) (lf 1335331)) (node (lf 117661167575234) (lf 90169349013516) (lf 117661167575234) (lf 117661167575234)) (lf 2039929) (lf 6863008545114027376684)) (node (node (lf 11544125602) (lf 1008926170412744794) (lf 11544125602) (lf 11544125602)) (node (lf 7449731143) (lf 104464745218086) (lf 7449731143) (lf 7449731143)) (lf 3277079) (lf 9150620983040286703660))) (node (node (node (lf 109961364447364) (lf 9150485880549023481910) (lf 109961364447364) (lf 109961364447364)) (node (lf 105015642742935) (lf 1130514567479771162) (lf 105015642742935) (lf 105015642742935)) (lf 17114603743) (lf 3506547)) (node (node (lf 14429659287) (lf 7896107289032050409536) (lf 14429659287) (lf 14429659287)) (node (lf 106115691421881) (lf 1130534361507938372) (lf 106115691421881) (lf 106115691421881)) (lf 17047609574) (lf 7527172385566955733016)) (node (node (lf 11611185315) (lf 9371900864724097204300) (lf 11611185315) (lf 11611185315)) (node (lf 12101532530700077023300) (lf 828744804740546580) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 2105533) (lf 837764095804915756)) (node (node (lf 846773498580123788) (lf 1144050653250650218) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6107619411) (lf 1071957878195994672) (lf 6107619411) (lf 6107619411)) (lf 3244331) (lf 9371783757939645825076))) (node (node (node (lf 1140957193) (lf 9371927874227233570870) (lf 1140957193) (lf 1140957193)) (node (lf 16711622837) (lf 1130500274633703462) (lf 16711622837) (lf 16711622837)) (lf 1859683) (lf 3506559)) (node (node (lf 84122707067016) (lf 9371900858127027437632) (lf 84122707067016) (lf 84122707067016)) (node (lf 14161584323) (lf 138004682096744) (lf 14161584323) (lf 14161584323)) (lf 2023651) (lf 9150539907251877609496)) (node (node (lf 88859811120685952352403462) (lf 1117004865827848268) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979607107) (lf 111060607123476) (lf 58829979607107) (lf 58829979607107)) (lf 17249067201) (lf 8265042159511796252716)) (node (node (lf 1369129474381430828) (lf 1130525561388253192) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 117112149942421) (lf 108864402407486) (lf 117112149942421) (lf 117112149942421)) (lf 3440955) (lf 8265060178308352278580))))) (node (node (node (node (node (lf 286725) (lf 8265096207105371308084) (lf 286725) (lf 286725)) (node (lf 12953460909) (lf 1130493675819008012) (lf 12953460909) (lf 12953460909)) (node (lf 990909030104334484) (lf 114362363281476) (lf 990909030104334484) (lf 990909030104334484)) (lf 3350935)) (node (node (lf 3288473609) (lf 9150620988537844842550) (lf 3288473609) (lf 3288473609)) (node (lf 9150449853405433594008) (lf 1130517866820010022) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 15504007363) (lf 102261695397899)) (node (node (lf 1269787) (lf 8265123235300205346880) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 5682263782215928414216) (lf 15235375299) (lf 15235375299)) (lf 2056371) (lf 963853890255241240)) (node (node (lf 11879637157) (lf 963886875604074580) (lf 11879637157) (lf 11879637157)) (node (lf 119860459299010) (lf 12349259798) (lf 119860459299010) (lf 119860459299010)) (lf 2105537) (lf 7896125292435443646508))) (node (node (node (lf 1409359877) (lf 9371954894725486215220) (lf 1409359877) (lf 1409359877)) (node (lf 12550824099) (lf 1130507970007253012) (lf 12550824099) (lf 12550824099)) (lf 1558297154224275530) (lf 3391829)) (node (node (lf 3556974613) (lf 9150485882748046737466) (lf 3556974613) (lf 3556974613)) (node (lf 12953559213) (lf 138001058758704) (lf 12953559213) (lf 12953559213)) (lf 131407143526567) (lf 774702705905336344)) (node (node (lf 1564827) (lf 7896161336625625464904) (lf 1564827) (lf 1564827)) (node (lf 1630279) (lf 108860778528776) (lf 1630279) (lf 1630279)) (lf 17114800375) (lf 7084360466799689891884)) (node (node (lf 32438747504683) (lf 9150566962934502342742) (lf 32438747504683) (lf 32438747504683)) (node (lf 990906280989769868) (lf 7305766421785276301338) (lf 990906280989769868) (lf 990906280989769868)) (lf 3178765) (lf 9150548925446248644652))) (node (node (node (lf 73735) (lf 7822284278442500816950) (lf 73735) (lf 73735)) (node (lf 1499191) (lf 1130525562327777302) (lf 1499191) (lf 1499191)) (lf 53332690034775) (lf 3514795)) (node (node (lf 954862087250813060) (lf 1008908578226700346) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12953575607) (lf 138004682702958) (lf 12953575607) (lf 12953575607)) (lf 61030076604459) (lf 819738702179123224)) (node (node (lf 11208532131) (lf 1008916274808094792) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 96766418878476) (lf 1646665) (lf 1646665)) (lf 17181909238) (lf 7896026213243641315372)) (node (node (lf 26941055131685) (lf 1117012562409242714) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553310987325458780586000) (lf 999890383721447462) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3178785) (lf 7084369478396991160372))) (node (node (node (lf 1155085) (lf 8265096208204882935862) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651826838) (lf 1130494776941264932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1144037465621479638) (lf 3449251)) (node (node (lf 14429905047) (lf 8043699256020504772672) (lf 14429905047) (lf 14429905047)) (node (lf 9445602264933595545776) (lf 1130534361642156102) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 17181819056) (lf 900803495471939608)) (node (node (lf 12148056197) (lf 9371909871923351961676) (lf 12148056197) (lf 12148056197)) (node (lf 114912455598217) (lf 84672327663636) (lf 114912455598217) (lf 114912455598217)) (lf 1720444884563640414) (lf 7822284272944942678060)) (node (node (lf 4228259887) (lf 1130493675550572552) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 104465953521726) (lf 14295916691) (lf 14295916691)) (lf 3309873) (lf 8043645206227906461748)))) (node (node (node (node (lf 548883) (lf 9371900851529957670964) (lf 548883) (lf 548883)) (node (lf 1466419) (lf 1130507969470382092) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672326) (lf 122059079008326) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3547567)) (node (node (lf 1204243) (lf 9372062982216054931510) (lf 1204243) (lf 1204243)) (node (lf 1414164371814629402) (lf 1130534359494672422) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15168209060) (lf 105560230330379)) (node (node (lf 10404369013426299748362) (lf 1008911876761583680) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 117111747289283) (lf 81372987424776) (lf 117111747289283) (lf 117111747289283)) (lf 1126035161941164210) (lf 9150566928849641881624)) (node (node (lf 11879637129) (lf 9371927890719907987540) (lf 11879637129) (lf 11879637129)) (node (lf 1679437) (lf 8191246163922941165590) (lf 1679437) (lf 1679437)) (lf 3195139) (lf 9150503889449974857772))) (node (node (node (lf 2483200005) (lf 1116991671688314932) (lf 2483200005) (lf 2483200005)) (node (lf 169328347856932) (lf 1130534358286712852) (lf 169328347856932) (lf 169328347856932)) (lf 9224371956933029675162) (lf 3359063)) (node (node (lf 99516071190675) (lf 9371864826031473524794) (lf 99516071190675) (lf 99516071190675)) (node (lf 35738356244535) (lf 1130514568956166192) (lf 35738356244535) (lf 35738356244535)) (lf 1108016365720846502) (lf 7379508360984463310872)) (node (node (lf 1827007) (lf 954873079279550536) (lf 1827007) (lf 1827007)) (node (lf 98531217785703672605851654) (lf 7010429357724455305228) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 17114783975) (lf 7896017206044386557996)) (node (node (lf 58827831861283) (lf 9371954913417183887446) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436465223) (lf 93469494558756) (lf 5436465223) (lf 5436465223)) (lf 3211535) (lf 9150566939844758159404))) (node (node (node (lf 1122313) (lf 8486367065097252634678) (lf 1122313) (lf 1122313)) (node (lf 11437512784544503578646) (lf 1130494776270176282) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 69825364451407) (lf 3309929)) (node (node (lf 10256632912558071889926) (lf 9150620990736868098106) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 140200551866551) (lf 1130517868430622782) (lf 140200551866551) (lf 140200551866551)) (lf 1957999) (lf 7379562404179991855128)) (node (node (lf 11476983971) (lf 9150620998433449492552) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874311) (lf 101164465848332) (lf 57729796874311) (lf 57729796874311)) (lf 2089211) (lf 9150404810258172526636)) (node (node (lf 3288703013) (lf 9371981940512506298464) (lf 3288703013) (lf 3288703013)) (node (lf 14027432137) (lf 12349423658) (lf 14027432137) (lf 14027432137)) (lf 3227941) (lf 9150404814656219037748))) (node (node (node (lf 11543879812) (lf 8486466144289054965814) (lf 11543879812) (lf 11543879812)) (node (lf 136901614297269) (lf 1130507971080994852) (lf 136901614297269) (lf 136901614297269)) (lf 123710025212113) (lf 3187075)) (node (node (lf 13745439023113) (lf 9371864829330008408128) (lf 13745439023113) (lf 13745439023113)) (node (lf 1153027620096901296) (lf 138002266128458) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 974947) (lf 8486421091800106762264)) (node (node (lf 11611185285) (lf 9371927886321861476428) (lf 11611185285) (lf 11611185285)) (node (lf 114362699792520) (lf 91269397528596) (lf 114362699792520) (lf 114362699792520)) (lf 140204310388959) (lf 8486367059599694495788)) (node (node (lf 4228243495) (lf 138001058430984) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 1071965575314260038) (lf 14698569923) (lf 14698569923)) (lf 3506485) (lf 9371810779537410097204)))) (node (node (node (node (lf 1335429) (lf 9150548929844295155764) (lf 1335429) (lf 1335429)) (node (lf 3959840787) (lf 1130525561656688652) (lf 3959840787) (lf 3959840787)) (node (lf 135804116066455) (lf 122059347443786) (lf 135804116066455) (lf 135804116066455)) (lf 3293511)) (node (node (lf 10403094675) (lf 8043645209526441345082) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029098) (lf 1130511270018580522) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 61029942616135) (lf 1008923970718318603)) (node (node (lf 120409073868947) (lf 9150620994035402981440) (lf 120409073868947) (lf 120409073868947)) (node (lf 13758963909) (lf 82472499068936) (lf 13758963909) (lf 13758963909)) (lf 8121147479) (lf 9150593950447406153752)) (node (node (lf 12416491657) (lf 9371954912317672259668) (lf 12416491657) (lf 12416491657)) (node (lf 114912724082829) (lf 10067181590) (lf 114912724082829) (lf 114912724082829)) (lf 3449251) (lf 8265096202707324796972))) (node (node (node (lf 11074084997) (lf 7822257256844736544822) (lf 11074084997) (lf 11074084997)) (node (lf 99517816152213) (lf 1130496975025029142) (lf 99517816152213) (lf 99517816152213)) (lf 15101305051) (lf 3440987)) (node (node (lf 117108257235077) (lf 9371900854828492554298) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823216705591) (lf 1130534360165761072) (lf 69823216705591) (lf 69823216705591)) (lf 9076870067985174806694) (lf 8043591147639215128600)) (node (node (lf 794689) (lf 8265105225299742343240) (lf 794689) (lf 794689)) (node (lf 118210990497987) (lf 7010456379322219577356) (lf 118210990497987) (lf 118210990497987)) (lf 16577781943) (lf 810742498040643628)) (node (node (lf 90068884532267569981440010) (lf 1117010363385987158) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 101166076461092) (lf 6375989323) (lf 6375989323)) (lf 3326223) (lf 9150593961442522431532))) (node (node (node (lf 9740205143287027277830) (lf 7896107283534492270646) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 105015777091735) (lf 1130507970409906202) (lf 105015777091735) (lf 105015777091735)) (lf 15101321435) (lf 3482023)) (node (node (lf 100615582834835) (lf 9372062984415078187066) (lf 100615582834835) (lf 100615582834835)) (node (lf 1581121) (lf 1130534361105285182) (lf 1581121) (lf 1581121)) (lf 69826438324271) (lf 8486367048604578218008)) (node (node (lf 11611185315) (lf 9372062992111659581512) (lf 11611185315) (lf 11611185315)) (node (lf 44535120437257) (lf 122055186694156) (lf 44535120437257) (lf 44535120437257)) (lf 2056413) (lf 7527109346167288709164)) (node (node (lf 97318390243469) (lf 1117019159479009382) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 11409358890) (lf 1728595) (lf 1728595)) (lf 3260711) (lf 8264979113515059462196))) (node (node (node (lf 112161729912964) (lf 8486484158687564480566) (lf 112161729912964) (lf 112161729912964)) (node (lf 16711622839) (lf 1130525563267301412) (lf 16711622839) (lf 16711622839)) (lf 1153045214564942032) (lf 3383707)) (node (node (lf 101715094462601) (lf 8486457142587358347328) (lf 101715094462601) (lf 101715094462601)) (node (lf 5570617411) (lf 1130534362313244752) (lf 5570617411) (lf 5570617411)) (lf 679987) (lf 8265096191712208519192)) (node (node (lf 10847144907794593103878) (lf 1035940071595622476) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829174317131) (lf 12349243412) (lf 58829174317131) (lf 58829174317131)) (lf 17249067257) (lf 7527172396562072010796)) (node (node (lf 35737416622125) (lf 1130514566271811592) (lf 35737416622125) (lf 35737416622125)) (node (lf 1531270608053633044) (lf 1507432) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3424567) (lf 900818888634728500)))) (node (node (node (node (lf 1597603) (lf 9371927873127721943092) (lf 1597603) (lf 1597603)) (node (lf 12148170899) (lf 1130493676355878932) (lf 12148170899) (lf 12148170899)) (node (lf 1108003719927611542) (lf 13959495760) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3178833)) (node (node (lf 12013756563) (lf 7822320309438543102010) (lf 12013756563) (lf 12013756563)) (node (lf 12953559227) (lf 16845717546) (lf 12953559227) (lf 12953559227)) (lf 108203214782563847118798918) (lf 7379472332187444281368)) (node (node (lf 1812111373) (lf 7896125307828606435400) (lf 1812111373) (lf 1812111373)) (node (lf 117111747289221) (lf 7453232278088559411208) (lf 117111747289221) (lf 117111747289221)) (lf 8523800631) (lf 1143997876692402200)) (node (node (lf 101166211170440) (lf 1117009263874359380) (lf 101166211170440) (lf 101166211170440)) (node (lf 114912724033677) (lf 792718203792261146) (lf 114912724033677) (lf 114912724033677)) (lf 3227913) (lf 8043744281021662281772))) (node (node (node (lf 13221601413) (lf 837769593363054646) (lf 13221601413) (lf 13221601413)) (node (lf 846777897163571348) (lf 1130511268676403222) (lf 846777897163571348) (lf 846777897163571348)) (lf 15101305037) (lf 3375457)) (node (node (lf 954846693886673028) (lf 8486484160886587736122) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11732696719620923899950) (lf 138002669437008) (lf 11732696719620923899950) (lf 11732696719620923899950)) (lf 7449960547) (lf 9150395792063801491480)) (node (node (lf 2617548835) (lf 9371909869724328706120) (lf 2617548835) (lf 2617548835)) (node (lf 126457260597442) (lf 738667311682322444) (lf 126457260597442) (lf 126457260597442)) (lf 206716307161192) (lf 7084369473998944649260)) (node (node (lf 12483657899) (lf 9150593986731289870426) (lf 12483657899) (lf 12483657899)) (node (lf 7449862223) (lf 108862791794726) (lf 7449862223) (lf 7449862223)) (lf 3293463) (lf 9371981911925203976236))) (node (node (node (lf 106507) (lf 7896125297933001785398) (lf 106507) (lf 106507)) (node (lf 7010591510958326464662) (lf 1130517866014703642) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 140202699612375) (lf 3252619)) (node (node (lf 118209782161559) (lf 900825485704495168) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115691389105) (lf 1130514570432561222) (lf 106115691389105) (lf 106115691389105)) (lf 17248936145) (lf 7822320290746845429784)) (node (node (lf 12148056227) (lf 8265105227498765598796) (lf 12148056227) (lf 12148056227)) (node (lf 12101532526851584983048) (lf 82473304375316) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 1810621) (lf 9150422824656682041388)) (node (node (lf 846771849111306380) (lf 1130480481410842632) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5839151171) (lf 104465416306736) (lf 5839151171) (lf 5839151171)) (lf 3178801) (lf 7379562419573154644020))) (node (node (node (lf 139277) (lf 1008906379203444790) (lf 139277) (lf 139277)) (node (lf 12953526425) (lf 138001058676774) (lf 12953526425) (lf 12953526425)) (lf 7181492323) (lf 3539327)) (node (node (lf 101165338640532) (lf 8486466149786613104704) (lf 101165338640532) (lf 101165338640532)) (node (lf 15235326147) (lf 5460866824533992112136) (lf 15235326147) (lf 15235326147)) (lf 2023635) (lf 9371900836136794882072)) (node (node (lf 12282290339) (lf 1144026463994724428) (lf 12282290339) (lf 12282290339)) (node (lf 99740291179273090748661770) (lf 114359142055956) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2105593) (lf 8486403088396713525292)) (node (node (lf 1369121227842879504) (lf 137997836943368) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 121510330671253) (lf 114361960628286) (lf 121510330671253) (lf 121510330671253)) (lf 3506491) (lf 918833287144243252))))) (node (node (node (node (node (lf 548869) (lf 8486457135990288580660) (lf 548869) (lf 548869)) (node (lf 1450157) (lf 1130494775330652172) (lf 1450157) (lf 1450157)) (node (lf 120960574849172) (lf 13154189380) (lf 120960574849172) (lf 120960574849172)) (lf 3408193)) (node (node (lf 5435957257) (lf 9371981917422762115126) (lf 5435957257) (lf 5435957257)) (node (lf 34638576050203) (lf 16845684774) (lf 34638576050203) (lf 34638576050203)) (lf 15235326117) (lf 918839882200645643)) (node (node (lf 3959644179) (lf 981890278997311552) (lf 3959644179) (lf 3959644179)) (node (lf 1613893) (lf 6124985639985762959368) (lf 1613893) (lf 1613893)) (lf 1859795) (lf 9371909843336049639448)) (node (node (lf 12416508069) (lf 9150548947436481200212) (lf 12416508069) (lf 12416508069)) (node (lf 13691871426) (lf 104463671476246) (lf 13691871426) (lf 13691871426)) (lf 17248821441) (lf 8043699245025388494892))) (node (node (node (lf 2483101701) (lf 1035926877456089140) (lf 2483101701) (lf 2483101701)) (node (lf 12550824083) (lf 1130512368053829652) (lf 12550824083) (lf 12550824083)) (lf 1558297154224275482) (lf 3424597)) (node (node (lf 5704458261) (lf 8043699252721969889338) (lf 5704458261) (lf 5704458261)) (node (lf 12685058221) (lf 1130507971886301232) (lf 12685058221) (lf 12685058221)) (lf 135805726941351) (lf 9150359763266782461976)) (node (node (lf 1826971) (lf 8043735289215570313288) (lf 1826971) (lf 1826971)) (node (lf 47834058006599) (lf 114358336749576) (lf 47834058006599) (lf 47834058006599)) (lf 16712130791) (lf 7379508371979579588652)) (node (node (lf 58827026571307) (lf 9371927891819419615318) (lf 58827026571307) (lf 58827026571307)) (node (lf 990904631520952460) (lf 104463939911706) (lf 990904631520952460) (lf 990904631520952460)) (lf 3195149) (lf 9371909854331165917228))) (node (node (node (lf 188423) (lf 7896071254737473241142) (lf 188423) (lf 188423)) (node (lf 30239992635415) (lf 137998776467478) (lf 30239992635415) (lf 30239992635415)) (lf 69825498701915) (lf 3359079)) (node (node (lf 1237015) (lf 9150593969139103825978) (lf 1237015) (lf 1237015)) (node (lf 140200686117047) (lf 1130511271360757822) (lf 140200686117047) (lf 140200686117047)) (lf 876621) (lf 8264979098121896673304)) (node (node (lf 11476967587) (lf 9150593976835685220424) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 792710507210866700) (lf 44535120453701) (lf 44535120453701)) (lf 140754200477880) (lf 8043600165833586163756)) (node (node (lf 26941055131661) (lf 1144034160576118874) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396576851988690042896) (lf 8781650069469870669862) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3244321) (lf 7822239241346715402292))) (node (node (node (lf 5167751181) (lf 8486457137089800208438) (lf 5167751181) (lf 5167751181)) (node (lf 9076653868811560468630) (lf 1130496975964553252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1843297) (lf 3473785)) (node (node (lf 963870386017198226) (lf 8486421113790339317824) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1153027620231151800) (lf 1130517869235929162) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15973613744) (lf 9150485864056349065240)) (node (node (lf 1482917) (lf 8265123241897275113548) (lf 1482917) (lf 1482917)) (node (lf 114362699792580) (lf 6272631656766815633428) (lf 114362699792580) (lf 114362699792580)) (lf 1720444884563640382) (lf 7896071249239915102252)) (node (node (lf 3154468903) (lf 1130494775062216712) (lf 3154468903) (lf 3154468903)) (node (lf 14698602707) (lf 13154844740) (lf 14698602707) (lf 14698602707)) (lf 3375413) (lf 8265006135112823734324)))) (node (node (node (node (lf 548899) (lf 8043744285419708792884) (lf 548899) (lf 548899)) (node (lf 3691421747) (lf 1130511268005314572) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248672278) (lf 13288407110) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3162439)) (node (node (lf 1543675923) (lf 7379562422871689527354) (lf 1543675923) (lf 1543675923)) (node (lf 1414164371814563866) (lf 1130500274902138922) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1605796) (lf 1144019866924613643)) (node (node (lf 12550627475) (lf 9150593972437638709312) (lf 12550627475) (lf 12550627475)) (node (lf 13758931139) (lf 8191020976244990836744) (lf 13758931139) (lf 13758931139)) (lf 2023543) (lf 9371927857734559154200)) (node (node (lf 12416508041) (lf 8486511196778003169364) (lf 12416508041) (lf 12416508041)) (node (lf 5436448843) (lf 8191264178321450680342) (lf 5436448843) (lf 5436448843)) (lf 3227907) (lf 9371864818334892130348))) (node (node (node (lf 4630814725) (lf 1144013269855191092) (lf 4630814725) (lf 4630814725)) (node (lf 169328347856916) (lf 1130488178931875862) (lf 169328347856916) (lf 169328347856916)) (lf 9224371956933029609626) (lf 3490135)) (node (node (lf 117108257235091) (lf 8043735281518988918842) (lf 117108257235091) (lf 117108257235091)) (node (lf 35738356244527) (lf 1130517867491098672) (lf 35738356244527) (lf 35738356244527)) (lf 1071983720075411622) (lf 7527082313574408159256)) (node (node (lf 122058542629014) (lf 9150539933640156676168) (lf 122058542629014) (lf 122058542629014)) (node (lf 98531217821732469624815622) (lf 7305577262904345001996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 17114783959) (lf 8043591158634331406380)) (node (node (lf 90067113590792198824411146) (lf 1035945569153761366) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 765702103586127908) (lf 6376005711) (lf 6376005711)) (lf 3244303) (lf 9371927868729675431980))) (node (node (node (lf 9739988966106397196292) (lf 864791191127326774) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11437512780695877238806) (lf 1130496975293464602) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 12913288357932669026382) (lf 3211631)) (node (node (lf 10256777027746147745798) (lf 9371981919621785370682) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 17114325179) (lf 16845881406) (lf 17114325179) (lf 17114325179)) (lf 69826438324327) (lf 7822284261949826400280)) (node (node (lf 15235113123) (lf 9371981927318366765128) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453641) (lf 1071957875780075532) (lf 44535120453641) (lf 44535120453641)) (lf 2056411) (lf 9371765739143089799212)) (node (node (lf 97318390292645) (lf 1117015860944126048) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206733) (lf 101166479114282) (lf 15101206733) (lf 15101206733)) (lf 3162407) (lf 9371765743541136310324))) (node (node (node (lf 13691363460) (lf 9150548930943806783542) (lf 13691363460) (lf 13691363460)) (node (lf 12953526455) (lf 1130511269615927332) (lf 12953526455) (lf 12953526455)) (lf 1153045214564942032) (lf 3219847)) (node (node (lf 1677910025) (lf 7896161332227578953792) (lf 1677910025) (lf 1677910025)) (node (lf 1597507) (lf 1130534361910591562) (lf 1597507) (lf 1597507)) (lf 974931) (lf 918817893981454360)) (node (node (lf 12148056197) (lf 8486511192379956658252) (lf 12148056197) (lf 12148056197)) (node (lf 114362699776136) (lf 6494019607249497178132) (lf 114362699776136) (lf 114362699776136)) (lf 9445881521099734106334) (lf 864785693569187884)) (node (node (lf 7449468967) (lf 1130507969201946632) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 13557497930) (lf 14698569875) (lf 14698569875)) (lf 3522869) (lf 7822320306140008218676)))) (node (node (node (node (lf 1597573) (lf 9371909858729212428340) (lf 1597573) (lf 1597573)) (node (lf 12282405043) (lf 137998105378828) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568553951430) (lf 13556842570) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3457353)) (node (node (lf 12013707411) (lf 8265006138411358617658) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029082) (lf 1130512369530224682) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 61029942616103) (lf 6641602569237720039448)) (node (node (lf 119859250946194) (lf 1116998268758081600) (lf 119859250946194) (lf 119859250946194)) (node (lf 14295834821) (lf 675614717875765256) (lf 14295834821) (lf 14295834821)) (lf 8121147447) (lf 9371954879332323426328)) (node (node (lf 12416589961) (lf 1035944469642133588) (lf 12416589961) (lf 12416589961)) (node (lf 121509793849541) (lf 7305658335394219212826) (lf 121509793849541) (lf 121509793849541)) (lf 3514795) (lf 8486457131592242069548))) (node (node (node (lf 13221568645) (lf 8043618185729653817398) (lf 13221568645) (lf 13221568645)) (node (lf 103916265447573) (lf 1130500273559961622) (lf 103916265447573) (lf 103916265447573)) (lf 14832853205) (lf 3490139)) (node (node (lf 117110136316053) (lf 8043744288718243676218) (lf 117110136316053) (lf 117110136316053)) (node (lf 69823216705583) (lf 138001461477438) (lf 69823216705583) (lf 69823216705583)) (lf 66527500755017) (lf 8264952076524132401176)) (node (node (lf 6510092313) (lf 8486466154184659615816) (lf 6510092313) (lf 6510092313)) (node (lf 127008023060679) (lf 7305604284502109274124) (lf 127008023060679) (lf 127008023060679)) (lf 16577650871) (lf 9150395803058917769260)) (node (node (lf 102815948431523) (lf 1144031961552863318) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 12349390886) (lf 7449731147) (lf 7449731147)) (lf 3162391) (lf 9371954890327439704108))) (node (node (node (lf 10268778629) (lf 8486403093894271664182) (lf 10268778629) (lf 10268778629)) (node (lf 135802505339063) (lf 1130511268944838682) (lf 135802505339063) (lf 135802505339063)) (lf 140202833862871) (lf 3359091)) (node (node (lf 118207768879251) (lf 7527172407557188288576) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362592305) (lf 1130512371275055172) (lf 4362592305) (lf 4362592305)) (lf 13503516619794991923246) (lf 864774698452910104)) (node (node (lf 12148056227) (lf 8265096220299510841420) (lf 12148056227) (lf 12148056227)) (node (lf 57729259970569) (lf 9396092940) (lf 57729259970569) (lf 57729259970569)) (lf 2056381) (lf 8264979109117012951084)) (node (node (lf 846773498580123812) (lf 1144040757645885542) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5839167571) (lf 12349472816) (lf 5839167571) (lf 5839167571)) (lf 3309863) (lf 837768493851426868))) (node (node (node (lf 647215) (lf 981884781439172662) (lf 647215) (lf 647215)) (node (lf 12953526453) (lf 1130534359360454692) (lf 12953526453) (lf 12953526453)) (lf 140752589668560) (lf 3408255)) (node (node (lf 101715094446217) (lf 954868681233039424) (lf 101715094446217) (lf 101715094446217)) (node (lf 13356277955) (lf 138003608305758) (lf 13356277955) (lf 13356277955)) (lf 1666396739890462770) (lf 8486457120597125791768)) (node (node (lf 10847144912192639614982) (lf 9150621000632472748108) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829979623499) (lf 104463537258516) (lf 58829979623499) (lf 58829979623499)) (lf 2105599) (lf 7822320301741961707564)) (node (node (lf 35737416605713) (lf 1130517864806744072) (lf 35737416605713) (lf 35737416605713)) (node (lf 1531270608053633044) (lf 15973417070) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3359035) (lf 9150485879449511854132)))) (node (node (node (node (lf 106663500726404) (lf 8486511179185817124916) (lf 106663500726404) (lf 106663500726404)) (node (lf 12550856883) (lf 1130494775867523092) (lf 12550856883) (lf 12550856883)) (node (lf 1108007568553853078) (lf 14899019870) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3244369)) (node (node (lf 7748434236364146507923) (lf 7896107285733515526202) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107381) (lf 1130525563669954602) (lf 12685107381) (lf 12685107381)) (lf 108203214782563847118798886) (lf 7527046284777389129752)) (node (node (lf 172045) (lf 8265060189303468556360) (lf 172045) (lf 172045)) (node (lf 13758931077) (lf 12349145096) (lf 13758931077) (lf 13758931077)) (lf 7986798679) (lf 9372062965723380514840)) (node (node (lf 101166882275464) (lf 8265123247394833252438) (lf 101166882275464) (lf 101166882275464)) (node (lf 121509793800333) (lf 891813891624452122) (lf 121509793800333) (lf 121509793800333)) (lf 3260681) (lf 8265105209906579554348))) (node (node (node (lf 11074183301) (lf 9150422830154240180278) (lf 11074183301) (lf 11074183301)) (node (lf 828761849185206420) (lf 1130512368188047382) (lf 828761849185206420) (lf 828761849185206420)) (lf 14832804045) (lf 3408225)) (node (node (lf 954862087250813074) (lf 981886980462428218) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 106115691405495) (lf 2056376) (lf 106115691405495) (lf 106115691405495)) (lf 7449960523) (lf 9371756720948718764056)) (node (node (lf 2885984291) (lf 8265123239698251857992) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575462789314) (lf 91268860657676) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 206716307161192) (lf 7379517379178834346028)) (node (node (lf 102266125508770) (lf 9371954915616207143002) (lf 102266125508770) (lf 102266125508770)) (node (lf 1712209) (lf 8191246172719034187814) (lf 1712209) (lf 1712209)) (lf 3195163) (lf 1116987273641803820))) (node (node (node (lf 221195) (lf 918834386655871030) (lf 221195) (lf 221195)) (node (lf 9076653869361651925158) (lf 16845586458) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14967070935) (lf 3375481)) (node (node (lf 12282159251) (lf 9150485886046581620800) (lf 12282159251) (lf 12282159251)) (node (lf 106115557171377) (lf 1130517868967493702) (lf 106115557171377) (lf 106115557171377)) (lf 16040730801) (lf 7896107267041817853976)) (node (node (lf 12148121765) (lf 8486466156383682871372) (lf 12148121765) (lf 12148121765)) (node (lf 114912455614661) (lf 675621314945531924) (lf 114912455614661) (lf 114912455614661)) (lf 140754267373756) (lf 9371783753541599313964)) (node (node (lf 846773498580074636) (lf 1130484879457419272) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14430150867) (lf 122057602613296) (lf 14430150867) (lf 14430150867)) (lf 3211569) (lf 7527136372163099492404))) (node (node (node (lf 3288473613) (lf 9150593966940080570422) (lf 3288473613) (lf 3288473613)) (node (lf 16711688377) (lf 1130507971215212582) (lf 16711688377) (lf 16711688377)) (lf 1892579) (lf 864791188308672523)) (node (node (lf 828746454143238280) (lf 963875880487796800) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 13624729795) (lf 5682227753418909384712) (lf 13624729795) (lf 13624729795)) (lf 2023603) (lf 8043744270026546003992)) (node (node (lf 15503646887) (lf 9372062994310682837068) (lf 15503646887) (lf 15503646887)) (node (lf 99740291233317385855918090) (lf 9932963860) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 17249018081) (lf 900814490588217388)) (node (node (lf 11215908654132681342992) (lf 1130534357481406472) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 120960574963908) (lf 122058542137406) (lf 120960574963908) (lf 120960574963908)) (lf 3522875) (lf 9371864822732938641460))))) (node (node (node (node (node (lf 286731) (lf 954862084163272756) (lf 286731) (lf 286731)) (node (lf 12953460909) (lf 1130496974353940492) (lf 12953460909) (lf 12953460909)) (node (lf 1761367) (lf 111063962566726) (lf 1761367) (lf 1761367)) (lf 3440961)) (node (node (lf 401425) (lf 1116992771199942710) (lf 401425) (lf 401425)) (node (lf 32439015923739) (lf 1130525563401519142) (lf 32439015923739) (lf 32439015923739)) (lf 1851588) (lf 954868679756480523)) (node (node (lf 6107127827) (lf 9150566950839874437184) (lf 6107127827) (lf 6107127827)) (node (lf 46734412161093) (lf 828743704423596040) (lf 46734412161093) (lf 46734412161093)) (lf 1859763) (lf 8265123213309972791320)) (node (node (lf 11208532105) (lf 8265123246295321624660) (lf 11208532105) (lf 11208532105)) (node (lf 14631403723) (lf 7453376400973216923670) (lf 14631403723) (lf 14631403723)) (lf 3162371) (lf 8265060173910305767468))) (node (node (node (lf 4630585349) (lf 9150620987438333214772) (lf 4630585349) (lf 4630585349)) (node (lf 6863008549520194945170) (lf 1130514567077117972) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1558295504352788506) (lf 3490133)) (node (node (lf 46732801155093) (lf 8265060181606887161914) (lf 46732801155093) (lf 46732801155093)) (node (lf 864795044787683500) (lf 1130511270421233712) (lf 864795044787683500) (lf 864795044787683500)) (lf 131407143297191) (lf 9371720692151699734552)) (node (node (lf 1564823) (lf 8265096218100487585864) (lf 1564823) (lf 1564823)) (node (lf 56630687899719) (lf 122054918258696) (lf 56630687899719) (lf 56630687899719)) (lf 16712130775) (lf 7527082324569524437036)) (node (node (lf 58827831877675) (lf 1008923971389489238) (lf 58827831877675) (lf 58827831877675)) (node (lf 990906280989720716) (lf 122056126218266) (lf 990906280989720716) (lf 990906280989720716)) (lf 3244301) (lf 8265123224305089069100))) (node (node (node (lf 319495) (lf 8043645207327418089526) (lf 319495) (lf 319495)) (node (lf 34638307581975) (lf 1130534358420930582) (lf 34638307581975) (lf 34638307581975)) (lf 69825498701911) (lf 3457383)) (node (node (lf 47832447000599) (lf 9371954898024021098554) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114341567) (lf 1130512370872401982) (lf 17114341567) (lf 17114341567)) (lf 876589) (lf 837753100688637976)) (node (node (lf 12013838499) (lf 9371954905720602493000) (lf 12013838499) (lf 12013838499)) (node (lf 57729259987013) (lf 891813890684928012) (lf 57729259987013) (lf 57729259987013)) (lf 140754200477880) (lf 8264961094718503436332)) (node (node (lf 24741897609229) (lf 9372063002007264231514) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502259728) (lf 96768432144426) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3277089) (lf 8264961099116549947444))) (node (node (node (lf 81000834017446539126980612) (lf 954863183674900534) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416639157) (lf 1130500274499485732) (lf 12416639157) (lf 12416639157)) (lf 6510338129) (lf 3506553)) (node (node (lf 1253401) (lf 918839884214009920) (lf 1253401) (lf 1253401)) (node (lf 1153027620231151792) (lf 16845979722) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 140753461969072) (lf 7822338305145354944536)) (node (node (lf 1351813) (lf 981896876067078220) (lf 1351813) (lf 1351813)) (node (lf 936859236700815496) (lf 6493992585651732906004) (lf 936859236700815496) (lf 936859236700815496)) (lf 1720444884563509310) (lf 8043645201829859950636)) (node (node (lf 4228243499) (lf 1130496974085505032) (lf 4228243499) (lf 4228243499)) (node (lf 14430134467) (lf 13289062470) (lf 14430134467) (lf 14430134467)) (lf 3391797) (lf 8486367063997741006900)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8265105214304626065460) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959857203) (lf 1130512367516958732) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419007622332438) (lf 999907975907491910) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3227975)) (node (node (lf 1812127763) (lf 7527136375461634375738) (lf 1812127763) (lf 1812127763)) (node (lf 1414162721943142426) (lf 138001058709546) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1892455) (lf 954873077803057159)) (node (node (lf 14698111123) (lf 9371954901322555981888) (lf 14698111123) (lf 14698111123)) (node (lf 14295802051) (lf 666607518621007880) (lf 14295802051) (lf 14295802051)) (lf 8523817079) (lf 8486511163792654336024)) (node (node (lf 12416589989) (lf 1008922871877861460) (lf 12416589989) (lf 12416589989)) (node (lf 5167996941) (lf 909809595080851478) (lf 5167996941) (lf 5167996941)) (lf 3252619) (lf 7896161321232462676012))) (node (node (node (lf 9463472261) (lf 7084387493895012302902) (lf 9463472261) (lf 9463472261)) (node (lf 1387137825643986964) (lf 1130493676490096662) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 9224362949183415074970) (lf 3359067)) (node (node (lf 117110136283283) (lf 8265096210403906191418) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823350956091) (lf 1130525564072607792) (lf 69823350956091) (lf 69823350956091)) (lf 1108012517094375590) (lf 7822230218754297856024)) (node (node (lf 532505) (lf 9371900862525073948744) (lf 532505) (lf 532505)) (node (lf 98531217821735768226848774) (lf 81373255860236) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 17114783927) (lf 8264952087519248678956)) (node (node (lf 90068884478223274941366282) (lf 9150621006130030886998) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 96768029491236) (lf 7449747535) (lf 7449747535)) (lf 3260687) (lf 8486511174787770613804))) (node (node (node (lf 79791760533807327459983364) (lf 9150449851752004452406) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101717107957911) (lf 1130500273828397082) (lf 101717107957911) (lf 101717107957911)) (lf 123710025195735) (lf 3244399)) (node (node (lf 10256777044238889312274) (lf 1116994970223198266) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 17114325175) (lf 1130525565012131902) (lf 17114325175) (lf 17114325175)) (lf 61030076833871) (lf 7896071238244798824472)) (node (node (lf 1351717) (lf 1117002666804592712) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 104463000387596) (lf 57729259986953) (lf 57729259986953)) (lf 2056379) (lf 7084387488397454164012)) (node (node (lf 97318390292621) (lf 1144037459111002208) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206729) (lf 1071957877793341482) (lf 15101206729) (lf 15101206729)) (lf 3211559) (lf 7084387492795500675124))) (node (node (node (lf 112161729912964) (lf 9371909859828724056118) (lf 112161729912964) (lf 112161729912964)) (node (lf 136902151184567) (lf 1130512369127571492) (lf 136902151184567) (lf 136902151184567)) (lf 123709958095056) (lf 3416479)) (node (node (lf 1677893641) (lf 8043735284817523802176) (lf 1677893641) (lf 1677893641)) (node (lf 5033730115) (lf 1130525566220091472) (lf 5033730115) (lf 5033730115)) (lf 974899) (lf 9150503878454858579992)) (node (node (lf 1368103) (lf 1008918473831350348) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 93468420816916) (lf 1663051) (lf 1663051)) (lf 9445881521099734106302) (lf 9150449846254446313516)) (node (node (lf 7449600047) (lf 1130511267736879112) (lf 7449600047) (lf 7449600047)) (node (lf 186922681647172) (lf 111063023288394) (lf 186922681647172) (lf 186922681647172)) (lf 3359031) (lf 7896107282434980642868)))) (node (node (node (node (lf 1335443) (lf 8265123228703135580212) (lf 1335443) (lf 1335443)) (node (lf 12550840499) (lf 1130534357749841932) (lf 12550840499) (lf 12550840499)) (node (lf 999917328870719638) (lf 999910174930747466) (lf 999917328870719638) (lf 999917328870719638)) (lf 3490121)) (node (node (lf 14161191059) (lf 864793390150582330) (lf 14161191059) (lf 14161191059)) (node (lf 9224218816401005428890) (lf 1130514568553513002) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 57731273252903) (lf 6715389545532692463640)) (node (node (lf 221205) (lf 1144019866924957760) (lf 221205) (lf 221205)) (node (lf 13490495621) (lf 7305604282303086018568) (lf 13490495621) (lf 13490495621)) (lf 8523800679) (lf 1035911484293300248)) (node (node (lf 101166882275492) (lf 9150621005030519259220) (lf 101166882275492) (lf 101166882275492)) (node (lf 112713566560397) (lf 7305703371390492999706) (lf 112713566560397) (lf 112713566560397)) (lf 3383707) (lf 954857686116761644))) (node (node (node (lf 10000375941) (lf 8264979114614571089974) (lf 10000375941) (lf 10000375941)) (node (lf 101716973625493) (lf 138001058545686) (lf 101716973625493) (lf 101716973625493)) (lf 14832853197) (lf 3277151)) (node (node (lf 117110136283269) (lf 8265105217603160948794) (lf 117110136283269) (lf 117110136283269)) (node (lf 11732417495893935570990) (lf 138001998348358) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 197920146923622) (lf 8486313005409049673752)) (node (node (lf 1297089473536000016) (lf 963880278534307912) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 127008023044291) (lf 84671790792716) (lf 127008023044291) (lf 127008023044291)) (lf 9372063017957162926262) (lf 9371756731943835041836)) (node (node (lf 102266125508770) (lf 9372062999808240975958) (lf 102266125508770) (lf 102266125508770)) (node (lf 6375989319) (lf 1071957877524906022) (lf 6375989319) (lf 6375989319)) (lf 3227927) (lf 1035922479409578028))) (node (node (node (lf 13490135177) (lf 900819988146356278) (lf 13490135177) (lf 13490135177)) (node (lf 101717107859607) (lf 1130512368456482842) (lf 101717107859607) (lf 101717107859607)) (lf 15101321431) (lf 3391859)) (node (node (lf 12282175639) (lf 7822320312737077985344) (lf 12282175639) (lf 12282175639)) (node (lf 175926223028272) (lf 1130525565414785092) (lf 175926223028272) (lf 175926223028272)) (lf 17114718439) (lf 9150449835259330035736)) (node (node (lf 1351843) (lf 954875278302806092) (lf 1351843) (lf 1351843)) (node (lf 57729796874249) (lf 6124994653782087483412) (lf 57729796874249) (lf 57729796874249)) (lf 2105565) (lf 8486340038001930223660)) (node (node (lf 792728653582860428) (lf 9372063008604333998182) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107603027) (lf 101166881767472) (lf 6107603027) (lf 6107603027)) (lf 3195179) (lf 9150422829054728552500))) (node (node (node (lf 9961593105863934033926) (lf 9150566945342316298294) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 12416622745) (lf 1130496976098770982) (lf 12416622745) (lf 12416622745)) (lf 140752589652176) (lf 3441023)) (node (node (lf 828746454143238280) (lf 9150539929242110165056) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 13624713411) (lf 1130534363252768862) (lf 13624713411) (lf 13624713411)) (lf 2056439) (lf 954846691000483864)) (node (node (lf 10847144912193109417990) (lf 9371981929517390020684) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829979639883) (lf 108861583835156) (lf 58829979639883) (lf 58829979639883)) (lf 17249067233) (lf 7896107278036934131756)) (node (node (lf 11215908654132681342992) (lf 16845438984) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 186922681532436) (lf 130854232637544) (lf 186922681532436) (lf 186922681532436)) (lf 3391803) (lf 9371846808334429126708)))) (node (node (node (node (lf 1089541) (lf 1008905279691817012) (lf 1089541) (lf 1089541)) (node (lf 12282388643) (lf 1130496974890811412) (lf 12282388643) (lf 12282388643)) (node (lf 9076798001593970114710) (lf 130856782774366) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3342673)) (node (node (lf 1220629) (lf 8265042167208377647162) (lf 1220629) (lf 1220629)) (node (lf 12685107373) (lf 138000118644778) (lf 12685107373) (lf 12685107373)) (lf 108203214755541699262988326) (lf 7822194189957278826520)) (node (node (lf 156132396138508) (lf 918844282260521032) (lf 156132396138508) (lf 156132396138508)) (node (lf 14295801989) (lf 104462731952136) (lf 14295801989) (lf 14295801989)) (lf 7986798647) (lf 6715425585324827770924)) (node (node (lf 101166882259080) (lf 8486484176279750525014) (lf 101166882259080) (lf 101166882259080)) (node (lf 990906280989769924) (lf 12349292570) (lf 990906280989769924) (lf 990906280989769924)) (lf 3293449) (lf 8486466138791496826924))) (node (node (node (lf 13221666949) (lf 9371783759039157452854) (lf 13221666949) (lf 13221666949)) (node (lf 846776247694688404) (lf 1130514567211335702) (lf 846776247694688404) (lf 846776247694688404)) (lf 1008927827197329612) (lf 3440993)) (node (node (lf 7822230218758660702340) (lf 9371927876426256826426) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953575611) (lf 138003608961118) (lf 12953575611) (lf 12953575611)) (lf 7449960491) (lf 7084369463003828371480)) (node (node (lf 2886000675) (lf 9150566955237920948296) (lf 2886000675) (lf 2886000675)) (node (lf 126458200129735) (lf 93467883945996) (lf 126458200129735) (lf 126458200129735)) (lf 25233924214) (lf 7527091331768779194412)) (node (node (lf 12483649698) (lf 9150621008329054142554) (lf 12483649698) (lf 12483649698)) (node (lf 53331750412361) (lf 122056931524646) (lf 53331750412361) (lf 53331750412361)) (lf 3244315) (lf 1144008871808679980))) (node (node (node (lf 352267) (lf 9371864823832450269238) (lf 352267) (lf 352267)) (node (lf 9076653869361651925142) (lf 1130525562596212762) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 17114587355) (lf 3408249)) (node (node (lf 14429642899) (lf 7822338327135587500096) (lf 14429642899) (lf 14429642899)) (node (lf 141300197695665) (lf 1130525565549002822) (lf 141300197695665) (lf 141300197695665)) (lf 17248690353) (lf 8043681219631762702360)) (node (node (lf 11611185285) (lf 963882477557563468) (lf 11611185285) (lf 11611185285)) (node (lf 110514274869385) (lf 7010456383720266088468) (lf 110514274869385) (lf 110514274869385)) (lf 2089087) (lf 7379562415175108132908)) (node (node (lf 3288719403) (lf 1130485978969063432) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 11812012080) (lf 14698586323) (lf 14698586323)) (lf 3244337) (lf 7822284277342989189172))) (node (node (node (lf 5435957261) (lf 9371954895824997842998) (lf 5435957261) (lf 5435957261)) (node (lf 136902151184537) (lf 1130512369261789222) (lf 136902151184537) (lf 136902151184537)) (lf 1859779) (lf 864793387331960843)) (node (node (lf 101165338640520) (lf 9150548936441364922432) (lf 101165338640520) (lf 101165338640520)) (node (lf 14161600707) (lf 76974940848136) (lf 14161600707) (lf 14161600707)) (lf 2056419) (lf 8265105198911463276568)) (node (node (lf 127005875298467) (lf 8043744303011894837332) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 7305604289999667413014) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 17249018049) (lf 9150485875051465343020)) (node (node (lf 1369129474381430800) (lf 1130485979237498892) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 120960574963860) (lf 12751536190) (lf 120960574963860) (lf 120960574963860)) (lf 3244351) (lf 7896161325630509187124))))))
set_option maxRecDepth 524288 in
private def p24144 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27826b1c7ab08921e8a100c20103e215542a585510a9e358c17582d09ac708046a9850309ee358609382609abf13fc27b854b1abb12bc26c4d5b83be078453b4d559a4229dc54a8177092e2a7a6a9c1f119ae15542a882eb1a93152c2a782d102fa3322100cce303e2152c2a8854f1a92335c09381230256136468184e9077a354c0c6817d094e021c16882d30402177c32d859b1ab628cc4ef8a4303be010c6aa8d169ab7021c6abc0451ab2077c68b8d5515be27e46ab8af49ab301144f38a9f152a355e076834f00a535561db83b313e2354456d4d538a9a13fc27b8a3114ee2a1c257804503be021c6348d1707662a026a1c3b70766350a6a4cd4919c6021c0f0816f008e13fc27b854b0256136409184af1a060c8c6a98d171a9a0ecc54e4d5383c2011c2a584d9091e317c68e4d4983e2335a69bcd491a6e281a6a8c54d18d20e4c51e80211a9f03b40264d4d8a9a2a5c6348a949a97196c2e84d49839207145324d478cb6166a6a2c54d076a0ee46a1ca8118d229fa6a0c0771a7f16a42c4c5890bb607fa69ec6730be9193e24a849915c1163e2e8858f0c9e13521c9c54d18d20e1c507839315b934ee2a7854b04f609c41684d39994e14f269bc1c3140532a6654853c9a6b021c68b4d339502126456d45a58cda1692698c54d1496296424c8c6914ad34be53f8493151134b62d480768b2f165c33885668b9f017c023813f1a3a06bc2e7866d0bad34ae0238d1c8b4716a433585a29a5300bc0354d27876a0ee456d4d2580ee16a42d685890b1e16643078d059a0a0142691c077065616b432d860e9a43011c0248a7e9a3f04e40df4d1d827e05ca670c54d19c10cc617884090661346e2a683b507722aac6348aa89a33130c178842106fd345e03b85a90b12176c0fd4d1598d22b7a689c5b70195344604781231499343e52b8c6914b1343602680010195342e2618ab89a0f341c03b4d098cb616da683c5b70cb616b2682c0050655340e02e805f149929a653481c3151d286e08b806b006e286a672c045004a02040768cd9809a01dc66c859899af15442714a6d94da278c1a48a6e9997153c56c42ef8aaa153c66b8ccb19ca0bbc0ea8ad9829606fa177cce519fe2b0a016c13d00be0e6c1c98ad915da00b4177800e9a03123c1984cff8a9e152c16d825184a20b42672ca8b1a022acc6818cd719fe073c55081e500be011c2a7854b02562bdc66980770b5a163c2e88cdd04863392681cd011566153c2a5808113fa049c6818ce599ca0b42681c50309ee06541304d01999629d4545813b19ae07040918a6100ba340c0438d009a07334c0958af69a030784023854f0a9601dc66d85ad05a6163c16885d1048605c2665ccff19ae07042a7854b03a2074c5508ab300be077c095812715ee291c6698045010e01dc2d6858f0ba2332c5458cdb19ba0b4c12182d0999733fc66b81d11542017c0e98ab303be04ac57b8cd3024e291c022808700ee16a42c485db038207dc2a7854b05a6332c1684ce999d2173267fca17024604645304cfd8aaa153c0ec8cfb83ba33e60a281be99ef19ac3064cf58b1216640264cf3807201aa678c17119df16e432885d299db032c0268ceb8b6a33a6335859899cf08241754ce585b62b0a671c54f037533861c9838699af048c66b4cdf8baa164603b85910b61337609f817099b707dc03b85db19b319ac2d44cd794c228ae08b81191456285c66ac03700d5334e2a683b7076633465718c6915d9333e619853a999b05946334c378a1e30da665c251158533262a584d8998f13642714cc58aea135c2b74cc3862210f41fe4cc18a4618d265fc3f1197b189c29f85958b2a199a650cca10ce132ee2348cb9877a32de1048cb58b0613a2659c28b09e61092658c0db04c132be28884b50a7532b6313820f0b2a17ac1164cab8a1e159a2f9c5f30be932a61168ca78cbe329633785e69947197c29f4ca18b2e197429f4c9f83e20b5a64ec3d507e1326e28e8327081532662bd8c978a52150a137c5290afe09bc2a345458af6151264ac57b0a85324e279822c9923143c29f4147828e0072647c62507e1323628d85668bdf19cc2f74c8b8ce219cc2f24c89877a1382643c20d0459321621b855c9907031c1254c818a4e18d62bf827d0a8d189633186248bf718d432185fa98ff1884317c6730c5d17ce339865c8b27164c2f9824a98fb102c310862b8ce618aa2f4c6630bd131ee0a681b898f313e463bc57d0a8531d6234863f8cc2198c31f42498a360ac41244c7387aa0fba638c01100320c82637cc5d18db05140dc42338466025405c4c6b85460a6c3a94c6985fa0e22633c275054208e2632c0910171318e592834b164531862be854898bf07ec2e6866b0bb50a5e2a7829f052d31762a7829698b7152c2bc8c598546157262bc33b0a620ce262ac6110ca216e20a4c29d042e08e20a3c1470292142a629c4f90a0a1062628c57f0a91313e21d83a6989b148c2a3441d8a96153c4684417883a13ec20b4c4b93e610844fc4c4982ca1232623c35d188b0bd419d4c4386c20cea620c36300b130fe1b08338987b05b40ad801c987710ec2ae4c3986ea109a61bc53d186b1594619c65d186319cc3384c2f8a2614fa616c5150a7d30ae1f083e3003930a610882ab0511309e0a58180984b110c1ec842298470f041acc32706b1) (q (ReplayFast.packedGroup 6 0x15542a880f105c91a2e1eb8cbe8b2b165431346638a96153c16d82d08cc3143c29e46318cde18c2311c6630cc1173e52981211471112e337862283eb03a411641a3841e08b2075c54d0a9e03ac0d18c5f089604840fa8aa5147201140438125159e173c54881bf1996006c53e838903c22b2403083b31a2d173e043854b00be077c3458ad309b2123c68b85cf076e29f42538ac68d170eec3454c6787122b22345c1df00be34d22fac1851569159e0df8a9083eb04842aa855103ea159c17386c68acf155428184f704ca097c665818504da075434541f58aaa140c27b82d30d161074132825f199607d220ec2d30a9e159c2fa841c8d8f153c363468b8a96153c3ac87bf055e1db2225cc5f034603ac2aa85510d160b9c225468b94a615542a585510a9e332c3458c670eb21efc157876d04da0b8a633c55518cd1a2e52985550d16319e0ea818514a11b1e2b388968d17152c2a786c70eb1112e52580470346293c62f8a5303c603ac2a6850309ee152c2a782d5010e225c3458905122e159c66d8265089604a452f4c5f834603ac2a5854f19ae048c5278c671496011c0f08ca705a23324121848f02ee021c62f4ca7834603ac0918a4f18ce335c1698a4b03c2011c2a6812b1abe297c0438c6914b201841d98cda98cf08042aa8ccb1aa607d60c281d4834703ac0d1812301d6068c2a5854f03ea0b4416d8a5083eb082407581a30a0613dc0938a2d03ea098469d819513c203b410286a283eb04ac52f8127145a060c0c58d49199629244f082ef149a340c1dd81e919c9068e10281f514a6068c2a587bf055e08243b646c78f7e0acc3a445678a96159c15582b3122d159e2a58889055e21320fac4ff0d0604840d1850309ee152c12f81f504061efc2b3874883eb140c27b825f0346152c0fa884d122e159e1598ab483eb140c27b825f0346152c55a82af055622220d1c54f040a1d62075c1f5024607d407581a314a2153c69d8195024e159a0fac0eb034613fc0fa8a510d07063c24445f5856220ea0fac41d0a0613dc2a7812103ea097c41d820918ce225a0fac121083a140c27b854f0312099441d81f50412225a0fac1c119c60ac45488a7d03ca35d2075c1a3083a140c27f84f70a9e17d436381211ad603ac55281f5112e0ac46bb883a83eb15542a882e681d7153c2aa855101d60b9c44b41f3994e08aa075cd6b0242107428184f70a9615442a780eb056220ec132817d198d03ae0fa81f30382338c090854f0d061a0451c8a911b0e070c53e8a6b027e064c6b981b313da288c2ec8d7101d6196c2cd804c9ad7048420e85550a0613dc2a8854f05c6097c44b883b18cf0ac455a46c794a2293c0d185f514a6078c2a781a30d061a0420e81c1037629340e18d7b149227840c28083149604fc0d985d90bae196c33685d10bba337415881fe8beb07042a78ce3024629345288d3b024e35ec2b3c6c7145a03b44f041a398ce048c0d18a508427146422385668347319c0e08ce31ad6084c2fa86730bca15342a58d3b024e048c0958a2d149a340c52f81a31af62784076871b0d861c24133844b0d7233946c44c679ad6319c5298121147207046718a91034635cc511808d1ad93626107822a9ad7319c0e08d6b0246338c54881a31ae9361e0c2818914d6070c5524d75824607046718a9100be048451c8ab51aea070c0e38aa5032a27b40928acf19ca0ecc1db83ad07262b226bfcac9076a2b4a6bacab50382153c535818f154a35d450581c5152235f60a281bc9ad708441218c67042617d433985e50382152c2a78a5319c60b445268127145a294469d827505b635ec52789e1038603b411586b898cf152c63382b30556245c1548d8d1afd319e6c482130bea19cc2f281c10a9e319c6be82af1ad606ec5474d7d9b120aa46be81211b2535ae27f8d6b04da099c6c387e89ad713fc4268d6b1b0f08ac0a7848898cf3624154850309ee319a109c50309ee084c1548d89051e0844633c20f1b2604846be82af18ce361c0c28d6b04ca2132633c50309ee36546b58c6704be1f226cac5550a061fa442682670471364e0e0854f1b2306ec5264d89834636246c88d93055e35fc5288d7b030a063c4f08a4b149e010c0418cdd0b1316242e64d938a9622246bf8a510a96063c1368a4f05aa245a6c8cd89055215542a5855105660aac48b8d7f1b1629426c4c2a90aaa152c2a88d8905660aac48b8d8f84120b9a6c6c5550aa236142aa85511b17063c1734d8982420aa42aa850309ee15446be82af1afe361c0c2818f04ca0b9c4264d878242155428184f70aa2097c4268d8584120b8a6c1c22b1b0317b430586690a7d35fe27f84889afb140c27f84f70a96222412f8d7784ca0614244421385160a341098211034635b66b68d77024627845288d7b832a064c52781c3149135e604480769aef07044f68d771a52282a6bbc1c7038a29ac0c88aa49adb35b45298121147202040768d710086070402685990cd6173466e8a7d1aea282c0e381c514d6060c5524d758a9a153c08a801100d535ce2a6854f1add35c62a6854f0046288c6b7c093022935b6021805f0246049c0958a2d14be020407680cb0b6a16e433586510b3216bc03b83b707660eb46a88a589ad709b413a87c89ad30844159828a9acf0e6c03746718ce619c46554d65949a130c52c4c4b9896) (ReplayFast.packedGroup 6 0xad4526417581da020400380430a9604ec6768d0d03da18e453085d502e9032619680c901da02040218d7b0b6a19ac2cc82bb14120084026432d81da02040f08cec8577010c0768d7b0b7219442e985b50cd61664040854b057633b402681ed00060094196817582ea1a4e24784d8865b2a846c38a74857703b404082b583ca33b20d2c4d91565032602180ed019235ec2da866b0b3216e432885d301da0204021854b19da01340f081e503da000c0128d9302ea073c24784d9154103260768081000e33b40f081e5149e073c52640078a9a153c09280070192336454340c98576049409181210aaa15342a585511996069415a80c907660eec1d683b719a6353426c84a715c22b1c56e8adb09ba0e1c1c98ce107220b9c0ec8aa907962b5416a81c506aa1d7a15ac5530a9a13dc2a8850100be016c0308a07152e35346348ce10812107c2398a9908ce1a4a064c1a51996032415d8125024604840218d071522020407682b500ee16b4196865b0002344a15acccb0aa613dc2a585510a9e14040f781e315422a3426c84dd094e11cc54c841f152a119c20489ab056a22da196c2bb01da02041964d07857603b404080c90576048c0218d9d000235c406581e71a0d367604080c90576010c2a6854f1b3933d60f381df15490cb60218cf4834b332c06482bb024a048c0218acf153a020402f81e7034a01dc2d6865b0b6e36920d2c1250a9a153c6cd8daf15d1032615d8007024a048c021854d048606945438acf199602040768a9d157e017c0f3818514e6009409e8ce5009a1664335860d0b0e366c5748c6907122b7c00d82ed05ee06040078ad7091e03241a4832c9b37152c1d883b515be2bdc6ccc4a709b1353e2618ae8834b001c2a6854f034a336666c8d9b14ed33660038d4f1a020aec076812314fa0204021805f03ce33626a7c0231ae628726a1c043004e0d540274d018a9a350a0d2c54d0a96153c0d283b307760edc66984d9094e36bc56d41a5834a0094680860d0cd6166415d80430102353a6abc1ef15410696680860f0cb616b40918043034a06146d18a6b00be36fa0d2cd010c1e196c2d68ccb02462a3c0d2805f1b8229aa0d2c1230576332c5478d010c2219442dc860f0cb616b4306866b0b32090c08180eb024a04840258551028606040c18db7157201842618db5094e13a41de8dc11b322a9404081a51aad37060218dbf83ce36f604080769b77332c2a884e3094e2a545548ac703ce020c6dcc2d503fd36de2a6854f1b5f0e2400c81149a03090c15d80430a9a36bc6808a6d028606140c08ab9091e31a41c48ac1156e0bb41a7832a94db010c025854d14e231a41c48a6f05da0bdc2048a6d0651368e6658a8f030a2992680c2bb0086048c1218daf1a02332c2a68da3152e35341c48409153e0bb46db4d018a9a2b246348389158e006c17684091a0206026d1c05f1b460aea6dbc34f065136be66582bb020603ac09180611b5e130c54881ef151e06146d9cce514c936be12182bb008636bc6d9848f066236d42538a6f030a2ada6daca75030a2b0a6d9c54b030213640a18a749b5f018466582bb0246152c6d784d900c2332c021848f0662129c5638da3152936be5698aa11b47079c67242bb800e040c0758125024604840218a311472290c66580811b3e28cc02f81e700ee16a42d6866b0cb6166430782bb0486368c51f84c30cfe291a6d1c0430a9a31a41c48a3d00360bb417b81811476123c682c34906550aee09081251486367c0918a39000e28c46658a3303ce0204021805f00ee16bc32886010b5a196c30785a90cd6166433f8a470ac20aec16a8a37031228d233fc0430a961364253848f147a29141a78d048cfb119c1e34007824a048c09080430cfe001c51c8a43010207ac6cf867d1b4601dc2d6865b0ba2347e2a78cdd02e2347c519467d8242048c0038a3903d6020433f850309ee05bc13280430aaa15441738a3505aa19f46d44ced8086343431c85d502e200240018cec800f19fc09280430a9e36bc0f58081000e03b468686390baa33740b88dab9a3e2a72686c0430b3e16ec68640079b5e07ac33f80430a9636ac32885af0ba605c40bb8007091e01dc26c8db18776334a6d5c67f1b5536be33f8123008615342a78d71010203b46cec04d0b3219ac2da8d9c9b5b15342a5854f10f20abc41a4dab8b723696021854d0a9e03b46cec0cb0116045233fcd9d0246048402185550a9615442a78a39010207ac6d282e71b2e0b546d4867f05661a326d4c121024628e416a81251486367c6a04da7948213745234cf599ea16a26d2c121024a290c6cf8123147207ac04080431b4601dc2d4866b0b3235cc50c802301de01326d1c05f00b628cc6d0c1cf13fd367e2a683b3076e28fc6348a3c9b3b048c021854d0a9e091c6b8808101da01342cc866b0b5216d46cc81e51522366e0df80170229366609180ed0102049456780430a9a35cc511808d019a10245638c69159201841d980769b2f2a941238a349b2b049c12e4d938a9e299c67c8a8c84a7094c3314d87828a361a6c6c3891555073e2a781cf0375168e2d1807684a3152c2a782509b0f153c0e681bc8b4f351c2d34d7b811e032a6bbc2af05ad35d61cd8aee9adb19d42fbc66f0bed35ae0e98cf29aa7352435c80a5100d352605180a90ded329e008811498bf))) (q (ReplayFast.packedGroup 6 0xeec021805d00ee16b432d85d10b5219ac2ed85510aaa049c173817104862a6c2a78a91154a06ec0e081fa9537158455382d515360efa553c05d077615342a58909154e2a6e2108aaa8d1b15442aa84cf024e0b9c1dd80070a96292c5298a4f0ac20b543468aa68787133c0938a2d0776001c02f83c31496294c52782d5154d28b61dd8081000e010c2a68a2d01d6292c54d8d03149a359403b84c318d20e242d68d3114ae0bb417b865b14aa183c6824a9b800e010c2a781bf039e006c09c8a0100b6008403b8a410b52123c24c866b14ae298e2cc8a62945b0eec040804300ba01dc2d6865b0c1e0f0c36385af0ca218dc2d4866b0b32133c0938a9b0ac228b42108a97039e04645084a9b9522073c08c8a0a945b02042268a2d153528ee255833e945b073c6c3813102320aec50146c7808615342a7836f0712006c17682f7037e2a4c53b8a2d1a990f0e1dd80810086017403b85ad0cb617442d5866d0c32175c26781270a9a1b1c63483c319c2290c51d8119141d290e08c8a049477010c24c8d1c945b126468243c3856e133c2a8855308e6153409383bb0086017403b85ab0cda175c30c85af0ca218043638387071631a42d4866b0c36152c2a783c30ac20a1415c8133118d0f0e5658ac708ce0d341e146c780ba0eec5168a7d0ace2b2421084c30d8d28b62a5854f0ac20a1425f88d08bff130c45e44cf856e000400380430a9e28b45188a4300ba17fc6cf84cf146606fc00d8a3b148e07b455e8a41010601e46d08a34957b13dc280848f093228f420c8340947700040038a2d056e290c2a784cf146628c40dd8d9f0bfe0174021854b09b2123c51d8a4103c2081451a4a4199be05ca267c001056e290c6cf8a310bfe001c516805d0086152c0f284cf148e136424781730baa18e42d880771477020c0428a3509ba2902267c0011462079415b8a431b3e17fc0038a2d00ba010c2678a3f0842130c04080770b5619b42eb86190d8f06bc264837c899f001c516805d008615346348389147a0bb417b849914760d24195860f0cb616b46de42b7800204a451885ff000e28b402e812b147207ac040850309ee0994021854d09fe152c15b82d5083a0efc51a84cf148e136424784dd02e612bc52085d518d218e451f85b1075201da267c5ff000e28b402e81eb0102010c26785d50c7216c42cf807706ee0ebc1dc8d51147d133e0f58173092a291215bc001025228c42ff8007145a01740958a3903d6020428184f704ca010c2a6854b056e05cc24784cf09b228d45238499147a31a451f83b500ee16ac33685d7157a28cc14284c30365133e2ff8007145a01740408a39008615542a881f105ce1b1c5428a47099e2a9a2ffc54f027204fc0df8a32856f010c0008129025628e40038a2d1462020415b81eb0b9a19ac2ed85ff03fe365a2ffc129000202040038a2d00ba28c40958a3903d6010c2ea86390b6201dc2e8865b0bfe17642a684ff09ee152c55e8a33027e0a1415c81b309a2291c26c84dd095e290463483a9147d2af60038129145a073c556c11913fd0ade02e81eb0a9a153c68f85d50b9a174431c866b0cb616c42ed85ff00ee0adc1428a33037e06ec00d81c1071207dc51f8a35076a0ea46d345898a961364247858902ed2a9e0f6804301063502542c1e10a961364247858902e5298e19d834300a1195e337865709e929760f081e5154a2a44423c205037517861028ce28b6b07040d643bf8a9a152c2a78dad05560ac445f41758a9a152c2a7884712120acc449400194c605d40008a84819316642cd866b0cb616d42e280cd19da04da000c12b01da02040218abd1a1a03242e285c70cb619442cd85b70ba2178402680ed00860004066840701da0204021805306860efc6c98aaf03ca3474204848f067e2aa21dfc08114b9032655e812b01da02040218137019216d433585990bb6013400f8021004e29745578467077d29760f081fe877f28245538a491559032604080ed026e34342a8854f0a96032412182d10aaa2af4175812b000e010c52e805d011e046468380cd0bbe178c676865b0c722abc5098a730b3616c40f0803900da01340298077004e0efc6ba8ad69a1b15442a7854b0192090c1688555157a0bac0768081000e010c15d85990b3619ac32d85b50b8a177c09b8d07149e07840fb81c103863642683c12b011e045c08c80cd19da2abc5098a2903c207dc0e08cd499db15342a58443088e34ec3864abd8192090c331c66315790aee02182ba94c72b346838a6301da02040f58cec94c7341c003817501da02040218a4b14fa35ec68685b7140a045c32d8a1d0bfe33545318a7703ce0a1415b4a638382010c0e781d114f2298c0f1802503ee0134689cd470bbd34360038119149505d62a5854f05a605d412182d11a0f2a141238acc99b3001c529808f018a04b407680810086154c2a6854b0aa2013c2cc866b0b6a0334203847708c5159e2a78139027e159a524c39b00d9174e17a8338856b101c232846282eb03b404080c5000e010c0648a4b00ba35ec2da85b90cd619442cc85af02ea01dc15a8a630577009402642b58102010c026801f004228146b5806b14f207446ad41758a9a140c27f84f70a9635146808a8b150e1364095826514fa36b420e8377150231a425740c981da0204003832d0192293c0ba8a491b0e) (q (ReplayFast.packedGroup 6 0x69457a460d869e007c2a584dd09b2123c021854d0d1a1104095804b159603b404786c706561834308866b0ca2186c2dc83c7056a0332363c00519b11a3600f80010d1a2b3c67f8abe8d1b0d3c00f854b09ba136424780430d8e049c34681a5811e0692363c54d1596119c1e3861d0cb6183c19582ed05e2319a346c01f0002001c0968cff146d069602180ed0d19007e00080070086152c00f8a4f034a2a94093812b19ae28d455784d906f203b4047848f15622aa41a783b70d1b10240668c55065d0696000801f000e293c2a881a51a362acc1bc84e915520ec45558ce10cff046450441a58002332c00f8a8d03ce001c52782851a06010c2a680770b5619b42de85d70c3206945548c69155600341bc8ab309860dee0d884c906f50de62a58d98801b079c142800b001a042c1bc81b2834b001c0008ccb1a06007c54681e7008601dc2d6865b0c1e1534558834f034a0cac17682f11b1906962a5848f092606922fac0431a49167e021854d15d231a41c48adf05da0bdc36342b798d22ba20fec00119962a440038d0300861534012813d001e06bc17684c318cd007e2a8801f09c503266938ae307622bb2025cacf025228e200fc0c9000e00046658d030086152c2a884d9094e13a40fe81c10096077c0e181c50b3e0adc0958af51426007c670859915d219ac6cd8d2c8b3f00042cf812914e6061455f42b783fa012c0e281c10aa20004274854b09b2129c0038ccb1a06010c2fa801f15c20adc50a83b119c22baa2fac1fd009607140ef8551000213a42a584d9000e332c68180430b32166c335865b0b52177c03b8dbb1b720ec45058ce11591167e0768a2f030a28da00fc04300a6350c026834f15aa007c6b38a0e809700042a584d9094e0324665804b153a04ac09483c3152228cc6dc8d131ab107f62a8800109d2152c26c84a70192001c6658d03008615542fa81d919c207f454e8a95152e04ac1d883c31a2d07f62a8800109d2155466585f503b233842a584d9094e03240038d030086077c33f812b0b3e07f416a8a5714b20ec466d467f8002152c26c84a7000e332c681804315be2ba41d88d1683fb077c2a8800109d2155466585f503b233842a584d9094e03240038d03008615342a782e70b3e0b541428cdb03fa224c44b85df0bba0ddc32d866d15d62b6c2cd85d7069e06b400180508beb00042a584d90192332c2aa85510a9e080417383c30b3e0b543a78771056605f439d459f8002152c26c84a700862b3c5688ac702520d3c51c81fb01da178c02986390b3d173e16a84cf850a1d3a064c001000e152c06483ad07760ecc1db85cf19a613642538adb04a304641c940c98aa2138c00380011996340c02180c9078601dc12885a90cd6176c6dc85f4878733d40f18a9084a301dc68b85a90cd6176c6dc8a91038629aa064c0010a96136425380071996340c02183c304a20b4c06481df1a810326000825105a6049c6658043009628cc68880ed019235621e1c0010a96049c66585550aa2153c17582d104860f0c0ef8a8e8787001c0008ccb1a06010c03b85a90b5a19ac32d85990c1e16dc33f80ed1af6294215bcccb153e077c03b85a90cd6176c6dc81ff15a20b4c1288ac08003001c02182b7099e049c3468001149629f45438d0100ba020403b85a90cd6176c1e18db914f10f0e0008081000e292c02e868d00860adc5438d0100ee16a4335861b078613745448a8302ef119c1ab83c680031a342a583c309b2123c15b80070086153c000817714be01740408a9b154e2abc16a8a85027204fc5314aa78a9613642a684ff09ee13742578aef18d20ea45744a9b80ee16b432d85d10a9e290468e8daa94c706fc54e41778d1a152c1e184d9091e001c021854d0a9e05dc04085cf14ba06fc00d8139071229040308a5894bb340c526813f1481173e2a683b3076e343a0bbc05d00021a342a583c309b2123c021854d09fe13dc2a78081095e0c8c63485cf02720024001813f037e35341d9842100ee16a42d585ad0b5e19ac336865b0ca216642de85d10c6e01340858177056604c422645cf948205cc1d683b30b9a2b9433584dd0bb636e4555456780ee0b5469f40018d1a152c1e184d9091e133c09382b70002010c2e78567159e01740408a41145b15341d983b7159231a4563468d899e049c2a7868d03d62972346c4cf024e153c53e81e703c629dc4238a788787133c09383c303db1a340f681ef14f91a3654581eb15a50f0e04084cf024e0adc00380430aaa15342a8854f07862a2c5308ad315ee334c02e80770b5a196c2e8868d154206fc00d813907122bb4210817104860efc6c781748d1b001c530805d0086334c03b85ab0cda175c142813f035a070451543c38102133c09382b7000e15341e18a87159e297c3468a9d050a28b41da83b91a2a2ba2516c68d153a04fc0038a5f00ba010c2a680770b5616b4336865b0bae183c0d984c315d231a41c48adf05da0bdc24c86c79a0a2b5a346c00714be0174021854d0a9e06fc00d8139028a0e245398ae9004a0ed45208077091e12642d48adf0cd6298a1e1c081099e049c02185550a9a152c2a883bb145a0b9c1e1868d00ba01dc2d6865b0c1e1b1c54d8a7d150229e42b08aa695372a6c2a88555024e0b9c2a6854b0a9e04e409d8567037e364c2b08a97154f0b5421089089537) (ReplayFast.packedGroup 6 0x7040858009035906c62a6854b1522280c54e8aa10ac2113409981311212317c38640c58002007c0018177000e332c6818043018a07f430f81270c0601d42d98076834b130c006837a820f291c1da8a3e80eb01d40f381e9158e0de4569407599962a4454a83790d19012e02581290212069403a80530002332c00183ad00ea041c084801f000e340c0218117023206c41d783b5072628fc5138a1115b603b46b58cd514e20704012813d035a176432d858d0b3616dc007804f03de0bb41a18407067106c608c8075020e04242a781051456285c1d4837706e207040e98af3115206c453a802d0bb2196c2c643ad9a9a0ed455040538006007c00380011996340c021837909ba2b8451e8a9515ba0d5c07682b90bb2196c02941a5809604a40958001199606941d683298d1a0ca21d6c04b025604a40d280070002332c681804300ee16a42d585ad0cd619b432d85c30bae16dc15b8107021204a40958003003e001c0008ccb1a06010c2a6854b022e04641d680ed03de35ec203824308c6119409b84c1097e107456644c184862b4c08284c108390eb650c89ff1ad619f215cc117023228945078d6b19aa16d453742b7800e00046658d03003e28cc5068d6b1b650696001801f000e00046658d0306f228f454a8ac70232079c5078d6b19ca29ba025c0070002332c681801f000605dc0218027009604b40fe82ef03d201dc2d5866d0bae153408482b7034a2b7a15bc109000e00046658d03003e000c0bb8043004e012c09681fd05de07a403b85ad0cb616dc30785ab0cda175c2a68421056e31a451f81170232289c5088d6b19aa070452f42b78842041c08485530a9615442a78a3d15b607bc08c8393088611241de8473118d07f600f8001000e04b467f800306f22ada029c59b00a5012e000801f0006012c0bbc54d02ee36c456f8d9b056d05de1bc84dd15be0eb456e404b8002332c0018027024e012c0f38285000e340c021854d00ee16a42d585af0cd619b4328861b0bae1804062817715be2bdc0d2cc69022e04645748a291426130c66a81c1036105de02581e7050a108408285610572154c2a585510a9e04cc23888c6820b153466840c58006007c000837909ba2b7c570817715b9012e2a68ac7159e31a42108ac8804f35342108a9c8007001c0008ccb1a06010c0d2860d000629845268a1b03d201da001c003034a0004665854d0a9e041406288bd009604ac5488ad3004e130c564404b8a9a04142a780c5117a152c45f804b034a0c8c00384ff09ee04b417784cd095222ea062c04b0c1a069408381fd025603142c54329952207a456940c58002332c00380430a9a04b417781e914662a74204842103de2a5c2dc83890ca20bb417b861106520d24549404b800618340d280070002332c6818043018a049c0258a9115a607a403b85ab0cda18640138d191591009e00380011996340c3068043000606945698a9103d201dc2a68389004e0bdc5624105821204140fe812b034a07f4177812706460004665854d09ee152c280841f0b1607a45198a9d0812268426989a48b1707f4093801f000233fc30680071996340c02180770b5a196c2db8a3703de102455f41fd800618340d2801f000e00046658d0300862a4456981e9022e046403b8a23141616ac6b58cd50cda29ac0e0858b0bae07f2531c5530a9a01ac038801500760e241cf4a5f800e00046658d03035a06c409e8a7514e6130c5364003834a000c52ac55109c1286e0d280070a9a29141c4802705ee2952501c117143d19f651989ff145e33542dac13d0b6907be02180ed0199000e00380011996340c3068043034a1a3403b81ef148a000c50685a90cd6166400f80011996010c08b8d6b143e299401b8025149219f45494003834a07bc52280070002332c681860d00861a3403b85ab0cda175c1428003035a07045014003834a001c0008ccb1a061834021868d00ee16a43358599003e000c50d834f00a1280e0d281ef148a000400f8a03069e286e0c48ac09407001c0008ccb1a06183402181a50d1a01dc2d4866b0b32007c0c180510042009450d8a02948b00046658007142b03ac6b28a6086ff130c1bf4a0d8002332c0038a4d0d8f0464503468d83ce355a0f7c60d034a001c0008ccb1a06010c2a68387072233843468aa1152607bc01380768d1b183400380011996340c02181e700ee009c52a81191419009e2d4866b0b32010c013867d8692014230ec119142518360d28323000e0ee41d580c914c22bcc67085f58232285a0d2c01f0a9a13fc26e81a507620eac57283890b3f0bdc24341a5803e152c26e84d9091e00040038ccb1a06010c2a681a50b3e2a7c57881e7069a01dc30685ad078a196c1c5860f070e0cac1788aea8b3f010c0008ccb000e340c2a584d9091e06941a7860d0a9a18742fa83c708ca167c30786110cb619442d685b900ee079c5268a9d0252118c519840701da023c066459f808615342a5832f0656101c17884630b3d17d61a781a5003e152c26e84d9091e001c0008ccb1a0617d230ec0430002332c0038d030a96136424781a5069e183400f84dd0cfa17d654c81e70be918362a6861d0c3e196c301860f0b660cac03b82ed05e2079c1c48a96834b007c0008007034a294c67f8a50834b007c2a584dd09b2123c3068ad115e2049c095834d148a)))) (q (q (ReplayFast.packedGroup 6 0x42a6854f13ce27a4625828506f902062aa850309ee154412e82e302e901fe0d68075838234a2016c5510aa611cc2a68a8d153a2a6416a842108ce240a013c54f004e294c0168847142900b652581eb008e2964030854b0a9e137426c8a5b091e0ea403a81cf037e280409c802c80eb296426e8a5b0752152c26c848f149601d403f8081140101d60f5804714b9009e0138074810313740fe402d80fe2902013c027000227cc0ca8ab8804f020401684ff09ee153c01381cf037e006c0f481ed000202220f4c08114a9009e28184f7004e0994040802d0aaa154c27f850103d229541b081ef005e064402c84ab032a310c623823900320ff406080fa83df140c27b826503d215542a8854f0d8e0a142fa84c3083a07bc44b41ed8956310a013c081005a0c8c2a78129004e074c1b08251002600bc0df81ec84a313fc27b805901b228ea0f6c6c703da0ae417785f483db108430e41d3800227f462589f905de279c0e780898232276a013c129010207b401683230aaa154c2a8825106e2009c0e783a3032a0b9422681d2804f01742a78027050a0eb457b8aef076a130c08280890cda16ac3408076875b1084177859a86e3140c27b858c84a315442a98473000215342a589fd189627e44fa856108ce26f2040cae70a9e211c04041d382ea042406440818a0613dc040826509ba074c0fec20514c5074e2a983a30d8e0a140648aad048e290a040c54f108e04a426e802d064601741bf8081004e0a1408581fd150e04fc0e941fd8aaa1544210817503df065417241d3808e04a42a584d9091e1374553858b15dd009e2a8855308e615342a5854f1532009c54e846710e226f415988b8821715442a98473000215342a78c4b13f216644fa40c98a9a153c41d883506ea20c2040c12909ba15442a984730a0613dc071825d032a000462589f913ce0a14128402d805a01d600085b2805b13dc6af84ff0966140c2a5854f00ea2a045768d3303fa357c5768d3309ee13fc259854d0a9604a45748561005a04244e040759abe07b427b84ff09660324690805d0a06153c0858265075a01d40d081cf037e04e404081d3023207ba0e9c247147a27fc24c807b148102060408d2f0c9e02062a6854f06e101d627b84ff0966153c0e9807514fe29dc5448285098602021d6c4f709fe12cc2a6854f1516291c571824715f2125c1b8c839021221ca085c4f71abe1554281855102520dc40ca825d05ca042c0ba41fd84ca28fc1238839110a0a141578a9703fa212a03ac24700ea0a1451941d38a9e0eb414281d283d300044f3828503d10dc627b84ff096600042a6854b13ca27f44f88c4b06e227e22d1c5a300cd16ce2d989ec80eb153c1238a3d148e0ebc03a41e98002153c4f289df03d227f21d6caa109fe13dc54a84b3075a12f444045b3832a2ad22cdcaf70aa615442398af30a9a153c142859988ce22e22c6c19504b9162e0448a4089a3022457244c1800202244fa437f86fe079c0f28a7c86ff0dfc548444d848600040ba8c4b032a2ae4085c421157d00260d68009027e042c5408421150d0ebe1d78a4687870f3c27443bf99ea0f0c546439389ee13fc19184b3153a0eb41c943af898628ca1d6caa1093229da1c9c54b154229dc5198561048e22121bfc1eb14ed0df616a889282eb0efc0ba437b85aa05d21b9c1bb15210dc62b0849913810bbe2a6854b0a9e0a142b088be857315342a78adf153a2bdc63482850bfe2ba215bc9c51372111c4d042518a9a152c2a788bf1172111c45a41fd840e06ea0f7ca77039e28120f4c24703a7130c41d41058b7a175c30c810483630ef427441a5855215542a8854f15520b9c0bbc2d5112d041e1e684e8820b0a140f3805d0349001608280051529041619183b1000a2a5a062c1e303d629e2040c493119101d624c88c880a70bbc569404b8042019a016caed09fe13dc2a5854f096634cc466401f8aa213a2006ca1103b2002e0e285ce800f15341c4400589fe13dc2a58ccb1ab9000e54e8a07153210846708a968003020400080070a9a000c0028a5718d20de4522400580160014094812b0096000c00380011996340c021854d0a96153c029800d003e31a40838d7f011e0a1445f88bd021613442df81050cb604641d483730b1a285c57988a5005a36d200fcae301920ebc128400d80a6002c0008003000a04ac03a81290096007c0038ccb1a06010c2a680770b5619b42de85d70c32074c0628c69001a023c08582851599003651c8a3f001a0dfa062cac7050a0ae2029c00b0002000c002812b00ea04a466583ad056d002e0008003000a04ac03a812919960de454a8ac7050a014a002c00119960014062800300ea0bbc0f4801f19fe2a3a002c0c50002007c00181770096001c6658d03008601dc0d88cff024e0bbc00380011996340c02180770b5619b430c804b0a9a07f41b88c69000a002c047837f147d00161b881fd0a9a31a400380011996340c02180770b5a196c2db85ab0cda18642d4866b0b32012c51b81ef01da101c002837f1571001602182ed000a0ce41a1804e86e3000c55b41fd8002332c54741b18b5e194431b85ab0cda18642eb85bd1a0604b42a681b103a607f45638c69022e04645648a231416130c01b837d071601b20fec54d0a96153c14282b9117e22f463485611a9d074e5698a2b050a) (q (ReplayFast.packedGroup 6 0x2b3c5168a41091e125426c8052803f15442aa82e70242003428184f704ca0204030810301d603140ba837706ea033c0628121001a01746b98105010e0b5400f405d81ea017408582d51a6e336a085ca0914ce2a340e380290b4504160068a791442299c6cb813b19e201d2067c121146a28bc04382d519b607040e18ce31465020600085550aa227b44f481e305ce0202046cccb00921a2451e8379075d02060308121000227a404389df008a0b546b989dd011a03a409289f9076601dc2d485ad0cd6196c2e185b7026e032c0668243088605d203ac08d01d2032a005c001001606240c589ea805b00b451b4027800227aa005c0010b6617842a880030242140c27b8265001606540408555032208e41728075019e03ec01340cf89ee13fc2558105020603ac090850101260494085805708320cfc0678d0b1585042e2a9850101920ff405f4027820a040c075812109ee140402c836108362ae42a6854b004e0f2423180cf09862b0a082c54d0a9e329a067c3931529009e0ba83af06ea009c1238a7709862a2a040c0030242140c27b8265001613740ca820519c601d62aa855105ca000c090850309ee09941bf8ab902ea0484006810301d601841bb8a8f146e00b453d8cdd0baa18e42d88d79157500b61238a7a804f0204420400d808a011c518400b820603ac09080010a9a152c4f289f313be011c0f58061048e00144fe83b50986279c6718d87039e07044f189db00f600a42d18375024a21e42b089f8800b018402380010a9e13744fa84c1075201dc2d6865b0ba200140bc8139027e06fc4f340058a961a4a001c001000600144f0818d14a100160028003000227b40c68ab4800b15442aa802705ce000c6658001000a27cc0068ccb0aaa34a40c381d4800b009c66b8003004e15442aa82e70016332c1df8d030a960de426c8005050a05f40c6818702ea075403a80cf1a5200b407ac08700f62822067c3b106ee069203ac049156d00b633f8d371a2d00165468005152a021c0248566803f01d466d400b999600042a6854f13ce27a4016828500160b541bc88971126007c4f88375111e27ec1e5839b111a0d1c4f740278006000407a80030002033c01380031996340c0c58ccb0652000427f854f13fa279c1da84c3050a1a04082866d0b56193403b84c1021627c426a848f188e121a085c3b50002135424989fa804f000c00080f50006152c01384d9091e0de426e8ccb1a0615340858a9715ca134456d8aeb03ce01241d5834b00ee16a42d6866b0cb6186c30783c7056a0cba085c0030a961364247837909ba332c681818b0002279c26089f513e227ec0f383a900920bc41a58d22804f000c000802701eb062c4f640cf831627ca013c003004e062c0e940278006332c26e818b0002279c142810a8007000c525804714b201840138a53018a293c2aa855105ce021c0678a61076a159a067c08714a60b54525804701d6033c1bb837b04861622067c061010e011c2b340c9806a3102001c003004e335c55a8aa5010e29f40f08047000227b42a5854f032629ac09d84d9091e05cc2e6866b0bb607ec0e081c306e502062a580c9055e217a001c0270006335a03fc04702e501762aa854f19f606ea005c0010a9e27f44f384c3050a05da001c0030a9e06fc09c802700ba002c540405d8aa2009c001854f037606fc0a281390026070406284ff09ee152c26c848f00ba04a403f808109d212bc1b08059032e03d406781171439033e02381730b9a19ac2ed82d503f1020600089e5010e011c16a8a8480ff123c09c801b0026031400084ff09ee15444f48a79146a365c023808f02f213a425785d506c230fc31c8059080e16ec07380ce80bb15442aa82e70036004c062805d09fe13dc096808100fe13a42578361187e036402c407f800227e41d9807e8103006c00084ff09ee15444f48aaf084213a4257817501c630fa03fc00113ca021c02382d519b5000e013800315022a5c09f800b808e2aac16a80871509000e2a584d9091e009c062805d0aaa140c27f84f70aa2153c1738003025209940ba800b01020a140d6802f09d212bc1b0805901ce06cc03f808714620b546dc8045112e178c1bb859080ff0a1402e8047027e34742e8865b0bb201fa0d9c0c514f228d46cb80471a3a33bc6bd41ad8002153c4f289e913be0b54123882e810304a4040400b8aa2155401382e70a0613dc2a584d9000604a41328175091e031402e854f03b20204142867f035a002c50241ad808e347409f80470baa174431c865b0b6217640d98377010e01da040c0c5151a29dc519804705aa021c1238588805b15540ec800113ce07bc4f440038aa2155401382e7035a07b4016828509d2000c0408a87084207a2016c5510aaa009c1738a77000600b2006ca97155615542a7800c83df00042a7800b13b500262d780768007011c2a88555004e0b9c062805d0a9e06b40f68003050a02040f4842105aa021c44b837700ee16ac33685bd0bae00240e18a7303262afa0f4c5510aaa0b9c0f44081805e140c27f84f7155e1084040817504ca03cc62081930915000e01780630aa2155417383bd018a017428184f7151a2a74001808706f60ecc0408077048609942d680f30cb601642e883611aa907b62aa854f03b21b1c142867f03d210840058a1283d315342a7837c835b) (ReplayFast.packedGroup 6 0x13ac24d484186aa303241cc65f194a321a41acc0906ae3032418c52718ed1e6e065865c8e13165429d46c788fa1222349c50509f2106a0f3c1e70ccd1a362c186448963329411844ad896213e42564689823a045c59a46818aea157233fc0ed16b50ae61ee82b88cfb143c2b142ad855a0a2233bc67715f604645814677823a045c57e4673814e0fda338c28104a519be291866d8ae6150a335c0e91621198e07680ef16b1196e32d8bc3177a124c5e2465b8cb6303c24a8c108cb7125c24c8c2084a3094433c465985ae07ec33d465588fa12ba31dc3d5193611a4315863a8ca7029c64e4651843a193e14f813e8c9b00bc02c464b85ee0e0a261c52f02e5052e0a581b88653126426183288c8f0c0c1c246458a9e0a6c2ae464389ae190629581388c7f0f7431cc5350a1518de2c28c588c070d041b444ef8a6a1062276c4ed09de180a2fac52f058a17d2319c3e5019e16c420f462d88fa121a2d7c489090e01042d746278a6a1052312c4450845188e1848317003909060ae82408c3f2f345a581c517ad18760528c9c82ef14ac0bb461b834a07a41f74619841213a230bc1650911185605386119b0208b2307c20d014608b2306c2b3186d182e32f8ca51b1118261eb83f08c0f1484641460387e2180611685ff83ea18a22fac579025917b62f685f48b27164c33b45fd888a10922fcc5270afe151a2facb5f023a2cca2f6c11702322caa08dcb73173e046c5a445e9807601ba275c4eb09e2102a2f3c0470276003a2f1c4370185178628b85648bb700cc02c45d98b02138a2ebc6710cb91756199801c817f00f405f45d1894e06022e7c04100391736299850a8b9717a430345c787aa084c1f885c38c4a19da2e0c27d18a116fe0ae82388b7b10e42ae45bb88720ff2061c3e5021502f60618011017916e618984868b6f0ff42dac505090d16ce1ef8cc28b630bf419d439780760e5c2d7c2f7064116b62a185ab89f212222d4c48709f2150a2d1c43507be0ffa2cdc3d50b33112c1f7459187be100a146c2af0519163e29a841e8b1b14d412f458b8b06082427145898412007a2c3c3150ae30f74200456f8b020f3c23b456d841a0ac412542f98a0a1224243804105f20c822b3c4390ac30f741ff45038542157227ac2150479137e18c848a89ab17e42f481a289a314d406d825e89830aa409f44b388fe121a23ac53501b61062237c63f0a7d113618a84868863120400e442f8ab21382216c58309c110ae02b836c88530f5c210cc8f0c6510762c18ce6880f160c2ae43c9890211fc00e43c7879a13821dfc29f0ab90ed61e6846c823f02a408f43af841e0a3a1d6c5f90c4614fa1d5c43701e90e4e01d806c86ff0e1c1c482f7189d0df6017806c86f711d42ab846e86f31154236437786020bfc285437384c60c8215dc3dd07f905c609d82bb19d205c21b8c21504710b7616e855c866314b42bb845502590cbe01e8091046e0cae07880b88653163c69542f189be1572177c07903fb0084026413d887a157202fc13d00be07f40a842e987ba330a171c04106410b861078288857310f41ff42b585ea0c8214cc55909d10a5617a83408527032c2f24287879613a2131c2fb05f2142a047c04d19d6023a12ec5731899096e2f785e484a715ec2a441fd83fa1762128c1ed08d106be12d84fd04c501461d983308097016c025404380860142026c0430099013e021804e82e3011c0b8406780b6019a02fc05f035d08ce024832a819b011406641fd8cb6172a007c66b001d07ee305860883f3182c2fe41f58c1617b20f7c60b0b8107b6321864083d7190c31641e98c86189a0f3c6430c2d0796329864683c3194c30a40cb8ce6032a0e9c6730c89073e301861e836718e432541ad8ca2171a0d2c65909e9032e32a84f4801f161c007408f811e0114065418d807629220bcc5250a8505de2a58cc482eb00f411941738a9615ba09fc54f052904e62a5856c825b152c2b8410b8a9a10aa082c54d085903d62a6842e819f153421440c58a9e0a62046c54f052502262a68430800b0dbc00240878a4a3252000c00113ed020600089f280ef00044f440758002279a02ec00113b5014e00089e0805b00044fd40278a4e150a00fc2e90ab20b82002c0030246000c0028662801b111c3cd4005800613dc2818d61001a0654002400b87960e7a002c243000a03ac00580030a9e0b6c09581f1055200042a68c4b13ce241445e828705ae181433785e71a76099c38481f510310016002800d839e0654000808913c100160ca800113ca279c0f284c3000a27f2005c00304a600040ca89de8007014c55c8053156a000c0058053004e0184081850309ee048412f80eb0aa21554171817506ee00346658187077e007c1df8aa3008a021c16a8a6919b5007e0308121146a033c16a808c801b000c081850309ee0484029825f01d61544005855505c605d41bb80610a9e003401680c5003e0174551808119f2153c04382d519b601dc41785ad034e196c50f85b700e902066b9800280bb048451a80871b51014e001800b00a600044f9818d1502064c538813b159203140908a3f008a091c0b885cd0cd6176c28184f704ca2aac08180eb0aaa15442a782e7010e0b5441781f7034e07046718a9680a702040c6819302420034030854b003e29f45528ad114d60784043813b024a))) (q (ReplayFast.packedGroup 6 0xc142464ac7888204b2562c533066a12ba561c4c70e7d2b0663a853e94a3294426484c50f2d29464ab84c70f01293e5288a4e957f0f5c61c4aa58026006c19045cd88fa17322fec3d70bf91ec655287b0957b059c2464a7b861a122a440ca7b13850fce44083f2957714444144a8b9516266a233cc1b08ce307255ccab91036110c40a4ab9888e11144064ab79b160b9255ac13f0447088c112801c95671454289884495631c0c1ba86e8955f0e241d24aad811a31ec2854aab863228ea52cc54f0446120428547bf8f7e1314263878c8f7f1efc264897a8f7b29643de4aa9888e094433e4aa78a6605f423e84aa8cb319642b24aa5898e13143c34aa3862a18b2550cd2906cd1a8e3a4860f0d452a7e26584e292df239c264876c8f6325bc26487b0953b0c642434a9b889211144d44a998372317254bc3c108d107460e8859e952b027c6434a938902055c2444a9187be10d41fe44b18a7e053c2584a8f890205642444a8d88f6282a0e8c1d1086a0f7c088810a83a307442cf44c19956040c2604a8b898e1e62544c4cb03e2139a543cc750cc12a1610e80c495070f544d143f1814e0fc252fc56314be11a2540c20500a129fe26685170ac529f61068657194529ee26387aa94ef16042704a75814a1af2309c3bd09c9180630083f6836706cc3094a73888e158a0e8ca39086e07442ba8a7294170c9c25a8a0a94e70444166810b09f604b2538c3271417282c29f4a15829e0c144fb4a0b8cca079424d43b588f6032e106851f0195074651c8437076a074225dc47b099a282a0e8ca39086e1a3425d81d1142a29ae47a8a23898e1d8a50ac4bb03a223f42638a0e88631234244831d086123f6099879283d707b40f581e90a320f542238a14897728e421b83b509751d1e4ec84c70f81181641584c70e6912ee0e88a39086e1a3430284bb14ee1da225dc1d1147210dc3468a7314e2181453a84bb0e8e10dc2bd868d004e02a464c8a23098e286c47e4a23898e21323a3c4c7122912ee05481d1147210dc346876d0ede15ec013876519320f5428c8447193a1cec310820d0975181653880a903a229cc53581330e8e29ec2bd86050af6131c64b887a8c0b146c1588c87144632942658605193e138a53dc4c713991d1e3d9857b004e02a464c879d0e8e286e1ea8a1b190d29ae0998a6a94f3149c64a4a77898e242a53ac917098e1dc2539ca1d14e3074451c84370d1a29be5368a690266131c40f4a6d8e46131c3f44a6b939e131c3da4a6982661cba2d8c5b10c4d28165028c2c94cf08346c14a658c02194a531c133025e1ad2530c729098e201a52fc3bd0996138201cc03900e529760f884e494b708341154a59898a131c3c54a578af6138252ac14f0d8d294626384c50e4d1ef63de84c912f1293e3998a4d89921fea525c03900d929061068a4091bf131446f4a4983e2075251ac2051469291e2668a2a948b08146634a43815213b45194a41829e08aa51fc4f9090d28f60cf837d86fa07720e8c1d1147128ee17b8384947305341c24a3787da044c0854a2d99260fd250ec0a9060713b450e41d183a20e241818a2c946b05840ea4a2d85ee27fa4f4c3d70f350a5e14b81230119074614f81d1086e04444f44a05841a07ca0e8c145140a07441c88389072b0c0c24341d183a20e545028a2c83a328141c4830305ee0742502c11114090efe2a783be946712c429f45fb887a17ea518c0ad0039269e22489a683a3122c0e883a693eb15cc4fa45fb86320ff2147c5fb051d28be1f3801c945b0e2418189fe9457146c15885648f3711ec288879a945310ec1dac5810769289e15786610be60b822cfc389029b0c0c2cf4145837e05340a24293841a0a4c6434a258a0a13e420a4a238562321c645856494430c4c3164a1f860a121a50ec53f1083197c652844b1081286e2ff83f09433309463f8c9c942f080c4fc497f888a111c4bf44b18962197a312c3d70c4928561f7840b068a11a2509c01d044a212e1f4850a906b20d44254a1187d203842c74a0987aa2822507c133131d2836099881e940f0f5450345d78bae14fa0a2c1450911282e193849a897730c406584bb0ac50ce619c84ae941302a4503c513197d20e641c8c2c940b10dc08581b507da14141c0801d14070c740b5848a940304cc3f443ad8a1e0eb24ffc161091527f60b0848c93f7058424449f982c207724fbc87307ed27d6291812c93e7024c06049f1840a13a24f7c2b31ad2278e6b6856490e306d400e484199260fc2194c1df0651019e28989e2805300a403343c390e22102028c581078501260248050809701e402549ed8a9a153c08a80190712048c00146438aea190a2fcc27f0bf127ae1c3838507be0bdc20149e98216142462e45958b2a30ba31ac5250c69279e22d80c293cb00f406049e387aa103a4f0c43907fd277e28e85130a32275a4eec5350a660cf241ac83518c5212e5948835909620d24edc3df021523362878ccf0ac523260a18180917700ec035479b8f3614f244bc3d707dd224e6508562911f047408b8b36911b14d4132435b8a0a100a0f3c53b03ce0d6a442c2470659019e0e4806688e7160423942df85be0b72440c5950a8121ce31481f5046121064208c0090e30d241a78c0490970d341a78c1a811f0084047484784f602e2040cd39190d0016002808089d7) (q (ReplayFast.packedGroup 6 0x96125808f0f1608b43c4851104721c9c34e825b0f02029c13580bd06be00046238a9316e62c2c5bd802516d212140c78c3909d2160c1414025810a0d0c0128043147216845bc81cf07520f12135c2390e4e1a7412d8781014e023c3c584b10919096e11c8727011e1e2c1ee8315091a10040a7809f1465092e549823904b61a74125878107ba0c5462a841b18ca100212dc05706d2188c1f4826a849708e439380a7011e0c0c3c5422d866a023c3c582390e4e11f436384af029e05f4502873e811f023c3c188310f0e094c140827d0d3a04d43b0408f84a608e4393808f0f020f5414082730d3a1cfc05380c7041a148412d822d0f1a179429185730bde18ac12585930819023e12982390e4e023c3c3857d0a8619bc27d850d0a521e344f0873f013e096e106828104fa1a743b080c704b615b2047c25304721c9c337878d19321cfc106828104fa1a743b080c70562023a11cc2390f1615ec11c878b04f21522674c507091108e611c873f0c2e1e2425a877302ca31242448305062a141c674878085f709dc17d4ce9985a197c22583f7013e0294674823c847730fc00e80ab047529de1e78a7699d309dc34e4785853a08fa2a2c0a507ed09ae06a841a847308e43c5852904d508e610a82670c2e08e43c4426b84d61512345c483066e12ba11cc511096a1dcc0b28239047a12242468a930ab6027c311831501261e04323868b0f090bee0b28a931892122411e82fb007e02ac00e4ce78a2213342b146478a0a191c07a4ce58a1213f420c4ce3829e3386244847d19bf13642c542078546081c2c182e68b37166c6484ab5956a026400e4499893212545f449db886a276a563c1a30bfe32722c9c2a9158d084e2ba812c811f14642c9821280f301e4047442d877a10b266ec0a9190d336e107828a99b302a41fb4cd78a0e13e41304cd3886a15722cdc59b0cbd33462838264942f0a8c50b4275854209d2005c43d00151a062a58680805301f4014444f8866113a667c43908ed00c601880588b7f0a942df4ccb825611c2662c20f10752b9e5738176997f121c5498622994f02a40d14ca1854a157264fc03f064118460518610991b1364270461788fa185a541c44519190f0e1e18b2115062ca2649c0e10676106a647cc1d18160d3c5934c8384be06141324c4397a6310a12ac2550a1531fe4da89cf0886271263dc0d304c131d60c3826098cf0c7455e4c638a6605f419c4c5f88fe0c3c2434c59891a122423f832098ab0c7c55e407791ce01da626c1af030612245eac50709f2097a5d7c8a9175d1296252850a87eb0f5c1fa4b35994a08c45274a9b8a6a036c20d42b58d8e11f40be8a9b02ce0ad254dc533095d268e54d89a31375222e4458918960f0e1c00149df890212221f3c53507cd19ae4ef8b3483b706fc0ed444f889e030a331c6630cd62c1a03bc76d00eb13143b0405d80ee01d402e4bcb905212d43fb4bc7861e0f8420148a98992131c4544baf8eb213143a942e183860b82473c4c9098e239a425c53110952eae5e58bd5038a2d2259fc12b027d18e62a6863896732ce45e38b43038e2eba59ccb390386072459f4b39967207145d54bfd85620abc39c463997a618e25efc8970fc518e61f2863884030104243407599c608040e280748cff2f7c33f8b0a97bf03a40778b12800f001c0014bdb9b2a0982469c12901f10cb65948bdf17260cb45e0488b91a60aac4454bb9825202725c2cbb917b62c7c1968b8485ab2ff416a8bdc95070d1c5914989870a03d24c2c98515062622625c3d109d1213e2998bd30a1520f641e884e8b87170c1fb4c438a6a212a620c4890a0e08e261fc219043600725e9c21f17a5303e01d8d668f6b04a407f44cf973e303c5e584cf17c11e963da87ad08861e925e9c22100392b562878ad495bb2f4c5ff82851751224e2878892909f2264159884e9347111c4d1497f92fe2b720b8c08502e126761f7889707aa267261cc3090682188c29a83e90442142a61ac3d90892326a446c12b08c604a44464c258ad217844df84451391308629a8cb0916722cc6c4880a9823036c0d74c0f97c20b545ea4add930211244c346ff95ba1c1c22486fe8e0b1c342218704912322441598842907b0ac4157883c978b04ac09481ae916b0f5445a4bc3812a025c2854bbd841e083441b4b5f8c1619825acc3ed02152cde22b80e3083d2cd628889b0957714f43308aba8dcf13143734b33986228aa595c53109552c4620d812908292c0e2be8c9695fb0bd419e4afb833a176c0cb427584ea107257cc0c717052bde61e823895eb0ac416b4af388aa190a578c52518ed26161eb83d91309165e220859680170c44005479d88921e72212c449084913061858402884b197c32e86311862130421245d78a1e175a577c26d15d52bb61e58cb695d7160c6c24ae984f61072573c12b0c8529f628a8a7c95cb18ac32e4ae38bfe0fd2567cacf0bc90696290820d0349096e12d822c95c30834053822c95bf0a042a2400d888a003256ec445088e1bf212ec27904b92b6e274819106cd2b5e1bb8340955b153c5564ad5986a14fa52fc327181918f631e867514bd0f9e1f3850a95a7131c4c74abf82062afa568c725098e1fca567c62f0849297e28c844714bd09fe13f8c50959b188c2434acb8a2e24d218bc317091529960538a649593) (ReplayFast.packedGroup 6 0x293c1df86370faa1fa408482af16d52f262c084e109962e8c22c882b0882224c4164bb1863218b25d6c3050c592e8e5d1866f10592e8e2c0855f0b5a094c5d1818f09c52e8e04384d8973f16041e78c8c973310ec1e6847694cf299c6044b4d979e2d340e28bd8972f14c420d449d88f6133424e4b9583ba075c14f81be9707058436384d897030a8c20e4b7f84e2099c05e4adf8a4e2b7a5bdc2b30eb5195e10886568c17182c6484b758a0e088410f8acc8c4f0b1c22845d586261232275c4ef0c4e03842ea41d38a3a18ac0e984ea85cb15e41724b6b99562da633a85f70c6232ca5adcb7516e22d6c585888516d52d9e23a8114900b201405280a90d6d201637a80a310090e861d3843707120e825b1c5850c8928be04b8a2e967f09c459f437185460dc25b0c3c902d2122a1bbc377067918662ab861896830fb41f58c3c967f14c40be8cb11822036c2848b3b825610624e8c9a313a12cb62c08c3a8b7b16042de4b19997e2a4c1e4862315792c5e52d8c8b145526861528c3f047d0c5e23e831684d3085413480b10479134610a826909a112a626389a08907120c19b84a8959708541348c20850b2f8c5e6828517410cd619a8654955b0a940ae81fc94eb006400a80b8838f029405188008387071c5a28b3b03862d02210c0a90841299e1a2835316451846106861094bb0f742fd4a49815232b41fb4a3b862a16d42004a3189f21132212c3d90849091e5e082471725223e0d382dc911b3244158866915aa07ec2658a5d05ad1e16182859a8f03155c03583a48b9f058436341c78b9e2f240e38bb08b9f07240e28bac894b085c3c240998442026412c84d48947128c25244d58c9e052c06244b986ee0cea119c2630b9d06ce11981b309710d3606b825e8693135466d4345868a2c841a68c02868b0d141a48b248ba31e0425385d1059e1362445c5650a1e3092423c3dd0831050610281408ba32a4c2e8483d907a1cec3a782b30ee120f65fe874d05561d723f6c83d11151e3642482b311290a5e14f82968d3f1a7c05180a50e511a7e34f80a90d291e2e07184ee88a315d4228478784e203fa3c0c4a70f020d0414a8301090d133e59c84ce8f03129c3c0857509b11e06253845109b11d8601f80c08ea7035420f473f82521c9e092809c884702a453a442187ae10842114715855e0ac441b47058a322b2a1aec35d090d17ce61685f31851033644780cc8dff0c542da85ba8d130c5415d45038b06140a2e9c1c7038a2d9a2e2c20900a1023e344808e8b4f066436381808b430b2c542459d8796156c2ac8313074e12346b5828686b710f418c835b09bd1656240815909bd0506152815d03a9012e2d3804a827704ec0a0822a8ae7145469c8a5a8adb1b6c05187ec89631bfc3828714895f0aac61482d70342292223ac125019d05e62b9817888cb310c00e44518a5a118409643c5832e066402b82828753049459f43718a9a334a037c4450cf900be017806e8657001c17b8002864b31cc1ea8c7c85bb0acc108828884d7024c04b810a83fb099c1b841f78af20b1c09641ad887a101209bc4f3081d023e0478b2c819b2cbc08c8b62811f04645b0407b963a03b45c1405b802e02e2029c3911475013e21c8470808b07140ef81f6801310e42c2800908e2011416c808e808b10e42c2826b0232014c2ae40098b1210e42c28471023a04641e281250b0a10e41d4804f068609ac08c805305ba0b9c150803f06560b4c232830f008a01ec02d8489001211f4623405b890a2f0c0c2805a80f70a84423405b98ae2c5c5bf8b97174622145ca400981160244004404596320d3c5d44009970200240768b18801301ec02d8b81008a04dc2e281ad1a8e342406681fd064a2e945cc81e3001107f60fe8b1680a727b4029440d86ba174a027c4390b0a11c408c826b05a611940928129009d0cae048832a809f01ec58c8b81004203b402743c5824a2d8a027c04f0b3a06b409b43a98b0a333a1b4c0650d490a2e108828a86670104187801c85fb006c00c822704c509ae21c858504d609ec238820904e704ac00f426b819211da12dc6b50d62111c35e424d81ca004402c424b85fa0d0211cc13302621b3a116c64701ea28ec2454047808a011c12642038546080c0ea41cf8866114408540f181e2025604880e4811f04640928b9e804b023c3c580250f06144c11c8727012a1dcc25a87890c5a11f4363814f14ce1cfc6318c5f056902560e7869d012a04bc3b0409584721c9c047878b012a00943c18487091a141428384f9029e30bc32f8ca51b121d4c63582bf1559073e047878b012a08e439381cf0e7e28140a7848c839f08e439380250f06023c3c580950a2609c402b8487157a2a4c246847f003a053c0698a33013e03da04ac08f0f160c543c08305004a1e0c021c59518e50096047878b004a13e4244814f0a6a1cfc286823914ce1c9a012c02504721c9c047878b0ee612d43c48ae70f1a143c3638167029e18b45338a330e7e027c051817d056a168c2b3869d0d160f7423a8bd311190096549824b0666009402b8043039e025431141cf80ae2af400e809581aa03e2021c02504960ccc54980430f02021662a8a308087023c3c582390e4e010c246814f1485010e012809f152608e439383050c460fa406a809508320fdc31481f5190e1cfc138812b09a1))))) (q (q (q (ReplayFast.packedGroup 6 0x2a862ed80008c1714bc167845902590b86648866903f6197c2fb82af0c160b846bb478b87ba1e2a538c33f00e22d1a1e3c54f14e10e9e26c83c68497092c55083a695df10cc2ae42bd85360af457742c3858609b42c4464587be10d4322809301e9269e2c0846c856f269c15b44059856213a1ffc30518e506d60da81d4816f160423584e0815f02dc057431b887a0c6c1ff83fd0616021218dc43d07c230ac042831b08090f1e2c083c6894f129c0718b9697b7139406481988943128420146e78dce1bda379c12f0de502be057801c97b3087413281210c9d2f3e1108c7a8b9736242e58d76979305f4299821517b52b16048826084d305f4562416382c609a2544ca2b15122bd25b4c09301750bae13d82ea95070acc541844502122da25cdc94f098e1dfa5ccc581009d080e2c08b98834306841014b9589e211142248932971b02a465442eb8b0a0baa49ec93d07090a3e10781a7051d2e2e10e8129024a135626a8264884f0484132428f86ea0f64084828f084d2e1e21c857508b211c25c1c4c70d352dc6349819a96df1c94504877690e721cc3294b678152029435545bf842e09dc2df43f19932214a117c3d7014e08bc1f84b45898e253a59bc6e502622512261c52f098604e609581388bd301cc2f480370805052613b814895cb04cc3704acf87aa186a2c8c4350b2113ee63b84fb13c12ae61068a6494e71604650446d887211b2538c29d1659299e1048c4a94b3229c2648754949b0c640d64a3b862a150c2ab85b6942f153c52c8a12941b15ec2d643f997860fe425041438902050c2444a0b859e1142320c12b0c820b42148cad902960a440ee49599572256440b4a0180ca2cba349c03500b118de66c80a9045d14066058c1906963072232cb4502322e6a1f3c53508361a4c280850907650ede289863687670f9c23243b187622e1c1d98b8a87630edc1d88b8c93df153428583eb87da0fac00e49eb812e27921cec39d07250906152824093cf044c1f6809c92b3208c224880e91771114221893a88bb30b46198a2a8187043c22e80c2838b2cbc5b781c516e1174e2e98b2e84ab2f4c12a439f88760f341cf416b82d62a3c311439f874622ec1cf493d94ea27aa485c31913f918262fd850509bd17fe2ff8608905f156440c482d91aa131446d482b914e13144614717815a02cc1e445c98266218a007c00f02a317240a846eb8dd6131438b48258db21314371481f81461b1240cc161102308142468a8f09d206345ca478b88ae1e2a0b5c16b090d030600c80150181201e070809c8fe70cec349416b879205ac24647e982122b3c0d147cf905e1d8666e87ce82bf054c0af801c8de331c43b041c7838e1bc405486b28df31be405280a310111be637c80a90d750a2e155828a8fab23cc26688f48f9328744ac43ad875a19aa399c0eb015222c2345c3e508b61a2c4f34711899607c4271442d885a242c097871080bf077c02f46b9988e1a4a117c5ff045d1a2e2968121083119ae1578cda8c8b2d9c07a440b8a260f64221853b15ca102a31bc5150a1e21ba313c5130a1e269228cc9a3138d127628b849c80fb1464539404580fa01122fcc585009d0dc62c18370890714c424144c1887a130202eccfd00b917d6298868a8b3b14e42ce43b98a26282a194c3b906511676287866a8a4f14d459b42ff85ea0bfc20144f192622504223893c894300f40a34345868a299c600437789f2141c27f8376885b04c409986d4881f02d42b0436d979228ea1b5c2cf025909fe087808881d703ac403426f998613ec64a41d38a4e116c4fa81270c6503ae21680eb0e66074c154820683a7162c26581d315aa20b2075c36d103218dc40f81d304fe20b407587c90b06103c322826f0faa2044159844706d5103e21b8a4c84df074c41680eb0f92146c2c584cb0b06191406187d5020627ba075c1d30b162e0c527826f105603ac40c836d8c6e207c2c584cb03a620b4037867903da111465d40eb83a620b4137882b04fe162c2658637103e03ac2c184370aba16741b6881119722aa21b6c3e50a6a030c0678121029a163c31984a10c5a1b1c020884e83a7162c0e98b1915da0044036836c83a72b9c41286271022147426587f3067e0c9c660882b096a29c465784f10cba18ac0e9840f088217d43e480c70d7209ec5f4436d942e293a1b5c5d7105909fe220827e852b0db414a836a885b1704415427f8c6e09fc40f81310d7109fe2fc882d0c6e207c216882b04fe2802216c637103e30bc4498667099607b40998469085a1fa22fcc5f9100f1fa431b8a0c88570c4c21545f9900e1ae44088637103e20b42c185f9179d201e40888070b0620b431b881f19022f3e4158c911126199c26581ed191211a25e4c315174702b40598b6b8792121a3fdc31313f9190e1558117051518de3fd86370cde20aa31bc6370b02190c23847fb97461fea403c12f0fd11fee5b5882a856b0ad4316464397921fcc31b8439087610cc40387fb10320c1c44b81e90cce32bc4128643192220b25e4c3cf0c6e0dea075c54f0a9a03ac3ea810910312dae5b58807087218dc2c0847096d718dc5b58bc914521fea5e4c3050b020c1c3f983cf0c5a32325b5c82d0a1e18dc2c0853f0cbe112c44b8819086611c231bcbc9079a11ac5d1882b088216042298459025620641c3882d0006) (q (ReplayFast.packedGroup 6 0x35e58c85330d8e05f40c78260800b01542c0800513e2035c02a843901ee00141e6806d040a20bc4fc41af810a2782002c0d700aa00142c08c8d18be093a07bc011063e03dc0d7400580aa035c1e68099066e317c1618c55152630ac127801d13c216040dc83cd070a0214018809306fe136416484e3054e060c00285bc86ff001c54282a70b790cde5498c5f18aa00745e98c2b0586122427f84f90b7a0a9c16482b513c10b6e1af897309921eda15ac09101261352127c47d0f16318a116c949098e1dea07bcc5f090e141427f84f90941035e02a8581103201542c082b500aa08b41d380f70b02035c66340e3849e0dca06bc1670132060c0c8818f01c60b6c24386f101ad0b6e28384f90792098606e826081c7038c16d40f781ee0cda1afc4c5098e009219bc0550b020ad61168c8c81ef123402a822d074e316401a80990de20c1417c8c470a4e035c13883370f7d035e06b80f70cc6140206bc0d707ce1402116c5330c5a11f40be82b5061a08b419c43378d72324216dc535079a0b6a116c6c70b0208b42748d6b0c5a010423e82e30c720dfc1cf422d88fa0f3417c82e3066e149a02ac22d00aa2c640088a9318560c541af80d318920964200435f845a01545ba8b1900322a8c18a8011152630ac22684f9091a320c59d85d0845b015420d822d04d327f4102882f02c20e4c0ee422d80aa2c64008841b00e60d7c1348b75048610bc2da8c4904ce059424481fd047a16ac28285590ab60244049825f045a04ac646836300f301ec25880788ba3123430181930ba11ae632f84310de91746243848d0c0613e463a442f80aa09a458c8b750a6a03842da8c4904ce05942c68261091207f409586b9085e174450845b580aa106c2d7ca4f07a72874528407996a62c9c5c88079174d0d7e02a8b1904e2015c06980fe86bb1bd4651426980aa2c640088a9308362dd431685330d8e11f40be8aa70b9e09a418289ef06be192c32a84cb06ba16d42e683d30b5e1efa311c62316d51bd622583f714a11b8644b83f718e6027c4f38a1d10191b762e383d707aa203427986368b8f32f41f745b58aa20014274435f86be061c32a40fd81a609840c38001178603f22cccc910cbe166452845af9922224c32f859912fd163e19487fc894f23e452187ea88370c4c2dc83cb08fe27f40bfcc6700d60e8204cca9304ce08540b28c49091208f423f80af193d015602a8099071e05fc4168133025e1b8216dc2f90706106c24382f505c505fe02a817f01320e3c25a82da892714d464942db85b60e8e09781330e1d0e3e2c18a6680ab2a4c138805518be3154042801d01a603ea02ac4cf02fe026402a8bcb0f92129c26284b512a10156267817f0132015413883a3068e163c00a847f090e27ec2d782f500e62fb45f38b4909260e3c449891b088e24722c7c347067a2f9c24984d917e90d1e4948a1d0fe1015613883a300aa11fc24382f517ce0d2c1e88bf080ab0cf45f38347069e2f9458e805506410e8e17c827101b62a6c1c183a305ea121a267c21505f5129e50e899887470be41718bd50552175c220833b0b1d0ca626280ea85c7121c171848885b72394262891084b3024405c803d035d075e2c182a905b62a7c56a41af891a062e244831f079102660bf81af06520dbc5498c67052202641338b7f0a02016406e867e813305fc1948a9318ce0a440d7836f19be129c048809902ca14042ed83e681332a4c6338291012204841b7848d16e20e8c04c82590a022b641f3864d0316075c26744a7835e05fc1b78329094e059405e85010bb6198a280c501096a1bd435b8a090e01140635586dd14121b6a253c1af18ce0ca4244850517aa129c5568c410ab604ac091805900d6042c03d84b1174e04645a944a789122f540d785070a0a06dc1b780bd02460272218c69f098e354a1f3cb1d01de2dca1d1c1b7012213d21b7c3190b6a17ea194c17f1526319c1f380e1052300741e4826b861a121a0dbc48d061a10c20d7caa1061a0c745498271003a034c07d84a70fe609ac0b08aa1063a0c34549801d01a609c45e982fb02fe2bf4182809f13d627cc2e38191030e34a40d782a9036e13a42728557099604ac1d1810b06de140456a893b128224bc50c8946836f2a8418e830d15260074069827104d6171c0c381af03221fcc5e982fb13e627ac04f8161094e053c0bf8afd0b3a0e441d5812b059206dc26c82911816304c5df8bdd17a20ca460f45c795420c741868a93003a034c3c345c389b21392148ca3312b109ae550831d061a2a4c00e80d304e22f4c17d84a702fe122427c8bd5179e03fc0c580fb05522bf418287f3013e0a4427484e50aae132c095826b0a022b5449d8a07125d140629c84b50a02170c4e089b10886272a2e1c88b0b8625fa148c2a907360a440eb8b390b8e12d45b787748b8f1ebc3dd87950b8e1e7a550c48d090e13e455e8271109f0f245e780d3030e03fa3f9cc5f0632293424384810109129e0bf80db07cf0e0c243830d063a2a4c19d83e6870711fc3f9417f8a6618b4363847d00820e0c2538c5f067205fc0c380010809129e15a8b47070718b4363804108fa2a8459f84a718be0f7431c8383109e1544625805902fa0012550c62d0d8e01041868bd3167e2a84020847d02ae0eca5a3c62d08fa0c3463144a786420be42fa84a70905) (ReplayFast.packedGroup 6 0x2074417820513fa05840ee818d196a04cc3f34107800e12d40028a1d10ca2634099810711e5069e0d38ad1034e28740e241a7896a001c0d384b5000e287425984c7132907ce42b84c70e7906be48884c70ed5069e07584c70e61041e549820910722814402814f04f606040cb409981321dcc262877c8133131c264891e800f173c003405d850619340cf400780ba1b1c131809918da059462f862d063e001457385390b021b1c0d38107000e088c2a784391526093c61581af09460a0c0868afb018a13740958472800f0b4415380070b79069e316831f18be1b1c573847d0a620f742b383f9142e0b44195409984c6185c363805d08722d8c316847d153a053c1c88aab013207cc200847d153a2b9c00281a710de1f3443c883f10be1d341478888834f1b1c0a7847d153a00140d3835f198a293a0f9c43907be11d40f940998bf204ac04c43918b02115c027426384c6017423e8a9d05c71ec4012c13300490b861e88cb484c7160c02e847d153a299a105c71115e907ce21c83df127a03d20ebc0a9165d01762e7805c813717942f7824880bb1b1c0b286c700ba026c573814f0c5a0c1400281f3076e14fc32f8ca50bee075c113820b0b02041c2658262844f202c50288688417082c5028a608417172442141d783ae22cc07587290f8a223c3e841f380ba2b9c363809b029e18b4020847d000a14c454981f30a9e284c1358a5083e729840ebca05108620cc3a082e110d1026e30b809b15ce1b1c0a7862d060a00140f985591526075c1058005076e053c02083050dba089c18682910446044c63741d79526075a0f9c1f30135098e449844103a20e7c113c1a709e616620f9ca930d8e053c3168041060a2b9c00281d7020e132c0f9820b876e14fc32f844b18e6128443741f3912611040e88005076e1b742e383ab09e6069a0ebcae70a9e1b1c0a7862d008211f42988a1304c609ac10587bf034f32440f98a4e81372a4c0eb858115ce0174363814f0c5a0c1400283bb034e132c04d83b7044e281407584a10b36131c395409b8d8e18b4020847d0a62120c595809b05c6060c1c884e4834f089c50280eb0846129c3ec81a70e6d075e573805d000a1b1c0a7862d060a075c1db81070996089c21184a18b8e28141ea8814884711745028a6c85fb131c075410789c6060c08341d7854e0b44363814f0c5a0c1423e85310656157417e82e3165a10dc1dd41c59256131c3ba410789c21034256405d8b9e07142c186c70c5a2b9c02e829b0d1a059430c83990de22ba420e8ab70192049c0eb867f0df501762c1800515ce1b1c0e2820909d20ef42c584cb02ca2a4c0a7805d0846041c5284423872628143ff88031552202a02ec62d09d2014c573818d0d8e053c020847d000a14c402e809b07262814401880b0fa22a0c40043938e82131c43341c58b9e160c363862d15ce0e4c14d868d02ca082430c818d073231b4378841d15d22adc0c9812703ae108c33f81c50d4d0e4e2c186c7029e18b4182800502ca08241c98107044e10065028a4e872718b42c1820909d2014c363816515ce053c1828005044e0e4c2c182090d8e18b40208c4b07572a4c14883eb021e0eaa1ddc22707270e4c50280ea8727131c50287370e5e1cb45418720844f0e4c113405d8a621b1c3168041020e0c842fa82fd030e017419542279076089c0754393898e1ce438f8227841e18da04dc54d07ca27bc17e822705c6026c1d5436b861a0e241cf42598562117412c85d6834f069c2f9425989a630b433481fb08ba0eec69a8af4817f14541068614813309ec2c44005800a02fc04c83150a5e15d45ba848d059e320c094812c8133001404c80fd82c215d44084099817e026407e80050a5e152c62a8c5f15262f4c00e8c2b0986142c1b58485080209641c9436b952606e42ba852f091a128439f836a89430fec04986810b420a9a1c9c2cf190502fe00280bf04ce05942978215047a133c624803f028b02ec04884b0817f00141a68005059e00140a285750a5e04b42bb800501fa0514250816118da135405f8575031e312a05fc0050aea14bc096839309aa059c0b0854b017e15dc03985008aef2dd40948c828a0314045b983e70d3e06445d540bf817e2f0c0488bd489ab055c0b3852f05220b3c11080dd1905130e136837d858a162215ac37d0331051600282cf000a1224283850509862c640a280dd163215d42978727025905162618b190baa0014244852f0a0e027c15a814509aa149e4178a3489ab293c1818a50898700142ba852f025a130c09480050912135428385750a5e09940c48c4a89ab15d4297812d02522f52261c0050aea14bc09684890a0e14145498c6705221cfc07e80bc89671dd425a879481fb001407e834d8aee182a07ec271000a03f41a6816702ae14bc5ba862301a612c6167825e869b0d3400240fd800a09c4297834d02ce213c1a68167152615d4138852f01fa0a4425882cf178a04b207ec22101f912c60c18c4a869b09c429784890a0e0b3c1a644a195ce001217ac47d0caa0bd419c442f8aea130a012c8e7004a13143b6441b87d2124a1c9ca0b000902660b2860901310dfe18a80570966180a1b2cc3100f90cde0b281fc84c31b1c127ca9302ce007207bcc2b035d035e634836480ab11fc24080ae800b01540028051079e2dd406b85811919))) (q (ReplayFast.packedGroup 6 0xc5c6a442b5856a0b9630b823a814b145415a8165091a0c14244861704760b94039834708fe131c26280a5033e0cec27c850516210296528835d014a1a721a3c16500aa131c262812f0d390b9615a8165091a0c1430b823b0a2a0a3c003853b0cbe131c22587630a8a1a62147c6170476059402a8075898e01d211dc15b051d086e52a8a5a817f15d41df405d840a01740ee4073856a185c10d80bf00e6001c29d865f089608ec4c18703049b02941fb8305189108ee15a8165017e01cc11d8ac9008508ee37b812f11e902fe03980bf049a0ad430b823b000e086c29d865f089631241828afd181a07cc17284c718e61d0a172c861064e2192033c3d50a2a019a126c24d185a197c22582b50476312418284c718e60fdc05286a0849b0ad430b8073017e001c11d8c4915fa303426387750f1e0c9c3ca423b856a185c14780bf856a02fc0cfc1650ba902fe0cf80bf098a216a05fc007056a185c05f821b0a76197c225823a817f02fc0cf8073025e1b020cfc19f049a131426386e90ff61a82131c3471631093609780be833f02fc03982b5033e30b432f844b04761b9c1e5888d0df609162ba826284770ffc624419f818e001c5f9819f172503c62638694817f2acc03980070a76197c22580bf10861afc30e8844817f14e400380bf0c2e108a05fc073047603c447680bf051e1172078c0731566001c29d823b0cba18ac33281e501e21b3436986cb07aa019e23d879b064e127c122806681e3001c11d80c705ca2e4c078824d16fa03bc59442e585ca093457c423b800e08ec422807310861afc559853b0cbe112c30e40bf8d9e02fc3f042e595f202541f3423b9566001c29d865f089601cc29c8bf305063124182815b033e2e4c22e80c718e61b320cfc12101e208ea039c47300e60b94003819f09421b0c426813510f51286039831513fa11cc25084a3825e131c34b44a1898e1cea23ac12f0d8511ce03982e5000e0c544fe819f08e611d4263876902621a6223ac19f062a3124246814f140a298a239c00700e60b94216819f862a067c246819317e511762638764862f03ac3518a051072053c04f835b09920c5a039c00700e614e4211c28317e5105e2628ac2877713243a4407382ca01541dd800718aa01cc62f8a9316aa04740578b7c80ab015426f4401879212221f0c8a90eb1015602a835a87a70c9c20543bb85ca14e4102882f02c20774147805c862f0c5c376438388fa0e0a1d5c2c917150e8e1e68c4e84d711fc13543a187c213021afc54f14250c5e28a861086272954502431182622122174c4c50fb90b9630b82b58a720a0c0038bf2854316041df4297866211540938ce4850f1c6c097891684ff0e14322423b9752045c5be4137818e04dc303423984ee30fc11d801715ed07562ac81d48433133422e41d981ca02541f189e0839b059c18b41a7862a27f20cfc60307c216ea07fc101012203fa0b6c3150919054e282850709f20274005c129024e04b2003c00b02b6001a0a0c205054a054c0a0415b8ff609a20a9cc2702ba0ad2082c11102a6041428483a882a7044407a410d83b2054c0df40df839a0a5a012c16b054a0092044c7eb143a23e2012c169043202ac11f400b8112067c0d38007001604343d881a7000e022406f800b004904361e78459134d037e0038089033e15d418a848d058e2adc2ad85b68113067c0038089079e11641bd4089833e001c2ba8263163200641c28a93037200140d3816d011204340ad843f0d020a9c0b28c4909120c1428284f901be086c29f865f0f620b6c11c40df81be118420c416d833e001c0b68b19152606e4086c225059a0434062416d800e067c2ba82630112152c58c801906be0e14153855d087e056e1f6845f04fd0226003819f0aea098c2d7857504c6152c10c8503050e10fc22f81f709f21224243816d02b608dc1848623070a0222143c2c705420b92131c3cb0baa0c4c2dc82871ad611fc1d0424b859a114210dc51104c50866283821904362b320cfc007034e2e7c0cf400b87960ba421e83110496002a1a3c225053a059454c809309490b8e14d858304120afc173419f868e067c171436b82661ec21afc21b05f50d1e003817f87962c64189801902fd067e0d38cde833b08240cf88c903390cd61ee8b10865704ac0938416834f185c0d342db889631cc52840899682043c5dc8088834f001c5108a4f000e288455183d281e714c419a40d787960c4400585b301ad001e00380f305b6069c04c800701e60b6c19583a702ca312424481b706d6043c28281ce865703cc0d3800705b605942448507199a0bec19584c70ef21a6c09a875e8657250c46d81350dc5069e00380f3034e0b6e002828f854a05040ae8205184e07740cc819704ee1932131c5130a2a21aa12cc4c9098a1eda0d3c007034e12d416d41a7840612d4079800718ce2a4c148821b05f633341d181ae81e703cc12c81a701320dbc07941a781e6069c12cc90b04d1069e0798007096a31545498c2b05b617ec079410781aa0e0a079c1a7020e070400280f310a224ac3478691103215d42c1892f04b2235a079c1a7020e001c0028539068e14441028a8f13f620bc4fe81610a0e28d418281dd184e063401d8197033232d462c8291050603cc0df8383197a1b82083c1a7020e07162c08818820f069c25a8007020e) (q (ReplayFast.packedGroup 6 0x2d400388f50e1204ea015c2690382003c28a805d000e03ac1068241008e32a403a843b00560a84399402b8a2a14f433481fb0cbe17dc2b9820d195200ac1558c2900be0b5a03ac515001e001c02380eb041a32a402e8269048201d2023c05d001e09a40758241041a1454003804680eb02a45074047971a23d2012ccdd12ad003e02e804301121454003853d001e01d452e80250186131c47e865f194a02fa012c04700ba003c03a85150112001c29e865f089620bc012808b02760442045c05d00ea022428a80070a7a197c023800f004a03f432e8c310bee32940998cdd038a1f4c0458822804b010c52e882f0266080c28a853d0cd207ec32f85f7100622bc0128572808f01d4044800f00ba028402380a50186001c28a853d0cbe329426380bf99ba29a2052ca5d0186131c47e40a180ba003c03a854f0a2a0224003853d0cba30c441785bf165a028405f80fd014a208c51584cd103a14c431686c708fa0c3418e815906bd02fe0998088814b145405240a18a9e20bc59685bf14ba145429e865d186204cc4018573029e1b1c4c6824b148e264a045cc29097e28aa044c0070a2a01740078075011202840a481ad144614f432f84c70bee1d3c10881af15ce02fc04541af898e1d3c41e8771186e12fc14441ad80ba011c044414980ba01d4044882f022202c40558b61061a08e2088c169047e04442838a7a8277027c05880ab036a0fda088c169047e26842838a02817f10dc34540a1887a103a044c075001e001c0448a5d0a2a14ec32f8ca50141022e00384c7035e27a43b34089838a0174007807514ba1454003808b01fa022429e865f0cba32942258631186202fc088867d088204ec3168cdd060a2f7a09dc7fb18ce27f44fd830d0676141427c87530791044625e8cdd0fca18943f140bf91de23c405f806e8117003c4178075086e1a04003851514ba14f432f865d194a17dc6188089011604442b2860d0f9e2242088c4bf017e0b743b0408b886e0f94088808b0cf9044626580bf099a33743f385310c5a11f4241831d142d02fe3ef88f904361f52045c44103a2033a03ac08b001e044405f80750a2a001c29e866903f6197461885810f7e082c5154111838a022a05fc45506f60f3c2968af30662152c14b84b90655022e03a826906d501d6134807480cf10d4344400f801e0186021805c808f05940a44025829e12ba007c111040602fc012805d0222003c14380470a2a001c29e865f0896131c530872b00ce2eb46394047898e287447e400f822202fc0128007001e011c2e789fb13fa058440c882f040a11e42ba81dd072e063460a888d097a1fdc41483b91029011e143805c801f145429e865f194a15cc643802b029e175436385150a7a19742f7820d008e070432f8ca513f627f441782050a4e11e41bb81dd184e06dc53e8c0d072e2f0404582f3182a04ec030800e822304441348a4e822302fc28a80070a7a197c2b9814f098e13142468269060a0b6c3c140678a2a001c29e865d0c5619940f284c714c21cc40338724817f017405f811106320e8c0d6824119a9044605f81110b02206452740bf82220094003805d056a131c05f8133101d02fe18c862d087a145429e865f05d204cc397881d102e11ec10c83d91046195c05f87d285d30c645d18590856b044401284c502661fe2088c515000e14f432f8ca50ae6321c0a7809f02220a3e4f085050911044601280070ae6053c28a853d0cbe3294643809f06b61314088813312b5044628a8025098a001c2b9814f0d8e14f432f8ca5190e027c1ad865d022204cc4b68965051711ec1ec80ca8223145401280070ae6053c29e865f194a321c04f835b086a2f1c12681030222145429e865f0bee0a2c2628133114d044621a8111049909062ca831a81ef317c07b40a1898e02820a8c26b073e0e242298a2881431c8c66e876280870bec0b28ce8804b00940508515000e14ec332865d03ca18ac147815108ba131c3b1875f0086019c182862d035d06d61828b6082a30b9405040b5816a09dc120402581420174012828700e902860da8007056a145429d865d0c5619940f2865f089602843f087db0fbe31cc03383050c5a1f9a050c5150a76197433281e50cbe32946438a5b029e00ac26386c719ba028446b88ed0d0e23cc23d832702a2032a15ac2b5098a1f74263831913fa1c8a15ac0070a2a14ec33281e50cbe329432e8c8714b6027c0a7835b0d8e321c01584c7098a235434288e111ca11ec19380cb0142054624f83db0bce04ec0a842638996184c56041b580ba001c0da8263050f0f2c21542638a2a14ec32f82e9194a337446f41b595460dfa00dc01b040a057c14f81b4849b0f7c4c440a5841a2e32039c54d086629ca02ec0a500ba11d4426405d80e6093402e80c3014a105a061ca930876319c1cf826b003a030c1c4405d85ca14e4417824d02c22a0402e424d814a0ad425183110d7d02960038515014a14ec33481fb0cba30c432f85f700e60ad418b824d068e0d74624830504c60a1c37a864307c1098e0b2848908fe2a4c62483c704c6327c25242878b0210ec1e68a8906f20a1a1aec0a508590d1e0528073072210b2126c317000e1454052853b0cbe112c36a8347049a23d21a3c2b5014a1db418b8165091a0c644734317856a001c28a80a50a76197c65280eb190e) (ReplayFast.packedGroup 6 0x11f4083417b84f6007a0b8c2c1040d04fe363802a810713e45e783c880ef0874213813e805700ac0bd826906d601da015c02b069a020a015c19f02da05ec003819b03fa00ac10a8171060a07844b8897712420c9c2058a9112d5078626289170266273a0b8c59d0a76085433281e102e225c409988ea82e313144ea89511846273a015c1fd0336067c0b6817b0106090c0058007042e12342ce853b0cca07940f0865f0bee3294182823512f622ac3fe896312ee23ac4908d890346083c23d8359064e028c015849f02e2079a11acafd060a167429d866503c2197c652858f098a26d44ea895111a20d6419381a3071a027c2d1864b180d085e0fe819f08720a843df4075886a01d20fec269001605ec003819b0b3a067c0b680770912123429d865d0c5619940f2865f0bee0c7c1e48217086a191c03a810303fa2eba10bc099047608d410b423b84b2131426487a1186a1ea203ac11300e908d6263878309761e2210bc97312ce30d44af419b810612240cf816d091a13fc0cd4215935604cc48042138de203e20fec2af075a0a3461b84bf01d5067e134819e838f0fdc44b81c683c70e0c244419f801616ba079c17d01e5066e1ee830f0926022618f830f011105ee104817a82bb05742c8417b810605ec67082c5003d066624484ff0ab905ee136808282ef02a427688410a7505960548ae319b9058e2c2827308e1057653a827e8107003c041848d0912277c1048cb508fe169c01a8363064105562ad84708107003c24686c7041205b45498181010609ec0cb404b80960bba091c73d19ba1c9205dc3c913dd02ae38583750ddd01e6474891506ea241a035c09f149901561eb88b48087010c436851d1105010e28f8521135d00463d1806512c1002e005829d042e0044556815503f90046021823a801700440058043179208ea021cae7001500fe01d81da8023002c133823b04ea05dc2ba84d70c81002e0058c990016097411d400b801600fc021823b042a099c0918165066e1224633823d0aaa11fc24080ab002202ea021c165001608ec0fe8055007e048c1338aad033e12246248c67074e01ac02185050ab6090c05d8b690d26024403c828f17a90156005823b04ce08f201fc12302ca0152005c00b0086048c01f8c488017010c005815c821f117c0878b5882bb048c0b2819f18ce066a0a0c31d0915002e0b2800a81071a4c0cc400b810633a400540838246067c2968489189214146228b108017048c0cf848906ee058c13b819f00aa319c1338575091213e40058c490d2612042d385050a96080c06d8b37080220d404e8083046a0bc2091c12302ba078c64c814082bb09740a0c12302c61ef40ae82a50425048e09182670281023e047834f0ced048e13c81630f79036e0918125025902ae0558acb02f6036a0a2ccd5155d00fe0b2826709ea00fc10a852f00aa0512123cb4315fe2cf45988885169d08e62e98b6482ab05540a841638472091c0028bf281b714d410a816309a2036c09583b3145e0074180841e80f3118c03c428f824604ac08540118022025c070849309d604ac2c6428780d6030a123c27504ce003a11dc2e503c609e413a800f0f7a09d40f182790476059400787ed091211fc30b848d05a209dc0cf833b17362ffc5fc8287069e032458f423f848e1c543c6423b8c2e08ec10b829d152605460dc808d02463172074c15101d22c3a11ec1650912141c11e41e384ea08fc14e82d1051e078a0cdca9300b2066a147c5590a910a2600787bc835f06bc3dc428797f22fec1a58bfe848f231c48782ab10fd066e0c0819a848322ac032875c847f0594620423984ea003a0f1c00f03c50866098812f1219084e1028a3c84171c4c09986d683ff15f42a341fb8a9a2bba0f1c7ed17c1071657286ca836f0cec1e140b181621c620dac719098a1bba0d7c4c713a506b64d189d10a32110c4db41a9988a20d20b4c2f108ed01360f1804c82a303bc0768b5c82932d5408c8ba8816b02d40a4835106a62ca20a4cb2506aa306a074c0e9162904ee5ff82470659045e4b0897d089225a2088cd630f81030e21e83a4817f2ca40768b92816b301460183571641020e1cc8372809b020c0ff8d13009902c626386a480472e5427888bb128d00860118021165d02960c28338814304645ce408b97d62edc24b8bf681130f245e9863e80eb0f7c12682f701e90186288851311f501762898a8c805706a415640258a5e084a007c061001e0094075805d00561fcc50e8866808f19ac08b81a280570094007885d04d20eea012c02b004a003c03a80c3082d009602e8043001e0094263804700eb0714015405f86b61c5c26f402b80ba010c012800f00561f1c50e88628057003c012802a808f1d0438f8a090e8500ae09987c3143a210a012c36f001e09a420b400f80ba010c007802b02a2011a007c00f01d6011c28a800700be15cc29e865f0cd232940fd80750396132457a8025170e25ea03ac00f01d608340038515005632a404f8573029e011c054828f0f2d011e030804680bf00ac007896e808f003c01580eb0a2a001c29e820d1952027c32f8ca514b6053c023836b06b6337450740478eda287447a835b11cd00ae007851500ba001c134802b054a05a405a81110b7e027c05580b116c20c14023853d0cbe19a42fb844b03f612bc1fb88b0808f)))) (q (q (ReplayFast.packedGroup 6 0xc01080f718be0b442de40f78de203ec2ed83e7051d00860b3800b0506064c07b82128013115c549800b04060b4c65b820919c2162c2358a4b02ce058c092812b025213640bd8059030a18b4206802118e2002412340218666279433f8b5b004206ba0afc661166a197a089c2a70ab9041623f848a81770da43774069886e01a451b828c80d301a405d8157037209ac05d816704460a340898104817701a421b848918ce141c27c8481037202ec0898a37020b04ac0624069886e0a7c082829f086e15342ae8205044a0e040af829f03ba07540348870844b08cc14f8225075108ce1198437053e0412119c00b03a107ee14d841c83f30824163801e83432d7424b8b5681e303ac2ba881901e1017607580f1000e198432e8c310cca0794287800f01d606842e78161027e00ac35b86ab099a29fc24d805d08820c8c11986b0834311ec2e786b682e313a40c8848715b60c04156416b8a0a12142014081810207ec0b586f301020a04569879303ae151a0b5c57b010302044c880070016200c0ac88630ae6053c670800e810326440ac88630a2a2b4c3c9800b100605ac4578171000e15cc040853d029e197c2fb864311e2316c21b8987021206841d7417193222b4c0e5879282d705644c88ad30f2605c4007415982b2264c56980fd0f2505660fc88af15a61e4c4c78991000a143c33086650cba13140f28c3112aa05644c6847b099a29fc148849b08820aa4191865102d608ce508828c82d72b4c3c9898112fe12ec089816b124d05660028661043a2b4c3c9829f0a9e14cc363862d08fa17340ac823304ee0fb44c08425130d07e60fc823511e2263c4c88005048a264c51384bf04710916217823511e2264426582391326263c262895515ce2634122892700ba282c4c04239855e0a4211ac58315a620643c941fb8b8223c20fcc00b1005075e27c89fa81172ed424c808a813b049404e801c83a711f4425409b841a026c64341cf95621bf204bc0bd0172025c1fe41cb82c204fa0d7cb670ad906a61eb80a9052505960e5891300e604cc4e44073835e07e426c8165053e01cc154858103ae10ec22c82350259059603982a90396244c46582ab055e220c4eb8459004901ce0fc8073053e33242c089d3098a074a039c073132e06a412888ca80e701cc2c08439199501ce2c0823902ca265c21c83bf1196073c4138073194209244df41cf9196132c0e785e50346027c2d189e1137e0f8c08481151749073e6188d3d19b6040c08489bf13b60f7c0e784410ad2275a0b2ca811296002c413825111960a7c2a780a90b0207ec59689bf12ea0f5c183816507ea220c31086510c5e2afc4e942518152329c2f285eb1a7a07a466d8103021226fc2278c9d135d09264f682a4847308142ec421b960e15720fcc2050b02139c1e681d792ea13144e941d3987625d20e5c583103206ba0d4c00b104d02d60d480b48393111c128807c813b1414283809c83830d0c19f4179886e074a0a5c1c90471016e009805a823304645a540a584ce1cd203ac5250a8d011e23e85250149010603a8041008e1dda046c29b058215e417340418082236403bc583103101060238777008203f449d4047898e24da020c041126a05e40238b1710a6010438280771272001429e865f194a08c404f80a912460234526891a811b131449b4077808e2c5c1f84047808e2274020870500ee19640a5854f053e24dc262808d1235052e0e5877680ef0ac4429814f008e22742a780770eee0a7c64c8939027e02365968133126501de04682b110a60aa40a78047113a07040eb8489029613e403b408d808e22741588853043a0aa40a7808d03af156464b8939000a04fc4668133088228a4499404780821c1415781d7008e15920ebc041126a05e62668936808f011c33d407580161fba020c17d08fa27ec429817909ae24ec28d893709961ddc020889d111e0acc4f140418d8e053c316830510a601045d8892300161fbc106863680831ddc363862d123600e403280411246002c3f786f103ad0106363862d0082317c1118aab1236153c49b847d1526098461580750a1624c429283751272001c5a8417980161fbc0bc8939000e2954553857310a505e60bc893b0c6a2364292800b0fde11f455384ab10a605bc10682490be2329410d404783ea07e402342db8a7a198416d42dd92a6237415788a285b714444a642d796f61d2a168c2a7058b088c062404d870a014c1ca4021811e17b433b84650042013215ac94b12a613344a7403f808200fa156c34106cd0a960848a5284bb097419e40c394ea02e45e98ac4806f030c01b82868057175401542a18c1200aa14ec35b00550a5e69c82308523001461b424d91ba23dc486891311fe093448c423b97a600741d989ed044208ea0ffc52903fd0a3e35286ef017a1be40388a00851b2a4c633829084ff1334075417d8a6605f43164217815210a410b417d82fa0bd202fc05f027d09e61bb8afd090d09de243848900820eca139c0a91335099e054879883932cbc2e981c916d9097653a82fe84b329d41d0424d8a2e0c9c2238324847b0d94310401b8036007211dc3e9100d08d627b855c842f04242fe42158cbe32942fb8046841f20bc15341fd814e21ca0f3c4350499006600c841a83c328c451d41378a4204da0cfc3dd1675066e00583c4820f) (q (ReplayFast.packedGroup 6 0x231c45c830702f2229a03ac48f113e01d456f88b7067e0c9c1408be880eb011c01380810d8a002c3e980a713ee0c144fe805d8eaa131c4614047808e009c04080a9029e0174462857b004e020424683050c02325c5de405d804e010e040800b000e05dc3e94027804e231444f800b0fa6010c41b851500a2230425a853b0cbe32945208a950539014600583130fa5010e0218bb10b9e2962021c027118a001444f88c1008622dc13c8a5e8087009c46282a118be006412740278af6009c021804f8ce21b12026c0a715c2026c2f28495166501260f08a790102299445b404780161f4a021c8b703c2227c2bd8c9918be20dc02388c1064e002c3e980430bca183a021c8b7106e031c29085ef0c5604dc20882a90882010c4fa827d047d011e03a80470d8d010e2a4857f025e225201acc99118900ce1c5813e805b01a41c4401381e21af401680130006010c024800300a1004e01686bd0026000c02740138d5a1aec09f84c9002500b635e80350d5a00b401981e10d76000c551825b009900d601a86bb00060c6431680070d6e2aec32e8c3100921af412d8ce701d500d635e857b04de29e435880030d6a00d454e86090d6e13e407584cd0a8e07240c781b0805b00b400186b4805b1af435583c1005a1aec2bd80270d6200d40e4827f0d6d00b6355850f08de00b40998a970d5211141b886b280a303c435e804f94f2010a024c6b501d6297435780f10d7a1aec287853f0cbe112c2638695105e27f418281c70a9a10dc2ae81330b061aa2019ca7900662bb419486ac80871abc35a855f04b6010c024857b0d6218f42258c73060a18b424686b702e203ac1de84cd0391012635d8049009b1adc003827f1199012635d86b10f0a18b2021c6af0d62157c12d86b50d5607ac333804319221aea021c1eb0cf201f426580870d6e18ec1de8a56806b11f429284890c5a15ec17a818500e900ce02e86ba805b132434a401382c21a52001c003086615bc0018203005a004c2198453019d004e0a68012805b0f7c17c401384060e12004c2bf0592003a001c0090b0200d4043804f006a2c0c2c0803500f212240268051040602dc04180130c96010c001832105da00b404788310a7200cc004800b014202ac06084b70c9233dc066834f16122c340248b00819b0c8c41281b310aa031c1d840c1892e0c9c0d08b0501da2092055c041069e2c2458284970155020e01a8079091216040438083016f325c464408380a200d40268079008600cc00988310406192c0018083010e00b40478041069e02dc0e78701092e2c6a05bc051006a013403c80430026080c32580b70007033409380028107023c10180350026021c04183270dd602de04f80330cfd020e028809f0406004c019867f104900b604780790086080c026864b006a20c4009803300a200240168087018213ec06680e9016e038c04180df182d038e19386ea81bf10245c740cd98e220c407281ff0a52038a05bc0e90e061314374408f806a20c4028808f010e0cfc606408f806a021c01a80790912013441880130066014400482030b020cfc06084fb016e31c4552800b08e219bc2a1855b073a13f40d7808f022a054426c80df09c5030600980090b02002c05040b7806a20c4028833f16ed02ae4d6899f06ea2572041c6df0dc60dd436c407998f200d2026c0350b0216a201ac00906f6020c1018035009a004c055800b006602f433f812f0242049c03c80cd040e01c2026c203009a00d40058013006600242c080b7009e02f437c8b08816f160410180090026002c01a804d036a03bc02780bd16f102ae0558718806b080c09f81610016004c0048581006a028602780bc810700245cc40738db605dc3554035800e1604009800908e210e40108b7c802b09c414440138b0200d402184f90a8600d4021800900a2160400a84f90a0e11c42ad801308720dec019820300e604fc246818d193e03e4080827b04e2020c134815081070484093812d0fda17b2039c1670069010e1008488806b00d424382030b020024238843900a201b4019800b0de203e409080cc806b00242c08471040610e40288c590ab600cc23c84f908fe120423e84850a860cec1e18a25006a002c0c782eb04e2003c42c892d127e1fd402181a8806b03fc00e403380a2002410185810066122424684ff0a0e13e401a804f06e500ce004858102aa0584101802f016e064c01980fb0242046a019c051006616040c8800b016e064c630800908e210e40b082eb040600bc0c389e501821bc44f9862d090e0cec0838083001e01cc5da80f7092e028453840f782322e8205bc0510012080c2c085db0912123423f8035019211b419040658222019408b405180120f3c1bd4021801610c2004c00b1526002453b80510b8a2a040f881b908b21364363862d15e207340a781830322063c1848125025604a45e282c5001e01ec3da871d0dae1aec2e586c88013116410183870b0204ac001812500122a4c0058269037200840b184d901ee138c05b81690d060a9c28380c481ef094c2c08a93040609a40dc800b024a04ac09484d90006138c05b8169189a0a9c00780c50a0e122407b848682c71604549820304d206e4004800b0872315462f812502560b4410d402188ae080c1348a930372002400583870d8e18b4043817d02ce003c092812b0252) (ReplayFast.packedGroup 6 0x2a44163859f003e00dc526401f947e162c65b84dd008a007c2468487192a00440b5406b81021e3c3ca877507a61e42032c141027d017e0b08a8a80b709ec00a4059898e21d202bc057026204bc48140578da204cc3834045858e15e42ad82e6807f0b2c29783ab004900ce29e865f194a00fc118806b006500fe29e865f194a362450e88ac8067001c29e865f194a362445e84c5114900be0b08046803300bc4e380331282078401789c7006625044c5800b103600fc43c80450e1a2b7c4d28a1b013e0062022c02f138e262c005881b007e21e41068a6514f2269201fc02f1932271a017c02f0066250450e898b007e028c1b6870c807f00fc003857310f200cc4a0823103ea19a429e85110c4e03cc4e0403f806601cc4a04033806600fc33889c6807f011401f87ac808b131c4e2403f8016206c0198a1d1316058402f40338016206c3868033138e00fc48480a300ae150432f8ca50c1e068c022887880af00cc00389c6808b0af445f403f825e1c32019c70d14f22694019898b0016206c64c8ab910f100ce01989bd02621c32019ca7915e22c0c4d289c1064e1c3443c80c7007d00be005881a804700d45de80a080330a0402b8100802b02c400a80770dad005600181330e2500460b0801104f60052009c1ad0cb60592008c193046e29d40ba832f007a000c00080bd090e025c2ab855b002211f427c8603033e06141328ab700b1004623e8193036e004c05f8007166d00060c98001046e02f41fd848500b6000c01e80b901260cbc53a809f1786006418a8485063205840c98c2b0bd2063c0c280230a5614bc2ba868104ba016427182d90ad605241238007017600440b28b3700ea03b403c4023985600bc3468059048609544ee813b1472001407a8023035a118c647402f9856079c0178405071e0162017c4630bd2097429b824304da095409d8247170a001c0328c8f05b9006618a83190a62006402c82df05c100b60a6802c805307ec0148209005e160c07384e9019218b2017c209003e049c03d40298412160c2718029033a0df426c4029841200cc169820918a22e040dd804515da00bc0148187176a01b41638aeb05320d845f9849717cd01b60c382090b0613a41b084d90115011607385db041200ce0418196805305940038bd716962f3430f81df008a1d5c3db85df0bba06ac6a585a500fe2ed40c38bb3006600a201fc1d903822e22011c0170fe900760118161003a0384044848c803b0074011863f034e0e0a00ec50713fe00fc10f8221014e0074185806c814f087c10e882f03b60814086403f843e0874417803e814308ac01a409b8432082a04ac5750016152c21f8112811f00142a040838586020c0a181808107061c363407d80fa29d419d407d866a02f203cc32703822e2404a8b7680eb2c4c5938409164501ce0a78046801b01cc0068075098e0ada03ac79d0f4d01ce3d284c718fd003622384450952003202cc00b0505013e034843d04b2293418c814480271b8c009804317050136304813e8027002c00986e5009a1b2c2c184c50db2287426386db0d360a8c011813c809b0b4c00181c4809717fc643402d805a0e12020c0a907ae04243f485930691008e2a88818802f01440258c9900b201cc00b85cf02c20a7c10281dd0736170a00bc30500e60c6418e830d173608742a78003057a01a4016828d00f2008c00b81d302f9005e00b80e101a60102011c04f0cba30c432f844b194a001404f8b7f145a2fbc493892b009a249200bc00505b61974618822d0006144403c8017099a28744954017802e158c220802318a608ea02cc05900e709a404c405980a2012c10e848708fa11fc2468c67005a27f402c818f030635ac66b83a50242156c63740598f02331a020c2290082016400282db0cbe112c039865302b204d446b4059928a237409a86e48097326402e804b0c5a12340a7805900ea1dfa02cc00705b6197c6528d891142131c3a8404b80ba02640258485029e0c1464c805d153a01e402c8075000e2d7c26388a080eb32645a2404b860a2a4c64c805d037a08a43638ce1054e02641c58c67063201e403a81f100fa0e6c1cc819909b6012c138805903862d3400282b480b31d445248774809706bc05e8bdb00b22dcc597814b1616095c33f804a80fb1b1c2e1407992a62874497407580ea01e44518a1d113501e61168517055e085432c804f056901d646e8a1d11ad017654981bf0a4d01460f9804300ee003c42c404f800a1982026c4bd00dd01260bb8080806b00d42c18819005500d601a881d0b9e00aa01ac035000e2084015804382c2283201ac0431042003c2478043006a208455d865d186219940f288230fca00ac07584cd093a29fc2628239186e05bc3fc8027055201a45ec853512b1010e3388a630fc900d607e802b85fa1cba013c03500161f4c5de802700562314024804e8057009c021802b02c20172021c03500a220da01ac0350086009c510882a8087001446085110a7a197c65280430102002c3e9804d029e02a4118404d804e011e2ea813e8087010c0138c99118a001400587d3154605b4460814f0a220a5a021c00b0fa6009c1b6881e804f011c01380431189011e02380871181011e2e08895008e009c040889f091e01d40058c990fa620dc52d8bbd0bd607a433886c503fa01341178673116e))) (q (q (ReplayFast.packedGroup 6 0x344ec89cd003a26cc1618887005a146c541801907ca10dc019401d800a2b1c467401186de003e00287bc800f001400381fb000a04c402d400d800a003c00a800d00422452007c005000604c44e6400d800a04cc003c00313990016027804d0022003401c8007011e197c6528005029e00dc118811d16a9001e003800e8023072c006c36f009d001e17182c3009e007437f801f009e012400e802f001a013c0238d7d029e001c005853900ce161c5188071013e00446b78b1902be2d2c0488241033e0a12006c04f003a0db400f83b7009e0074003853b0cbe3294023814f062a0124017800b196e057401183bd0f7e0034543402f858600ba027c07f009e00dc1218051029e2812027c053009e000c04082c300d5014e027839280a3011c00e404f809e02a401b404f860600de03f800b006e000c1618a6e806f002c01b8a4e805f00bc00e404981ae007201bc17f003900d6067801880670d240d181030bca165c085402d910e233c15989d8805703542098146803b01a400e847d19be003a013c43700310076001801d000e150432e8c310cbe112c007800b00260194244848702ae32dc2c5814f060a33cc265802b004e00641de80070a82199c0f684690882014c182802d140a293c1f58399019d00b600385410cbe112c007839307ee10c408e827b169500ae024802a804f01a444b808100de089a00ec00f06de00da00cc0030032014402b40198ce2014400c890700a2002c3f18a1d00da003c4828007098a131c4718767003a00b45d882a100c2053c019401980a2002c09980351376003c047804f003208540138059143a020202cc9b9001613140168964809f0144039402d801200b40278319149a02cc1434051858601442e080771101014600f805100ee001c04480590e890146005807705fa1cb200bc03b00fe0144121800b004a017c26380170e49017e00b80ea80a3020c003805f001e09d402885150a7a026432f8ca5010e131c075808999c615ca043c7250246296c6438775029e027c5d8829c81072e6c03fc00b002501960b3806480d704cc0364069803e01ca031c003008714bc021805f803e003a021c04300be10dc087828c8087010c02fc52309f227ec3de40438a4614b44c280430a560594297850d09f216e402f892d129e018c23d820d143e186a02fc5230a5a2614021852b02ca14bc27c8489090e0cfc02f830511920fbc31081e90c5601a4035886d076a26ca035c327193630345dd84430922069443b4069935221f44dd828b1399018e2dc88588087148c00588090a5a204c29787cb0a56059428684f903ae121c075830508f62b3c0358211041202343eb401f803e008613d81f8803f007c010800b017a001c5be4021803e01dc010401f8af2206400f403b807615ec2d6818f0a9100ee2bd84e3010e19bc26c401b994a329a009c05d0013004c14f83a90011004e28389fa801300240098a8f043a153c13b847f0a0a0a7c4fe820502c2077401d801b01c213ba009c009151e01dc2e7804313fa149c10289fb02c2309c28284f908fe066c14f81dd067600ec20f8127156900264fd815b001211f403c8013053e01dc001804313fa09a41028161060a0dbc03481dd031a119c003824d035a0b52009c5070012193c081829f000600d44fe8269040a0584182836f00d207740408063133a18a40f7811e8013141c23e84f90a0a074403c854f151e000c56b807f0aae15ec06784d9059200240c0801280ff11f452280798aea27ec28384f900f201ee166812c80f30a7c1d440758aea01d2036c06d00e619bc47b40738aea2064012800e80db29ac0b08003010223e403c844711da1114477844100e623dc036800f0a6a04fc2ea84370bc60484319407980e6081447b806d11e623e428b80030102098c449407391ea010c511406d91ea173c5114055804a003c0b280550e96131c44340558016009400785750a9601b402a8305091a121c0a7847900e6296c2f2807b01960f5c3de80790f5501ee182848d029e296c2f2848708f201b4263800b004a003c2ba854b019613241eb8979138601e6034820f190901ce005860480db00c4012800f15150156035820d0c0200c4012800f00a901ae0058025001e181202ac273098e099a01fc125018900962ba8c970a5e0b3c0128129007e31340c48cd10d0500fe16780250252049422f803f09862a4c29785750376000c505806d02fa00c42748c4b04d6319c5e98c8304be12342448271060a303c04e8b39013e015400a876f026a1eca02ac00700d62b7402a83f280db00fc2618031000614bc5ba8b1901ba0b3c0128c8308be175404a4031806201b42288461024e211a018c06d00620dbc039801f00060db4551857518be11340b683150016315458c80db02a6004430181870186003c04d403180620dbc2ba8003189500c6036857518be00c4551831502da0d0456d857509ba01d609c8172806301d42ba836f000601b41e884e109ae152c04c803118be0214240848707f21222018c031016901d603a836f00da01c42ba80db023501d60ca8c5f06de2b9c19d800307a201d41a2809880eb0c7c0c7836f003e01cc03a80f9091203441e440758006063c09f809a80e719b4036c523003e14bc00784f9153a1ef2022c48900060644625403780060e3a00fc01f062a000c18c838e803f) (ReplayFast.packedGroup 4 0xac20a4037807e00042b385610572155c1e880368053122406c8382802b0e3c029400194f20f7401e80410086005400183fd000200a40294043807a0aec18780ad049e0106020803f03c50106048818b057600f601f83fb007a122c08284f9090211f404280af00f900f6020809107f600f45b54041807e0e0c1fd8486807f29e406b81a7001d00e6005800c80330f9400c4037802e3232006c007098e004c0064031898e001a016c077001d0096099802c802f005c01b807f0049005e03c8003006200e42ba803f0a0e13a400b81910911005e01c8ae7002e092c14a403f952606e402082cd007d01062ba807a802f02d400b4039801219bc020808d0071010600184dd00ea00c60188042806f19bc003800b00ba00dc263800c806f01740208575098e008400f803100c600dc0fb404180ba00e65738054806f00cc031800b00a2286c020801d08b60062004c00b0011001e0018037000e04cc01c40578452004a002c0050e8d0056002801480a7001404d4051800a0292027c00505ad01360028164809300141334047800a226201cc005122900de00289cc806700143cc402f800a1eca016c0050edd008e00287c0804300143ad401f800a1d2a00ec0050f4500360028734800f01dc00287bd0006001400580eb002209cc4cd8007119e)) (q (ReplayFast.packedGroup 3 0x1401c8003006200cc10b802e800b005c00240098006002400a8007098e002c009800d0066007400f802e802b09d40048007098e01dc010801d006600340288ac68013005c0018007098e002403b868d006600740178023004e111c13a800d00a2108464e84bd047900260018007098e002400a401f81522b1c09980468003000c015802d007200040148001003e00c4019401f8a9e00ac14d8407004e00e4012804b0062007a015c031002900a60188048804b0af40188003002b00940174001800215c418f80010572159c01f8a790ac2155c00a8029090a011401b853111a600fc0008c5f0ac200a42a983dd0832) (ReplayFast.packedGroup 2 0x3b0016004c0088001001e09a4000c00100ae00e2000c039045200240bf8001000a000c0138007098e00cc0108051003619d4006804d0d8e2854316400d899a123c00c800114fe1784220804f0b6200d2001c0090002000c01880208007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24144 : (runProg 6 (evenMask 217) (s24144,get4 s24144 0) p24144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h44 h46 h54 h64 h78 h79 h84 h108 h114 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u50 := (R u114 Z2560 114)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s24144 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5374,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1208 u20 20) u56 56),Z6040,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z7799 u44 44) u108 108),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3610⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z5499 u117 117),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u84 Z1440 84),Z6428,(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u121 (R u114 Z2542 114) 121),(R Z4405 u117 117)⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z5624,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u65 Z1701 65),Z6731,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2959 121),Z4871⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5754,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1902,(R (R Z7184 u44 44) u108 108),Z1902,Z1902⟩,(R u126 (R u120 Z3304 120) 126),Z5258⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5401,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1277 121),Z6128,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,(R Z7852 u116 116),Z2310,Z2310⟩,Z3707⟩,⟨⟨(R u14 Z446 14),(R Z5528 u117 117),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R u126 Z1539 126),Z6492,(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2651,Z4775⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5662,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1760,(R (R Z6859 u44 44) u108 108),Z1760,Z1760⟩,(R u57 Z3034 57),Z5194⟩,⟨⟨Z1023,(R Z5792 u117 117),Z1023,Z1023⟩,⟨(R Z1973 u118 118),(R (R Z7360 u28 28) u116 116),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3359,(R Z5281 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5432,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1340 u122 122),Z6216,(R Z1340 u122 122),(R Z1340 u122 122)⟩,Z2401,Z3762⟩,⟨⟨(R Z491 u78 78),Z5567,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1583,(R (R Z6564 u28 28) u116 116),Z1583,Z1583⟩,(R u54 Z2729 54),Z4803⟩,⟨⟨(R u1 Z825 1),Z5686,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z6980 u116 116),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z5212⟩,⟨⟨Z1076,Z5831,Z1076,Z1076⟩,⟨Z2041,(R (R (R Z7628 u44 44) u108 108) u116 116),Z2041,Z2041⟩,Z3458,Z5312⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5464,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1391,Z6292,Z1391,Z1391⟩,(R u79 Z2446 79),Z3860⟩,⟨⟨Z535,Z5599,Z535,Z535⟩,⟨(R Z1653 u80 80),(R Z6648 u116 116),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u120 (R (R Z2925 u116 116) u118 118) 120),Z4842⟩,⟨⟨(R u114 (R u84 Z903 84) 114),Z5723,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1851,Z7061,Z1851,Z1851⟩,Z3231,Z5236⟩,⟨⟨(R u7 Z1135 7),Z5968,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),(R (R (R Z7737 u28 28) u44 44) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3548,Z5343⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5380,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z6060,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2207,(R (R Z7823 u44 44) u108 108),Z2207,Z2207⟩,Z3619⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z5505 u117 117),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6444 u116 116),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R (R (R u114 Z2608 114) u116 116) u118 118) u122 122),(R Z4453 u117 117)⟩,⟨⟨(R u14 Z609 14),Z5631,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u114 Z1741 114),Z6742,(R u114 Z1741 114),(R u114 Z1741 114)⟩,(R u121 Z2963 121),(R Z4879 u117 117)⟩,⟨⟨(R u84 Z1001 84),Z5766,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R Z7274 u44 44) u108 108),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,Z3318,Z5263⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5411,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1288,Z6160,Z1288,Z1288⟩,Z2342,Z3715⟩,⟨⟨(R u14 Z459 14),(R Z5538 u117 117),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1553,Z6508,Z1553,Z1553⟩,(R Z2660 u116 116),Z4786⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5667,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1787,(R (R (R Z6879 u44 44) u108 108) u116 116),Z1787,Z1787⟩,(R u121 Z3048 121),Z5198⟩,⟨⟨Z1038,Z5800,Z1038,Z1038⟩,⟨(R u7 Z1981 7),(R (R (R Z7393 u44 44) u108 108) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3382,(R Z5288 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5436,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1363 u28 28),Z6240,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2413,Z3793⟩,⟨⟨Z509,(R Z5577 u117 117),Z509,Z509⟩,⟨(R u79 Z1591 79),Z6580,(R u79 Z1591 79),(R u79 Z1591 79)⟩,(R u62 (R u54 Z2792 54) 62),Z4824⟩,⟨⟨(R u65 Z847 65),(R Z5698 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,(R (R (R Z6997 u28 28) u44 44) u108 108),Z1822,Z1822⟩,(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z5218 u117 117)⟩,⟨⟨Z1088,Z5845,Z1088,Z1088⟩,⟨Z2067,(R Z7641 u116 116),Z2067,Z2067⟩,Z3488,(R Z5323 u117 117)⟩⟩,⟨⟨⟨Z292,Z5472,Z292,Z292⟩,⟨Z1423,(R Z6364 u28 28),Z1423,Z1423⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3864⟩,⟨⟨(R u16 Z547 16),Z5606,(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R Z1657 u80 80),Z6664,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u120 (R (R Z2930 u116 116) u118 118) 120),Z4850⟩,⟨⟨(R u114 Z908 114),Z5730,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z7091 u44 44) u108 108),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R (R Z3235 u61 61) u64 64),Z5240⟩,⟨⟨(R u7 Z1145 7),Z5988,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2125 121),(R (R Z7752 u28 28) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3566,(R Z5348 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5386 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1248 57),Z6080,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2214 u44 44),Z7831,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3647⟩,⟨⟨(R u65 Z415 65),Z5511,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1475,Z6460,Z1475,Z1475⟩,Z2617,Z4475⟩,⟨⟨(R u79 Z641 79),(R Z5643 u117 117),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1749,(R Z6754 u28 28),Z1749,Z1749⟩,(R u57 Z3020 57),(R Z4885 u117 117)⟩,⟨⟨(R u84 Z1008 84),Z5772,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1951,(R (R Z7287 u44 44) u108 108),Z1951,Z1951⟩,Z3326,Z5269⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5420,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6184,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2347,Z3735⟩,⟨⟨Z480,(R Z5547 u117 117),Z480,Z480⟩,⟨Z1560,(R Z6528 u116 116),Z1560,Z1560⟩,(R Z2664 u116 116),Z4790⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z5672,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1791,(R (R Z6913 u44 44) u108 108),Z1791,Z1791⟩,(R u121 Z3058 121),Z5203⟩,⟨⟨Z1047,Z5810,Z1047,Z1047⟩,⟨(R u7 Z1990 7),(R Z7520 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3388,(R Z5294 u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5444,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1372,(R Z6256 u28 28),Z1372,Z1372⟩,Z2430,Z3823⟩,⟨⟨(R u79 Z520 79),(R Z5583 u117 117),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R Z1601 u87 87),(R Z6596 u116 116),(R Z1601 u87 87),(R Z1601 u87 87)⟩,Z2839,Z4830⟩,⟨⟨(R (R Z887 u20 20) u50 50),(R Z5704 u117 117),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1830,(R Z7025 u116 116),Z1830,Z1830⟩,(R u126 Z3195 126),Z5223⟩,⟨⟨Z1108,Z5852,Z1108,Z1108⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z7682 u44 44) u108 108),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z3501,Z5330⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),Z5481,(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,⟨(R u84 Z1428 84),Z6380,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R (R Z2503 u80 80) u108 108),Z3880⟩,⟨⟨Z575,Z5610,Z575,Z575⟩,⟨(R u1 Z1672 1),(R Z6684 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2945 57),Z4860⟩,⟨⟨(R Z938 u20 20),Z5737,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1873,(R (R Z7124 u44 44) u108 108),Z1873,Z1873⟩,Z3260,Z5246⟩,⟨⟨Z1182,Z6004,Z1182,Z1182⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z7759 u28 28) u44 44) u108 108),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3574,Z5358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5393 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1270 121),Z6104,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2238 u108 108),(R (R Z7843 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3663⟩,⟨⟨(R u65 Z424 65),Z5519,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1499,Z6476,Z1499,Z1499⟩,Z2632,Z4771⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z5652,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R u114 Z1755 114),(R (R Z6775 u44 44) u108 108),(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R u57 Z3030 57),(R Z4899 u117 117)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z5782,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1961,(R (R Z7349 u44 44) u108 108),Z1961,Z1961⟩,Z3351,Z5275⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5426,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1336 u122 122),Z6200,(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R u126 Z2386 126),Z3756⟩,⟨⟨(R Z487 u78 78),Z5559,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1577 u15 15),(R Z6548 u28 28),(R Z1577 u15 15),(R Z1577 u15 15)⟩,(R (R (R Z2689 u20 20) u50 50) u56 56),(R Z4795 u117 117)⟩,⟨⟨Z811,Z5678,Z811,Z811⟩,⟨(R (R Z1813 u67 67) u103 103),(R (R Z6955 u44 44) u108 108),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,Z3071,Z5208⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5819 u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u7 Z1996 7),(R (R Z7601 u44 44) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3427,Z5305⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z5452,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1384,Z6272,Z1384,Z1384⟩,(R u79 Z2437 79),Z3840⟩,⟨⟨(R u79 Z526 79),Z5589,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1633,Z6628,Z1633,Z1633⟩,(R (R (R Z2877 u87 87) u103 103) u117 117),Z4838⟩,⟨⟨(R u114 Z897 114),Z5716,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1839 u44 44),(R Z7043 u28 28),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u126 Z3203 126),(R Z5231 u117 117)⟩,⟨⟨(R Z1126 u118 118),(R Z5871 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2095 57),(R Z7696 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3521,Z5339⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5487,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1435 84),Z6408,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2507,Z3885⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z5616,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u65 Z1694 65),(R Z6712 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2955 121),Z4866⟩,⟨⟨Z943,(R Z5748 u117 117),Z943,Z943⟩,⟨Z1888,(R (R Z7159 u44 44) u108 108),Z1888,Z1888⟩,(R u126 Z3294 126),Z5251⟩,⟨⟨(R (R Z1204 u20 20) u56 56),Z6020,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z2171,(R (R Z7778 u44 44) u108 108),Z2171,Z2171⟩,Z3593,Z5366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5375,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1219 84),Z6048,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2187 u122 122),(R (R Z7808 u44 44) u108 108),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3613⟩,⟨⟨(R u7 Z340 7),Z5501,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1443,Z6432,Z1443,Z1443⟩,(R u121 Z2547 121),(R Z4407 u117 117)⟩,⟨⟨Z599,Z5625,Z599,Z599⟩,⟨(R u65 Z1704 65),Z6732,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2960 121),(R Z4872 u117 117)⟩,⟨⟨(R u84 Z997 84),(R Z5757 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1919 u69 69) u103 103),(R (R (R Z7253 u28 28) u44 44) u108 108),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u126 (R u120 Z3305 120) 126),Z5259⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5402,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1279 121),Z6136,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2316 u46 46) u61 61),Z3708⟩,⟨⟨(R u14 Z452 14),Z5530,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u126 Z1541 126),(R Z6496 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2652,(R Z4780 u117 117)⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5663,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1765,(R (R Z6865 u44 44) u108 108),Z1765,Z1765⟩,(R u121 Z3045 121),Z5195⟩,⟨⟨Z1025,Z5794,Z1025,Z1025⟩,⟨(R Z1974 u118 118),Z7363,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3372,Z5283⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5433,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1341,Z6224,Z1341,Z1341⟩,Z2402,Z3763⟩,⟨⟨(R Z492 u78 78),(R Z5568 u117 117),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u79 Z1585 79),(R Z6568 u28 28),(R u79 Z1585 79),(R u79 Z1585 79)⟩,Z2735,(R Z4809 u117 117)⟩,⟨⟨(R u65 Z840 65),(R Z5689 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,(R (R Z6988 u44 44) u108 108),Z1818,Z1818⟩,(R (R (R Z3118 u108 108) u116 116) u122 122),Z5213⟩,⟨⟨Z1077,(R Z5833 u117 117),Z1077,Z1077⟩,⟨Z2052,(R Z7630 u116 116),Z2052,Z2052⟩,Z3469,Z5314⟩⟩,⟨⟨⟨Z247,Z5466,Z247,Z247⟩,⟨Z1392,Z6352,Z1392,Z1392⟩,(R Z2448 u103 103),Z3861⟩,⟨⟨(R u79 Z538 79),Z5600,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1654,Z6652,Z1654,Z1654⟩,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z4845 u117 117)⟩,⟨⟨(R u84 Z904 84),Z5724,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1857,(R (R Z7064 u44 44) u108 108),Z1857,Z1857⟩,(R (R Z3232 u61 61) u64 64),Z5237⟩,⟨⟨(R u7 Z1137 7),Z5976,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),(R (R Z7739 u28 28) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3550,Z5344⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5381,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1235,Z6068,Z1235,Z1235⟩,⟨(R Z2210 u44 44),(R (R Z7827 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3620⟩,⟨⟨Z387,Z5508,Z387,Z387⟩,⟨(R (R Z1470 u30 30) u61 61),Z6448,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R (R u114 Z2611 114) u118 118) u122 122),(R Z4455 u117 117)⟩,⟨⟨(R Z625 u15 15),(R Z5634 u117 117),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1743,(R (R Z6744 u44 44) u108 108),Z1743,Z1743⟩,(R (R u121 Z2964 121) u122 122),Z4881⟩,⟨⟨(R u84 Z1002 84),Z5767,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1924,Z7275,Z1924,Z1924⟩,Z3319,Z5266⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5413 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6168,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2344,Z3716⟩,⟨⟨Z469,Z5541,Z469,Z469⟩,⟨Z1554,Z6512,Z1554,Z1554⟩,(R Z2661 u116 116),Z4787⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5668 u117 117),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1788,Z6892,Z1788,Z1788⟩,(R u121 Z3055 121),Z5199⟩,⟨⟨Z1041,Z5801,Z1041,Z1041⟩,⟨(R u7 Z1984 7),(R (R Z7508 u44 44) u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3384,Z5290⟩⟩,⟨⟨⟨Z141,Z5438,Z141,Z141⟩,⟨(R Z1364 u28 28),Z6244,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2415,Z3799⟩,⟨⟨(R Z514 u15 15),Z5579,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1592,Z6584,Z1592,Z1592⟩,Z2825,Z4826⟩,⟨⟨(R u65 Z849 65),Z5700,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1824,(R (R Z6999 u28 28) u116 116),Z1824,Z1824⟩,(R u126 (R u121 Z3151 121) 126),Z5220⟩,⟨⟨(R u54 Z1089 54),Z5846,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u120 Z2068 120),(R (R (R Z7648 u28 28) u44 44) u108 108),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3491,Z5325⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),Z5476,(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨Z1424,Z6368,Z1424,Z1424⟩,Z2482,Z3866⟩,⟨⟨Z548,Z5607,Z548,Z548⟩,⟨(R Z1658 u80 80),(R Z6668 u116 116),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u57 Z2939 57),Z4854⟩,⟨⟨(R u114 Z909 114),Z5731,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z7103 u44 44) u108 108),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,Z3254,Z5242⟩,⟨⟨(R u7 Z1146 7),(R Z5992 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),(R Z7753 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3569,Z5351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5388,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1254 57),Z6092,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2235,(R (R Z7837 u44 44) u108 108),Z2235,Z2235⟩,Z3649⟩,⟨⟨(R u65 Z418 65),Z5513,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1495,Z6464,Z1495,Z1495⟩,Z2619,Z4595⟩,⟨⟨Z644,Z5645,Z644,Z644⟩,⟨(R u114 Z1750 114),(R (R Z6760 u44 44) u108 108),(R u114 Z1750 114),(R u114 Z1750 114)⟩,(R u57 Z3021 57),Z4887⟩,⟨⟨(R u84 Z1010 84),Z5773,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1954,(R (R (R Z7288 u44 44) u108 108) u116 116),Z1954,Z1954⟩,Z3333,Z5270⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5421,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1322,Z6188,Z1322,Z1322⟩,(R u126 Z2377 126),Z3737⟩,⟨⟨Z481,Z5550,Z481,Z481⟩,⟨Z1566,Z6532,Z1566,Z1566⟩,Z2665,Z4791⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z5673,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1793,Z6923,Z1793,Z1793⟩,(R u121 Z3059 121),(R Z5204 u117 117)⟩,⟨⟨Z1049,(R Z5812 u117 117),Z1049,Z1049⟩,⟨(R u7 Z1992 7),(R (R Z7529 u28 28) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3390,Z5296⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5445,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1373,Z6260,Z1373,Z1373⟩,(R u79 Z2431 79),Z3830⟩,⟨⟨Z522,Z5586,Z522,Z522⟩,⟨Z1606,Z6600,Z1606,Z1606⟩,Z2840,Z4833⟩,⟨⟨(R u84 Z891 84),Z5707,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1831,(R (R Z7031 u44 44) u108 108),Z1831,Z1831⟩,(R u126 Z3198 126),Z5224⟩,⟨⟨Z1114,(R Z5864 u117 117),Z1114,Z1114⟩,⟨Z2083,(R (R (R Z7683 u44 44) u108 108) u116 116),Z2083,Z2083⟩,Z3503,Z5333⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z5483,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u84 Z1429 84),Z6392,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R Z2504 u80 80),Z3881⟩,⟨⟨Z580,Z5612,Z580,Z580⟩,⟨(R u1 Z1674 1),Z6688,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u57 Z2947 57),Z4861⟩,⟨⟨(R Z940 u20 20),(R Z5743 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1874,(R (R (R Z7133 u28 28) u44 44) u108 108),Z1874,Z1874⟩,(R u126 Z3291 126),Z5247⟩,⟨⟨Z1184,Z6008,Z1184,Z1184⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3575,(R Z5359 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5396,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1271 121),Z6116,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2239 u108 108),(R (R (R Z7844 u44 44) u108 108) u116 116),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3689⟩,⟨⟨(R u65 Z430 65),Z5522,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1530 126),(R (R Z6480 u44 44) u108 108),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2634,Z4772⟩,⟨⟨(R u14 Z657 14),Z5654,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1756,Z6812,Z1756,Z1756⟩,(R u57 Z3031 57),(R Z4900 u117 117)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z5784 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1963,(R Z7351 u116 116),Z1963,Z1963⟩,Z3353,Z5277⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5427 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1337 u122 122),Z6204,(R Z1337 u122 122),(R Z1337 u122 122)⟩,(R u126 Z2388 126),Z3758⟩,⟨⟨(R Z488 u78 78),Z5561,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1578 u15 15),(R Z6552 u28 28),(R Z1578 u15 15),(R Z1578 u15 15)⟩,(R u54 Z2720 54),Z4797⟩,⟨⟨(R u1 Z814 1),Z5679,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z6957 u116 116),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),Z5209⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5821,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u7 Z1997 7),(R (R Z7614 u44 44) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3428,Z5306⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5455,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1388,Z6276,Z1388,Z1388⟩,Z2439,Z3854⟩,⟨⟨Z529,(R Z5594 u117 117),Z529,Z529⟩,⟨Z1637,Z6632,Z1637,Z1637⟩,(R u120 Z2912 120),Z4839⟩,⟨⟨(R u114 Z899 114),Z5718,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R Z1842 u44 44),(R (R Z7049 u44 44) u108 108),(R Z1842 u44 44),(R Z1842 u44 44)⟩,(R u126 Z3209 126),Z5233⟩,⟨⟨(R Z1127 u118 118),Z5956,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2097 57),(R (R Z7701 u44 44) u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3545,Z5340⟩⟩,⟨⟨⟨(R u16 (R u7 Z336 7) 16),(R Z5490 u117 117),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u84 Z1437 84),(R Z6412 u28 28),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u57 Z2518 57),Z3886⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z5620,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u65 Z1695 65),Z6713,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2956 121),Z4867⟩,⟨⟨(R u84 Z945 84),(R Z5749 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1894,(R (R Z7163 u44 44) u108 108),Z1894,Z1894⟩,(R u126 (R u120 Z3301 120) 126),Z5253⟩,⟨⟨(R (R Z1205 u20 20) u56 56),(R Z6024 u116 116),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2180,(R (R Z7787 u44 44) u108 108),Z2180,Z2180⟩,Z3595,(R Z5369 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5377,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z6052,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R (R Z7813 u44 44) u108 108) u116 116),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,Z3615⟩,⟨⟨(R u7 Z341 7),Z5502,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1461,(R (R Z6436 u44 44) u108 108),Z1461,Z1461⟩,(R u114 Z2596 114),Z4427⟩,⟨⟨(R u14 Z605 14),(R Z5628 u117 117),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1712,Z6735,Z1712,Z1712⟩,(R u121 Z2961 121),Z4875⟩,⟨⟨(R u84 Z998 84),Z5759,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R Z7261 u44 44) u108 108),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,(R u126 Z3306 126),Z5260⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5408 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1280 121),Z6144,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2318 u46 46) u61 61),Z3710⟩,⟨⟨(R u14 Z453 14),Z5534,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u126 Z1544 126),Z6500,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2657,Z4782⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5664,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1770,(R (R Z6874 u44 44) u108 108),Z1770,Z1770⟩,(R u121 Z3046 121),Z5196⟩,⟨⟨Z1027,Z5795,Z1027,Z1027⟩,⟨(R Z1975 u118 118),(R (R Z7366 u44 44) u108 108),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3373,Z5284⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5434,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1355,(R Z6228 u116 116),Z1355,Z1355⟩,Z2404,Z3784⟩,⟨⟨Z493,Z5570,Z493,Z493⟩,⟨Z1586,Z6572,Z1586,Z1586⟩,(R u62 (R u54 Z2780 54) 62),Z4819⟩,⟨⟨(R u65 Z843 65),Z5691,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,(R Z6990 u116 116),Z1819,Z1819⟩,(R (R Z3119 u116 116) u122 122),Z5214⟩,⟨⟨Z1079,(R Z5834 u117 117),Z1079,Z1079⟩,⟨(R Z2053 u56 56),Z7631,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3471,Z5317⟩⟩,⟨⟨⟨(R u14 Z267 14),Z5468,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1393,Z6356,Z1393,Z1393⟩,Z2454,Z3862⟩,⟨⟨(R Z543 u67 67),Z5603,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R Z1655 u80 80),Z6656,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u120 (R (R Z2927 u116 116) u118 118) 120),Z4847⟩,⟨⟨(R u114 (R u84 Z905 84) 114),Z5725,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨(R (R Z1865 u108 108) u116 116),Z7083,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,(R (R Z3233 u61 61) u64 64),Z5238⟩,⟨⟨(R u7 Z1141 7),Z5980,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2121 121),(R (R (R Z7744 u28 28) u44 44) u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3563,Z5345⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5382,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 Z1239 57),Z6072,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2212 u44 44),(R (R (R Z7828 u44 44) u108 108) u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3642⟩,⟨⟨(R u1 Z389 1),Z5509,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6452,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R (R (R (R u114 Z2612 114) u116 116) u118 118) u122 122),Z4467⟩,⟨⟨(R u79 Z637 79),Z5636,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u114 Z1744 114),Z6745,(R u114 Z1744 114),(R u114 Z1744 114)⟩,Z3018,Z4882⟩,⟨⟨(R u84 Z1004 84),Z5769,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u54 Z1927 54),Z7280,(R u54 Z1927 54),(R u54 Z1927 54)⟩,Z3321,Z5267⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5414 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6172,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2345,Z3722⟩,⟨⟨Z470,Z5543,Z470,Z470⟩,⟨Z1555,Z6516,Z1555,Z1555⟩,(R Z2662 u116 116),Z4788⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z5670,(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨Z1789,Z6894,Z1789,Z1789⟩,(R u121 Z3056 121),Z5200⟩,⟨⟨Z1044,(R Z5807 u117 117),Z1044,Z1044⟩,⟨(R u7 Z1986 7),(R Z7510 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3385,Z5291⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5439 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1365 u28 28),Z6248,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R Z2425 u15 15),Z3820⟩,⟨⟨(R Z515 u15 15),Z5580,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u79 Z1595 79),(R (R Z6588 u44 44) u108 108),(R u79 Z1595 79),(R u79 Z1595 79)⟩,Z2836,Z4828⟩,⟨⟨(R u65 Z856 65),Z5701,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1825,(R Z7000 u28 28),Z1825,Z1825⟩,(R u126 (R u121 Z3156 121) 126),Z5221⟩,⟨⟨Z1103,(R Z5848 u117 117),Z1103,Z1103⟩,⟨(R u120 Z2070 120),(R (R Z7650 u28 28) u116 116),(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3498,Z5326⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),Z5479,(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨(R u84 Z1425 84),Z6372,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R Z2501 u108 108),Z3868⟩,⟨⟨(R u16 Z551 16),Z5608,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1659,Z6672,Z1659,Z1659⟩,(R u57 Z2940 57),(R Z4855 u117 117)⟩,⟨⟨(R u114 Z910 114),Z5733,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R (R Z1870 u108 108) u116 116),Z7107,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,Z3258,(R Z5243 u117 117)⟩,⟨⟨(R u7 Z1148 7),Z5996,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),(R (R (R Z7755 u28 28) u44 44) u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3570,Z5353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5389,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1265 121),(R Z6096 u116 116),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2236 u108 108),(R (R (R Z7838 u44 44) u108 108) u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3656⟩,⟨⟨(R u65 Z421 65),Z5514,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1496,Z6468,Z1496,Z1496⟩,Z2620,Z4768⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R Z5648 u117 117),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨(R u114 Z1752 114),(R Z6762 u116 116),(R u114 Z1752 114),(R u114 Z1752 114)⟩,(R u57 Z3022 57),Z4888⟩,⟨⟨(R u84 Z1013 84),(R Z5779 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1955,Z7325,Z1955,Z1955⟩,Z3337,Z5272⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5423,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1326,Z6192,Z1326,Z1326⟩,(R u126 Z2380 126),Z3739⟩,⟨⟨Z482,Z5551,Z482,Z482⟩,⟨Z1568,(R Z6536 u28 28),Z1568,Z1568⟩,Z2674,Z4792⟩,⟨⟨(R u16 Z777 16),Z5675,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1799,Z6925,Z1799,Z1799⟩,(R u121 Z3060 121),Z5206⟩,⟨⟨Z1054,(R Z5813 u117 117),Z1054,Z1054⟩,⟨(R u7 Z1993 7),(R (R (R Z7593 u28 28) u44 44) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3422,Z5297⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5449,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1374,Z6264,Z1374,Z1374⟩,Z2433,Z3833⟩,⟨⟨Z523,Z5587,Z523,Z523⟩,⟨(R u16 Z1614 16),Z6604,(R u16 Z1614 16),(R u16 Z1614 16)⟩,(R Z2848 u56 56),(R Z4834 u117 117)⟩,⟨⟨(R u84 Z892 84),Z5710,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1834,(R (R (R Z7032 u44 44) u108 108) u116 116),Z1834,Z1834⟩,(R u126 Z3199 126),Z5228⟩,⟨⟨(R Z1124 u118 118),(R Z5865 u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2086 57),(R (R (R Z7693 u28 28) u44 44) u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3505,(R Z5336 u117 117)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z5484 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1431 84),Z6400,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R Z2505 u80 80) u108 108),Z3882⟩,⟨⟨Z586,(R Z5613 u117 117),Z586,Z586⟩,⟨(R u65 Z1689 65),(R Z6704 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4863⟩,⟨⟨(R Z941 u20 20),Z5745,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1879,(R (R Z7141 u44 44) u108 108),Z1879,Z1879⟩,(R u126 (R u120 Z3292 120) 126),Z5248⟩,⟨⟨Z1196,Z6012,Z1196,Z1196⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R Z7765 u28 28) u44 44) u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3589,Z5361⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5398,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 Z1274 121),Z6120,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2240 u108 108),(R (R (R Z7849 u44 44) u108 108) u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3691⟩,⟨⟨Z436,Z5523,Z436,Z436⟩,⟨(R u126 Z1533 126),Z6484,(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2635,Z4773⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z5656,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨(R u114 Z1757 114),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R u57 Z3032 57),Z4903⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5789,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1968,(R Z7355 u28 28),Z1968,Z1968⟩,Z3355,Z5278⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5429,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1338 u122 122),Z6208,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R u126 Z2391 126),Z3759⟩,⟨⟨(R Z489 u78 78),(R Z5562 u117 117),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1580,(R (R (R Z6556 u28 28) u44 44) u108 108),Z1580,Z1580⟩,(R u54 Z2722 54),Z4798⟩,⟨⟨(R u1 Z817 1),Z5680,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1815 u67 67),(R (R Z6967 u44 44) u108 108),(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z5210⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z5822,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2030,Z7615,Z2030,Z2030⟩,Z3443,(R Z5308 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5460 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1389,(R (R Z6280 u44 44) u108 108),Z1389,Z1389⟩,(R u79 Z2440 79),Z3858⟩,⟨⟨(R u79 Z531 79),Z5596,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1643,Z6636,Z1643,Z1643⟩,(R u120 Z2914 120),Z4840⟩,⟨⟨(R u84 Z901 84),Z5720,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1845,(R Z7051 u116 116),Z1845,Z1845⟩,(R u126 (R (R Z3210 u118 118) u122 122) 126),Z5234⟩,⟨⟨(R Z1128 u118 118),Z5960,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2112 121),(R (R Z7727 u44 44) u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3546,Z5341⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5492,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1438 84),Z6416,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u121 (R u114 Z2535 114) 121),Z4319⟩,⟨⟨(R Z596 u108 108),(R Z5621 u117 117),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u65 Z1698 65),Z6715,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2957 121),Z4868⟩,⟨⟨(R u84 Z952 84),Z5752,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1895,(R (R (R Z7168 u44 44) u108 108) u116 116),Z1895,Z1895⟩,(R u126 Z3302 126),(R Z5254 u117 117)⟩,⟨⟨(R Z1206 u56 56),Z6028,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z7791 u44 44) u108 108),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3596,Z5372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5378 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u120 Z1223 120),Z6056,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2189,(R (R Z7819 u44 44) u108 108),Z2189,Z2189⟩,Z3616⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z5504 u117 117),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1464,Z6440,Z1464,Z1464⟩,(R (R (R (R u114 Z2607 114) u116 116) u118 118) u122 122),Z4431⟩,⟨⟨(R u14 Z606 14),Z5630,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1723,(R Z6738 u28 28),Z1723,Z1723⟩,(R u121 Z2962 121),Z4876⟩,⟨⟨(R u84 Z999 84),Z5761,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z7272,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,Z3317,Z5261⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5410,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1282,Z6148,Z1282,Z1282⟩,(R (R Z2320 u46 46) u61 61),Z3713⟩,⟨⟨Z456,Z5535,Z456,Z456⟩,⟨(R Z1547 u78 78),Z6504,(R Z1547 u78 78),(R Z1547 u78 78)⟩,Z2658,Z4783⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5665,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1773,(R (R Z6878 u44 44) u108 108),Z1773,Z1773⟩,(R u121 Z3047 121),Z5197⟩,⟨⟨Z1032,(R Z5798 u117 117),Z1032,Z1032⟩,⟨(R Z1976 u118 118),(R (R Z7392 u44 44) u108 108),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3375,Z5285⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5435,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1358,Z6232,Z1358,Z1358⟩,Z2407,Z3789⟩,⟨⟨Z503,Z5571,Z503,Z503⟩,⟨(R u79 Z1589 79),Z6576,(R u79 Z1589 79),(R u79 Z1589 79)⟩,(R u62 (R u54 Z2781 54) 62),(R Z4822 u117 117)⟩,⟨⟨(R u65 Z845 65),Z5692,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1821,(R Z6994 u28 28),Z1821,Z1821⟩,(R (R Z3120 u108 108) u122 122),Z5215⟩,⟨⟨Z1082,Z5837,Z1082,Z1082⟩,⟨(R Z2055 u56 56),(R (R Z7639 u44 44) u108 108),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3472,Z5320⟩⟩,⟨⟨⟨Z270,(R Z5469 u117 117),Z270,Z270⟩,⟨(R u84 Z1422 84),Z6360,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u16 Z2463 16),Z3863⟩,⟨⟨Z546,(R Z5604 u117 117),Z546,Z546⟩,⟨(R Z1656 u80 80),(R (R Z6660 u44 44) u108 108),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u120 (R Z2928 u118 118) 120),Z4849⟩,⟨⟨(R u114 (R u84 Z906 84) 114),(R Z5728 u117 117),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨(R Z1867 u116 116),Z7084,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R (R Z3234 u61 61) u64 64),Z5239⟩,⟨⟨(R u7 Z1143 7),Z5984,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2123 121),(R (R (R Z7750 u28 28) u44 44) u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3564,Z5347⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5383,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u57 Z1242 57),Z6076,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2213 u44 44),(R Z7830 u116 116),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3645⟩,⟨⟨(R u1 Z398 1),Z5510,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6456 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2613,Z4473⟩,⟨⟨(R u79 Z638 79),Z5637,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u114 Z1746 114),(R Z6746 u116 116),(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u57 Z3019 57),Z4884⟩,⟨⟨(R u84 Z1007 84),(R Z5770 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u54 Z1934 54),(R Z7281 u116 116),(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z3322,Z5268⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5418,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6180,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2346,Z3733⟩,⟨⟨Z476,Z5544,Z476,Z476⟩,⟨Z1557,Z6524,Z1557,Z1557⟩,(R Z2663 u116 116),Z4789⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z5671,(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1790,(R (R Z6897 u44 44) u108 108),Z1790,Z1790⟩,(R u121 Z3057 121),Z5201⟩,⟨⟨Z1046,Z5809,Z1046,Z1046⟩,⟨(R u7 Z1987 7),(R (R Z7518 u44 44) u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3386,Z5293⟩⟩,⟨⟨⟨Z163,Z5441,Z163,Z163⟩,⟨Z1370,Z6252,Z1370,Z1370⟩,Z2428,Z3821⟩,⟨⟨(R Z516 u15 15),(R Z5582 u117 117),(R Z516 u15 15),(R Z516 u15 15)⟩,⟨(R u79 Z1598 79),Z6592,(R u79 Z1598 79),(R u79 Z1598 79)⟩,Z2837,Z4829⟩,⟨⟨Z864,(R Z5703 u117 117),Z864,Z864⟩,⟨Z1828,(R (R Z7005 u44 44) u108 108),Z1828,Z1828⟩,(R u126 (R u121 Z3157 121) 126),Z5222⟩,⟨⟨Z1105,(R Z5849 u117 117),Z1105,Z1105⟩,⟨(R u120 Z2073 120),(R Z7651 u28 28),(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3500,Z5327⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5480,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1427,Z6376,Z1427,Z1427⟩,(R (R Z2502 u80 80) u108 108),Z3875⟩,⟨⟨(R u16 Z557 16),Z5609,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u1 Z1666 1),Z6680,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2941 57),Z4857⟩,⟨⟨Z917,(R Z5734 u117 117),Z917,Z917⟩,⟨Z1871,(R (R Z7114 u44 44) u108 108),Z1871,Z1871⟩,Z3259,Z5245⟩,⟨⟨(R u7 Z1149 7),Z6000,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z7757 u28 28) u116 116),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3572,Z5354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5390,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1268 121),Z6100,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2237 u108 108),(R Z7840 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3658⟩,⟨⟨(R u65 Z422 65),(R Z5517 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1498,Z6472,Z1498,Z1498⟩,Z2623,Z4769⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R Z5649 u117 117),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R u114 Z1754 114),Z6772,(R u114 Z1754 114),(R u114 Z1754 114)⟩,(R u57 Z3029 57),(R Z4894 u117 117)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5781,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1957,Z7346,Z1957,Z1957⟩,Z3341,(R Z5273 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5424,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1328,(R Z6196 u28 28),Z1328,Z1328⟩,(R u126 Z2382 126),Z3754⟩,⟨⟨Z486,Z5552,Z486,Z486⟩,⟨(R Z1574 u15 15),(R Z6544 u28 28),(R Z1574 u15 15),(R Z1574 u15 15)⟩,(R (R (R Z2688 u20 20) u50 50) u56 56),Z4794⟩,⟨⟨(R u16 (R Z783 u15 15) 16),(R Z5676 u117 117),(R u16 (R Z783 u15 15) 16),(R u16 (R Z783 u15 15) 16)⟩,⟨Z1805,(R (R Z6928 u44 44) u108 108),Z1805,Z1805⟩,Z3069,Z5207⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5816,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u7 Z1995 7),(R Z7596 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3425,(R Z5303 u117 117)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5450 u117 117),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1375,Z6268,Z1375,Z1375⟩,(R u79 Z2434 79),Z3835⟩,⟨⟨(R u79 Z525 79),Z5588,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6620,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u120 Z2856 120),Z4836⟩,⟨⟨(R u114 (R u84 Z894 84) 114),(R Z5713 u117 117),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨Z1837,Z7040,Z1837,Z1837⟩,(R u126 Z3202 126),Z5230⟩,⟨⟨(R Z1125 u118 118),Z5868,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2089 57),(R (R Z7695 u28 28) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3519,Z5338⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),Z5486,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u84 Z1434 84),Z6404,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R (R Z2506 u80 80) u108 108),Z3883⟩,⟨⟨(R Z593 u80 80),Z5615,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u65 Z1692 65),Z6708,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2954 121),(R Z4864 u117 117)⟩,⟨⟨(R Z942 u20 20),Z5746,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1885,(R (R Z7154 u44 44) u108 108),Z1885,Z1885⟩,(R u126 Z3293 126),Z5249⟩,⟨⟨(R Z1203 u20 20),(R (R Z6016 u44 44) u108 108),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z7768 u28 28) u116 116),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3591,Z5362⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5399 u117 117),Z35,Z35⟩,⟨(R u121 Z1276 121),Z6124,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2241,(R (R Z7850 u44 44) u108 108),Z2241,Z2241⟩,Z3696⟩,⟨⟨Z440,Z5525,Z440,Z440⟩,⟨(R u126 Z1535 126),(R Z6488 u116 116),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2637,Z4774⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z5659 u117 117),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R u114 Z1758 114),(R (R Z6852 u44 44) u108 108),(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R u57 Z3033 57),Z5193⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z5791,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1971 u118 118),(R (R (R Z7358 u28 28) u44 44) u108 108),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3357,Z5280⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5430,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1339 u122 122),Z6212,(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R Z2396 u78 78),Z3760⟩,⟨⟨Z490,Z5565,Z490,Z490⟩,⟨(R u79 Z1582 79),(R Z6560 u28 28),(R u79 Z1582 79),(R u79 Z1582 79)⟩,(R u54 Z2723 54),Z4800⟩,⟨⟨(R u1 Z823 1),Z5685,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1816 u67 67) u103 103),(R (R Z6978 u44 44) u108 108),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z5211⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5830,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z2035,(R (R Z7627 u44 44) u108 108),Z2035,Z2035⟩,Z3445,(R Z5309 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5463,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1390,Z6284,Z1390,Z1390⟩,(R u79 Z2443 79),Z3859⟩,⟨⟨(R u79 Z532 79),Z5598,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1650,Z6644,Z1650,Z1650⟩,(R u120 Z2924 120),Z4841⟩,⟨⟨(R u84 Z902 84),(R Z5721 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1848,Z7059,Z1848,Z1848⟩,Z3211,Z5235⟩,⟨⟨(R u7 Z1132 7),Z5964,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),(R (R (R Z7728 u44 44) u108 108) u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3547,Z5342⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5493,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1439,Z6424,Z1439,Z1439⟩,(R u121 (R u114 Z2541 114) 121),Z4371⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z5623,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u65 Z1700 65),(R (R Z6727 u44 44) u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2958 121),Z4869⟩,⟨⟨Z958,Z5753,Z958,Z958⟩,⟨Z1897,Z7181,Z1897,Z1897⟩,(R u126 Z3303 126),Z5256⟩,⟨⟨(R (R Z1207 u20 20) u56 56),Z6036,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R (R Z7792 u44 44) u108 108) u116 116),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,Z3609,Z5373⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24144 ok24144)
