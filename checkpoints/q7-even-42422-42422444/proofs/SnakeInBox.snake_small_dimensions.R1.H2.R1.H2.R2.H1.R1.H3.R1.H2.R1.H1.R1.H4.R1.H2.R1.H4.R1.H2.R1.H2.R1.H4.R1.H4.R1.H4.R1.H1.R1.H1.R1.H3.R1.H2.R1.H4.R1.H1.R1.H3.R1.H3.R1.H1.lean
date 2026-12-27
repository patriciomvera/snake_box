import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s32757 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293515) (lf 57349) (lf 57349)) (node (lf 12013887651) (lf 12080185396) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 1026937269984591930) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 828743704692031500) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1188989885118226438) (lf 1105931) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 32438747504683) (lf 139652339056726) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698537163) (lf 1144030862041055308) (lf 14698537163) (lf 14698537163)) (node (lf 17181769904) (lf 6051225691885624573972) (lf 17181769904) (lf 17181769904))) (node (node (lf 14026940557) (lf 1026915282100977708) (lf 14026940557) (lf 14026940557)) (node (lf 12953460881) (lf 819749695282135084) (lf 12953460881) (lf 12953460881)) (node (lf 14295916741) (lf 1103503966308384816) (lf 14295916741) (lf 14295916741)) (node (lf 140753864720572) (lf 8191246163922941165590) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 8043492070650799079562) (lf 136347495530507) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416639157) (lf 9150611980239078457396) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701915) (lf 7305604282303086018568) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293467) (lf 8560145030894435418160) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (node (lf 15369412773) (lf 119858981978166) (lf 15369412773) (lf 15369412773)) (node (lf 55531042086981) (lf 981890277923422272) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608643271) (lf 7674521151578461880332) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 81000834017446539126980612) (lf 12214951990) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 8412490002516081475612) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 8412724220483030745172) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 7231916391796985692180) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 1116991671687872523) (lf 14161191059) (lf 14161191059)) (node (lf 819754100241744018) (lf 9371810775139363586092) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14430134471) (lf 1103509465343000646) (lf 14430134471) (lf 14430134471)) (node (lf 2105593) (lf 882806692369694746) (lf 2105593) (lf 2105593))) (node (node (lf 846763051944411276) (lf 1144031961552699403) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559197) (lf 8486367065097252634678) (lf 12953559197) (lf 12953559197)) (node (lf 123710025162911) (lf 8191102041038283653128) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227943) (lf 107764488454212) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483101701) (lf 3457383) (lf 2483101701) (lf 2483101701)) (node (lf 12282355879) (lf 119859653066816) (lf 12282355879) (lf 12282355879)) (node (lf 56630687899719) (lf 9371900858127027437632) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738633) (lf 7305658327697637818380) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 385031) (lf 14630469643) (lf 385031) (lf 385031)) (node (lf 3288719399) (lf 1116978477548388380) (lf 3288719399) (lf 3288719399)) (node (lf 101553310987325458780586000) (lf 1103463281693196296) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800631) (lf 8191246162823429537812) (lf 8523800631) (lf 8523800631))) (node (node (lf 99516339626117) (lf 9060286522) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 9150611975841031946284) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15034138836) (lf 7674476113383164837896) (lf 15034138836) (lf 15034138836)) (node (lf 3383707) (lf 8191246171619522560036) (lf 3383707) (lf 3383707))) (node (node (lf 6375858207) (lf 1117019160485757030) (lf 6375858207) (lf 6375858207)) (node (lf 106115691372703) (lf 8412679167994082541622) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843297) (lf 891813890416492552) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 8191246185913173721150) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 13221666949) (lf 13221666949)) (node (lf 11879620745) (lf 14630469708) (lf 11879620745) (lf 11879620745)) (node (lf 40136939708425) (lf 136347495530568) (lf 40136939708425) (lf 40136939708425)) (node (lf 1654954) (lf 8191210129628363997196) (lf 1654954) (lf 1654954))) (node (node (lf 1695903) (lf 85765799510027) (lf 1695903) (lf 1695903)) (node (lf 35737416622125) (lf 8043744272225569259548) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107586579) (lf 1103489670777962516) (lf 6107586579) (lf 6107586579)) (node (lf 206716307161192) (lf 8560036930209727168534) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 819742003734659206) (lf 963875879145439243) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091735) (lf 963869282075738164) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245001371) (lf 8559955857719852957704) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 7305793449980110340134) (lf 3293455) (lf 3293455))) (node (node (lf 10625756967207314882576) (lf 139648446742556) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 106115691389105) (lf 1026926274868150330) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789635) (lf 8191246156226359771144) (lf 15369789635) (lf 15369789635)) (node (lf 3522881) (lf 1044957166723465310) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548869) (lf 3244369) (lf 548869) (lf 548869)) (node (lf 55528894275619) (lf 119858847760436) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624729795) (lf 1008926169741606970) (lf 13624729795) (lf 13624729795)) (node (lf 1099005867796758692) (lf 7453151215494289850380) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 106507) (lf 123154362793995) (lf 106507) (lf 106507)) (node (lf 11745468587) (lf 136354072559706) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921869) (lf 1144031961552699468) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 7305604288900155785236) (lf 974931) (lf 974931))) (node (node (lf 936845489248239752) (lf 1116987274916986924) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1466419) (lf 94562832302124) (lf 1466419) (lf 1466419)) (node (lf 14295802005) (lf 134703329247300) (lf 14295802005) (lf 14295802005)) (node (lf 1720444884563640382) (lf 8560289131788860375062) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1286173) (lf 1008922871206674443) (lf 1286173) (lf 1286173)) (node (lf 16711622839) (lf 954863182198292534) (lf 16711622839) (lf 16711622839)) (node (lf 69825364451415) (lf 6493992579054663139336) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440925) (lf 8560172052492199690288) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335431) (lf 3162463) (lf 1335431) (lf 1335431)) (node (lf 125906229436549) (lf 139650191573046) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182403) (lf 954868679756578880) (lf 125908377182403) (lf 125908377182403)) (node (lf 127008828350631) (lf 6125012663782550487052) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 6346382602072256233604) (lf 12885426183) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 8043591149838238384156) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 9371972926716181774420) (lf 6375989319) (lf 6375989319)) (node (lf 1108019663920054450) (lf 882806691967041556) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12013756563) (lf 864791188308672523) (lf 12013756563) (lf 12013756563)) (node (lf 1387137825643986964) (lf 963864884029259820) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14967038103) (lf 1103509466953613406) (lf 14967038103) (lf 14967038103)) (node (lf 2105537) (lf 7453340374375221149722) (lf 2105537) (lf 2105537))) (node (node (lf 8117414155484147122316) (lf 1144034161180262490) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 864795044384964764) (lf 954863182198439990) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 140202699612375) (lf 7231889363602151653384) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195179) (lf 108864000081990) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 3244399) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 136352327729216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768226848774) (lf 9150566950839874437184) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835916005) (lf 7010528436916257636364) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1187979) (lf 15033524320) (lf 1187979) (lf 1187979)) (node (lf 4228243499) (lf 9150449837458353291292) (lf 4228243499) (lf 4228243499)) (node (lf 15101206735) (lf 134702523547656) (lf 15101206735) (lf 15101206735)) (node (lf 17114800375) (lf 8560289130689348747284) (lf 17114800375) (lf 17114800375))) (node (node (lf 810733704834072708) (lf 119852807700491) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 34638307581975) (lf 8264961099116549947444) (lf 34638307581975) (lf 34638307581975)) (node (lf 16644833492) (lf 5682263782215928414216) (lf 16644833492) (lf 16644833492)) (node (lf 3260681) (lf 828759099599880230) (lf 3260681) (lf 3260681))) (node (node (lf 12819095703) (lf 100066027552796) (lf 12819095703) (lf 12819095703)) (node (lf 140200551833775) (lf 8412724203990356328502) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025212113) (lf 101164197462024) (lf 123710025212113) (lf 123710025212113)) (node (lf 3473719) (lf 8560289153779092930622) (lf 3473719) (lf 3473719)))) (node (node (node (lf 188423) (lf 3473785) (lf 188423) (lf 188423)) (node (lf 15637717129) (lf 17046683724) (lf 15637717129) (lf 15637717129)) (node (lf 57729796874309) (lf 1026938369496236104) (lf 57729796874309) (lf 57729796874309)) (node (lf 630829) (lf 7453376395475658784780) (lf 630829) (lf 630829))) (node (node (lf 1140957193) (lf 1026906486276390940) (lf 1140957193) (lf 1140957193)) (node (lf 1369129474381430800) (lf 9150566931048665137180) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14295916691) (lf 1103490770423824406) (lf 14295916691) (lf 14295916691)) (node (lf 16712130793) (lf 855785094336987158) (lf 16712130793) (lf 16712130793))) (node (node (lf 7896026205551422750854) (lf 1116998269764829248) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642841239) (lf 981883680853688372) (lf 105015642841239) (lf 105015642841239)) (node (lf 999920078253801626) (lf 6124994647185017716744) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227925) (lf 7674737338654227218470) (lf 3227925) (lf 3227925))) (node (node (lf 2885984291) (lf 105564659515436) (lf 2885984291) (lf 2885984291)) (node (lf 869299194305118384) (lf 117653516124218) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15504007331) (lf 8191291192222633558024) (lf 15504007331) (lf 15504007331)) (lf 3211591)))) (node (node (node (node (lf 548875) (lf 3391829) (lf 548875) (lf 548875)) (node (lf 12148056227) (lf 136351522422836) (lf 12148056227) (lf 12148056227)) (node (lf 15235375299) (lf 1144037459110920250) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 666609718046916620) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1155211) (lf 10470121500) (lf 1155211) (lf 1155211)) (node (lf 1417261) (lf 136354475212896) (lf 1417261) (lf 1417261)) (node (lf 5436448837) (lf 1035951066443415628) (lf 5436448837) (lf 5436448837)) (node (lf 679987) (lf 7674584206371291693076) (lf 679987) (lf 679987))) (node (node (lf 3422724115) (lf 98965106786356) (lf 3422724115) (lf 3422724115)) (node (lf 3691405347) (lf 1144008871808286764) (lf 3691405347) (lf 3691405347)) (node (lf 52232641470487) (lf 134705745166440) (lf 52232641470487) (lf 52232641470487)) (node (lf 140754603131070) (lf 828755800259641370) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 1946329101) (lf 1144030862645379156) (lf 1946329101) (lf 1946329101)) (node (lf 1116998273120780468) (lf 1035927976698921014) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 105785658228184424664121374) (lf 7674584199774221926408) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211553) (lf 936853188446388286) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597579) (lf 3375457) (lf 1597579) (lf 1597579)) (node (lf 56628540137507) (lf 15033172026) (lf 56628540137507) (lf 56628540137507)) (node (lf 125357547602052) (lf 1026926274868248640) (lf 125357547602052) (lf 125357547602052)) (node (lf 1044962122311188646) (lf 7231817308207136849932) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 774704907278172292) (lf 1105992) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103915460010125) (lf 7084369465202851627036) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448519) (lf 9371972927815693402198) (lf 14027448519) (lf 14027448519)) (node (lf 2007221) (lf 1044936278552674324) (lf 2007221) (lf 2007221))) (node (node (lf 46732801122323) (lf 963870384875814966) (lf 46732801122323) (lf 46732801122323)) (node (lf 99517816152213) (lf 1144008871808434220) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976631495) (lf 5534653800828964536328) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195139) (lf 8560036937906308562980) (lf 3195139) (lf 3195139))) (node (node (lf 253975) (lf 1035951068658057312) (lf 253975) (lf 253975)) (node (lf 69823350956087) (lf 1026920777310109750) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202699579599) (lf 828759097586614280) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211569) (lf 1044949475108126800) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (node (lf 15637733541) (lf 14630469704) (lf 15637733541) (lf 15637733541)) (node (lf 127008023109831) (lf 8486529200181396406336) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016103) (lf 7231916387398939181068) (lf 16712016103) (lf 16712016103))) (node (node (lf 1695889) (lf 15436144742) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 1008892084881031196) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 1103503963624030216) (lf 5839167571) (lf 5839167571)) (node (lf 17114783975) (lf 7231862349700968775702) (lf 17114783975) (lf 17114783975))) (node (node (lf 7822230220957683957892) (lf 125353654517818) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11437512784544503578662) (lf 1144013269854797876) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224275482) (lf 6493920521460625080328) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195149) (lf 891813892429758502) (lf 3195149) (lf 3195149))) (node (node (lf 4362330141) (lf 10469605404) (lf 4362330141) (lf 4362330141)) (node (lf 1144019871287656606) (lf 9371981917422762115126) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15101305041) (lf 8191210127429340741640) (lf 15101305041) (lf 15101305041)) (node (lf 3440955) (lf 8191291225207982391364) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 15637880969) (lf 125358553464916) (lf 15637880969) (lf 15637880969)) (node (lf 12101532530700077023300) (lf 1144034160575987784) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1648378493358686254) (lf 8560199054298754662412) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 139273) (lf 819749693805658123) (lf 139273) (lf 139273)) (node (lf 1450159) (lf 9371972895929856196636) (lf 1450159) (lf 1450159)) (node (lf 14698569923) (lf 1103509463061299236) (lf 14698569923) (lf 14698569923)) (node (lf 16712016057) (lf 999900282413105174) (lf 16712016057) (lf 16712016057))) (node (node (lf 50031738707987) (lf 123154362794056) (lf 50031738707987) (lf 50031738707987)) (node (lf 135802505322647) (lf 8265096207105371308084) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832853205) (lf 7231799291609604079624) (lf 14832853205) (lf 14832853205)) (node (lf 3227927) (lf 8560289140584953397286) (lf 3227927) (lf 3227927))) (node (node (lf 3422904355) (lf 119858310889516) (lf 3422904355) (lf 3422904355)) (node (lf 1153027620231119024) (lf 117653516156986) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6778806309) (lf 999873891449683976) (lf 6778806309) (lf 6778806309)) (lf 3342663)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 12214403126) (lf 12148121765) (lf 12148121765)) (node (lf 46734143692867) (lf 1144040757645852730) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029808136231) (lf 7010438364923710062604) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155085) (lf 12080701492) (lf 1155085) (lf 1155085)) (node (lf 3020251173) (lf 139653278580836) (lf 3020251173) (lf 3020251173)) (node (lf 1695823) (lf 1144039658134208588) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 7674593213570546450452) (lf 2007251) (lf 2007251))) (node (node (lf 5570224147) (lf 963869285364187188) (lf 5570224147) (lf 5570224147)) (node (lf 12148170915) (lf 8043645201829859950636) (lf 12148170915) (lf 12148170915)) (node (lf 65426780905495) (lf 1103509465208782916) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249067257) (lf 8191120065332397817882) (lf 17249067257) (lf 17249067257))) (node (node (lf 103914386186381) (lf 1026938371845161046) (lf 103914386186381) (lf 103914386186381)) (node (lf 1414164371814563866) (lf 7822284278442500816950) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025195727) (lf 828753600028393480) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195173) (lf 909834889216999492) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912193109417990) (lf 12885491776) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 47833655337027) (lf 8043735284817523802176) (lf 47833655337027) (lf 47833655337027)) (node (lf 1908841) (lf 8191048000041778364428) (lf 1908841) (lf 1908841))) (node (node (lf 647185) (lf 14227767307) (lf 647185) (lf 647185)) (node (lf 846771849111306380) (lf 864776894657544220) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966972615) (lf 9371972930014716657754) (lf 14966972615) (lf 14966972615)) (node (lf 8121147479) (lf 7674728321559367811092) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981046450943836164) (lf 1116992771199516683) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103915996881045) (lf 8412679162496524402732) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711868629) (lf 6493884492663606050824) (lf 16711868629) (lf 16711868629)) (node (lf 3318163) (lf 936849888569327652) (lf 3318163) (lf 3318163))) (node (node (lf 4228112411) (lf 1117018060974129252) (lf 4228112411) (lf 4228112411)) (node (lf 69823216705567) (lf 8412670160794827784246) (lf 69823216705567) (lf 69823216705567)) (node (lf 9371954918371161194654) (lf 8191147077034557440008) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3375413) (lf 7674728344649111994430) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000375941) (lf 3424627) (lf 10000375941) (lf 10000375941)) (node (lf 12416508041) (lf 16643981384) (lf 12416508041) (lf 12416508041)) (node (lf 1035945575865442438) (lf 9372062987713613070400) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 2040041) (lf 909828289194442764) (lf 2040041) (lf 2040041))) (node (node (lf 1302663) (lf 16644137080) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 1144000075715411996) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 134702523580428) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 828753600967917590) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256777044239291965446) (lf 105558217064455) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015777091763) (lf 8412580087702768582708) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610379350219) (lf 7305577260705321746440) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162383) (lf 1044936279760633894) (lf 3162383) (lf 3162383))) (node (node (lf 6510092317) (lf 123155772080156) (lf 6510092317) (lf 6510092317)) (node (lf 1581121) (lf 954868679756480570) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 8191237149027105013768) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 8560226107782356140102) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188959098322862084) (lf 3408255) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1044936279761125512) (lf 119861129461846) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 99739700883462732043010058) (lf 1144040757645852744) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17248886993) (lf 7231799298206673846292) (lf 17248886993) (lf 17248886993))) (node (node (lf 663569) (lf 954857684640038923) (lf 663569) (lf 663569)) (node (lf 1450157) (lf 8412526040109193527340) (lf 1450157) (lf 1450157)) (node (lf 186922681647124) (lf 1103509463195516966) (lf 186922681647124) (lf 186922681647124)) (node (lf 2105533) (lf 7674728322658879438870) (lf 2105533) (lf 2105533))) (node (node (lf 120407194837147) (lf 119852807847947) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076626847213796245654) (lf 8412697181293080428596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832803997) (lf 8559964864919107715080) (lf 14832803997) (lf 14832803997)) (node (lf 3162395) (lf 855785096081817648) (lf 3162395) (lf 3162395))) (node (node (lf 15235063971) (lf 139649520484396) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 126450682921018) (lf 5033730115) (lf 5033730115)) (node (lf 6778560549) (lf 6051198665889813790732) (lf 6778560549) (lf 6778560549)) (lf 3490121))))) (node (node (node (node (node (lf 90117) (lf 3342667) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 12080218164) (lf 15235113123) (lf 15235113123)) (node (lf 13624713411) (lf 1144030862041055290) (lf 13624713411) (lf 13624713411)) (node (lf 1099005867797004484) (lf 7010429357724455305228) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 9731907717) (lf 100064618266635) (lf 9731907717) (lf 9731907717)) (node (lf 90067113590792198824411146) (lf 123159932829786) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698504387) (lf 981902372551442508) (lf 14698504387) (lf 14698504387)) (node (lf 15570960560) (lf 828747003763834900) (lf 15570960560) (lf 15570960560))) (node (node (lf 11879456905) (lf 1026915282369413164) (lf 11879456905) (lf 11879456905)) (node (lf 1581233) (lf 8412535047308448284716) (lf 1581233) (lf 1581233)) (node (lf 14295916693) (lf 1103509463866605616) (lf 14295916693) (lf 14295916693)) (node (lf 2089087) (lf 8560181045397803286550) (lf 2089087) (lf 2089087))) (node (node (lf 981871590655615114) (lf 139646433067015) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 136901614297269) (lf 9371972909123995729972) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825498701911) (lf 7674539163777948139528) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326235) (lf 7305793455477668479024) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597573) (lf 3440987) (lf 1597573) (lf 1597573)) (node (lf 15369281669) (lf 123157516910646) (lf 15369281669) (lf 15369281669)) (node (lf 97926681079912863791333380) (lf 1026926274868215872) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608643239) (lf 8559964867118130970636) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 81000834017453136398098442) (lf 1105978) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 103915728511147) (lf 810733699665920028) (lf 103915728511147) (lf 103915728511147)) (node (lf 5302214727) (lf 9150593983432754987092) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 7305703368091958116372) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 1116991672963498036) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 94563100852268) (lf 1482805) (lf 1482805)) (node (lf 14430134423) (lf 134703462858822) (lf 14430134423) (lf 14430134423)) (node (lf 17249018081) (lf 891813891624452122) (lf 17249018081) (lf 17249018081))) (node (node (lf 990878240020267148) (lf 1008926169741606923) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058221) (lf 9150449851752004452406) (lf 12685058221) (lf 12685058221)) (node (lf 140202833862863) (lf 8560036922513145774088) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260711) (lf 936857586492899398) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630585349) (lf 3228009) (lf 4630585349) (lf 4630585349)) (node (lf 15503581351) (lf 123158187999296) (lf 15503581351) (lf 15503581351)) (node (lf 56630687883331) (lf 8412679173491640680512) (lf 56630687883331) (lf 56630687883331)) (node (lf 1621353597059760200) (lf 7453232280287582666764) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 385055) (lf 14630871130) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 1144000075715264540) (lf 4228259887) (lf 4228259887)) (node (lf 12396576851988690042896) (lf 1103464381204840456) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986798679) (lf 8560181044298291658772) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108525670533) (lf 5100748811) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424645268) (lf 819754092120686644) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136354475983060) (lf 8190984947447971807240) (lf 136354475983060) (lf 136354475983060)) (node (lf 3178761) (lf 8560181053094384680996) (lf 3178761) (lf 3178761))) (node (node (lf 10671579287) (lf 1144050653250650123) (lf 10671579287) (lf 10671579287)) (node (lf 140200686117047) (lf 8486466144289054965814) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510338129) (lf 936849886690279432) (lf 6510338129) (lf 6510338129)) (node (lf 3359031) (lf 8560181067388035842110) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221798021) (lf 3408249) (lf 13221798021) (lf 13221798021)) (node (lf 15637815461) (lf 15033172044) (lf 15637815461) (lf 15637815461)) (node (lf 57729796874311) (lf 1117009263874179144) (lf 57729796874311) (lf 57729796874311)) (node (lf 15168258218) (lf 8560145011103226118156) (lf 15168258218) (lf 15168258218))) (node (node (lf 1695919) (lf 85770967253020) (lf 1695919) (lf 1695919)) (node (lf 11215908654132681342992) (lf 8412679153700431380508) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430150867) (lf 1103490770289606676) (lf 14430150867) (lf 14430150867)) (node (lf 206716307161192) (lf 7305676347593705472022) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 963857191810515078) (lf 981890277923356683) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101717107859607) (lf 1144013269854912564) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 666607519023661064) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326223) (lf 7674728331454972461094) (lf 3326223) (lf 3326223))) (node (node (lf 1297089473536049168) (lf 98967589650476) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 141300197744825) (lf 1035933474257109050) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369789603) (lf 8560181037701221892104) (lf 15369789603) (lf 15369789603)) (lf 3547567)))) (node (node (node (node (lf 548871) (lf 3260753) (lf 548871) (lf 548871)) (node (lf 55528894341157) (lf 123157382692916) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 1026940568519524410) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 7674512144379207122956) (lf 1892455) (lf 1892455))) (node (node (lf 221195) (lf 10469212167) (lf 221195) (lf 221195)) (node (lf 11611234467) (lf 139652607492186) (lf 11611234467) (lf 11611234467)) (node (lf 5167996997) (lf 1026940568519524428) (lf 5167996997) (lf 5167996997)) (node (lf 974899) (lf 7674539170375017906196) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 819754091852234763) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 94563100737580) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 134703463465030) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1720444884563509310) (lf 6272640667264605274138) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1946378261) (lf 1026937269984591883) (lf 1946378261) (lf 1946378261)) (node (lf 12953526453) (lf 963870381587251254) (lf 12953526453) (lf 12953526453)) (node (lf 69825364451407) (lf 828752500516749320) (lf 69825364451407) (lf 69825364451407)) (node (lf 3490077) (lf 7674737344151785357360) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597575) (lf 3277151) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 12885426234) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182341) (lf 963875879145537600) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805189808295) (lf 6272586616372495335436) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 702640716170477700) (lf 12886007872) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103915460059277) (lf 8412526031313100505116) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731143) (lf 8412697199984778100822) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 891813891221798932) (lf 2040053) (lf 2040053))) (node (node (lf 14161240211) (lf 100060658843659) (lf 14161240211) (lf 14161240211)) (node (lf 169328347742228) (lf 981879282807177260) (lf 169328347742228) (lf 169328347742228)) (node (lf 16577650887) (lf 134705073471582) (lf 16577650887) (lf 16577650887)) (node (lf 17248821441) (lf 828753601907441700) (lf 17248821441) (lf 17248821441))) (node (node (lf 990895282651824268) (lf 1144034160575987723) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1564735) (lf 963870381587398710) (lf 1564735) (lf 1564735)) (node (lf 122610245099679) (lf 7305676339897124077576) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244331) (lf 936859785516154954) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483200005) (lf 3260783) (lf 2483200005) (lf 2483200005)) (node (lf 11879637157) (lf 139650862661696) (lf 11879637157) (lf 11879637157)) (node (lf 98531217821735768159698950) (lf 8412724209487914467392) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257893) (lf 7453250294686092181516) (lf 15638257893) (lf 15638257893))) (node (node (lf 1187975) (lf 15301640199) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 9371810766343270563868) (lf 7449468971) (lf 7449468971)) (node (lf 15101206673) (lf 1103489669972656136) (lf 15101206673) (lf 15101206673)) (node (lf 16712130791) (lf 6125012669280108625942) (lf 16712130791) (lf 16712130791))) (node (node (lf 954848892909928580) (lf 123151745236999) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 65425170161687) (lf 8412535051706494795828) (lf 65425170161687) (lf 65425170161687)) (node (lf 1794139) (lf 6051198663690790535176) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 7305703377987562766374) (lf 3293449) (lf 3293449))) (node (node (lf 14966579351) (lf 10469457948) (lf 14966579351) (lf 14966579351)) (node (lf 140200551833759) (lf 9371954895824997842998) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101321425) (lf 7231979435594699227144) (lf 15101321425) (lf 15101321425)) (node (lf 3522871) (lf 7674737355146901635140) (lf 3522871) (lf 3522871)))) (node (node (node (lf 319495) (lf 3506553) (lf 319495) (lf 319495)) (node (lf 12416589961) (lf 117661971955796) (lf 12416589961) (lf 12416589961)) (node (lf 44535120437257) (lf 1117010363385823304) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438291535) (lf 8191246158425383026700) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 139277) (lf 1116978478555529244) (lf 139277) (lf 139277)) (node (lf 11879702701) (lf 8412724189696705167388) (lf 11879702701) (lf 11879702701)) (node (lf 14698602707) (lf 1103503964563554326) (lf 14698602707) (lf 14698602707)) (node (lf 16712130745) (lf 882806692101259286) (lf 16712130745) (lf 16712130745))) (node (node (lf 1269787) (lf 1144019866924613643) (lf 1269787) (lf 1269787)) (node (lf 100617327796375) (lf 1008905279020564532) (lf 100617327796375) (lf 100617327796375)) (node (lf 990912328639266970) (lf 6272568599774962565128) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277077) (lf 8191246172719034187814) (lf 3277077) (lf 3277077))) (node (node (lf 2886000675) (lf 11543347244) (lf 2886000675) (lf 2886000675)) (node (lf 9445602264933595545776) (lf 125351037042746) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859779) (lf 8560226073697495678984) (lf 1859779) (lf 1859779)) (lf 3227975)))) (node (node (node (node (lf 286739) (lf 3424597) (lf 286739) (lf 286739)) (node (lf 15369281699) (lf 139650057355316) (lf 15369281699) (lf 15369281699)) (node (lf 8338874188302428700867) (lf 1035953265466703930) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808365639) (lf 5682272791614206427148) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1269899) (lf 11543830572) (lf 1269899) (lf 1269899)) (node (lf 26941055131685) (lf 139653010145376) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 1117015860944044108) (lf 44535388872717) (lf 44535388872717)) (node (lf 1666396739890462770) (lf 828753600833699860) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5570207763) (lf 98961147199495) (lf 5570207763) (lf 5570207763)) (node (lf 3959840803) (lf 864785691287486508) (lf 3959840803) (lf 3959840803)) (node (lf 47834326425623) (lf 16443179118) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153061708849987774) (lf 7305676349792728727578) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1279038238836817932) (lf 1144030862041055243) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 34638576050203) (lf 1116992771199549494) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658228184424395685918) (lf 8560027915313891016712) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244321) (lf 999903583229689918) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 15301640250) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026937276495052932) (lf 1035933474257207360) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076843046387410583718) (lf 7305604284502109274124) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 139275) (lf 589835) (lf 139275) (lf 139275)) (node (lf 846773498580123812) (lf 819740899189112860) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14966989007) (lf 8412724223781565628506) (lf 14966989007) (lf 14966989007)) (node (lf 2023543) (lf 7305766418486741418004) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 981884783385329718) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447589) (lf 8265096202707324796972) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976533143) (lf 5682227753418909384712) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227907) (lf 7231916400593078714404) (lf 3227907) (lf 3227907))) (node (node (lf 516127) (lf 1117015861950873696) (lf 516127) (lf 516127)) (node (lf 69823350956079) (lf 1035927976699068470) (lf 69823350956079) (lf 69823350956079)) (node (lf 140202699579551) (lf 7231916385199915925512) (lf 140202699579551) (lf 140202699579551)) (node (lf 3244337) (lf 1044957171689521246) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 12416589991) (lf 15033172040) (lf 12416589991) (lf 12416589991)) (node (lf 963883583311200390) (lf 9150611986836148224064) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16712016101) (lf 855785093665898508) (lf 16712016101) (lf 16712016101))) (node (node (lf 1302667) (lf 15435874315) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 1026906483658948636) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 1103509461182251016) (lf 6107603027) (lf 6107603027)) (node (lf 17114783959) (lf 7305649325995941199894) (lf 17114783959) (lf 17114783959))) (node (node (lf 954862087519248516) (lf 136347495383051) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11437512784544503578646) (lf 864790089602433076) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224209946) (lf 828743704423596040) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244301) (lf 909828290939273254) (lf 3244301) (lf 3244301))) (node (node (lf 6510092319) (lf 116558702215196) (lf 6510092319) (lf 6510092319)) (node (lf 1144019871287591070) (lf 9372062982216054931510) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 17248821457) (lf 8560145008904202862600) (lf 17248821457) (lf 17248821457)) (node (lf 3506491) (lf 8560226106682844512324) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (node (lf 828759099600830600) (lf 126458065109076) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12101532530700077023240) (lf 1117015860944044104) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1648386740299874350) (lf 909804097925365772) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 3288473609) (lf 94561892663307) (lf 3288473609) (lf 3288473609)) (node (lf 12953460911) (lf 9372062967922403770396) (lf 12953460911) (lf 12953460911)) (node (lf 14698569875) (lf 1103478676869480486) (lf 14698569875) (lf 14698569875)) (node (lf 9445854497302812360888) (lf 8191210135125922136086) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85231410240267290920763402) (lf 139647037456456) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7010591510958326464662) (lf 8412670159695316156468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853149) (lf 7305586267904576503816) (lf 14832853149) (lf 14832853149)) (node (lf 3277079) (lf 999890384124100646) (lf 3277079) (lf 3277079))) (node (node (lf 11208532131) (lf 125355869110316) (lf 11208532131) (lf 11208532131)) (node (lf 1153027620096901296) (lf 119852807847994) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7047258181) (lf 1044909887723470856) (lf 7047258181) (lf 7047258181)) (lf 3408201)))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 1106053) (lf 1106053)) (node (lf 11611185285) (lf 12214435894) (lf 11611185285) (lf 11611185285)) (node (lf 46734412161093) (lf 1144050653250650170) (lf 46734412161093) (lf 46734412161093)) (node (lf 65427854647335) (lf 7231799293808627335180) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 42334217805837) (lf 12080021515) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 139653412798566) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 1144040757645852748) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 828755799856988180) (lf 2007219) (lf 2007219))) (node (node (lf 10134659219) (lf 1026919677798285319) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 8265006130714777223212) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672326) (lf 134703328641092) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2105599) (lf 8560054946807259938842) (lf 2105599) (lf 2105599))) (node (node (lf 121506572230797) (lf 1035945571099918422) (lf 121506572230797) (lf 121506572230797)) (node (lf 1414162721943142426) (lf 7896071254737473241142) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 140202833862875) (lf 7231871349203642138632) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227941) (lf 936856486981271620) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3539297) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 12885524544) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56629748359235) (lf 8265096213702441074752) (lf 56629748359235) (lf 56629748359235)) (node (lf 66527500755045) (lf 8559982881516640485388) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 253963) (lf 14362402902) (lf 253963) (lf 253963)) (node (lf 846773498580074636) (lf 85767007715356) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1712209) (lf 9371972933313251541088) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 8191237155624174780436) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516339626131) (lf 1144014369970962486) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 8412697176895033917484) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711950551) (lf 828739306377019400) (lf 16711950551) (lf 16711950551)) (node (lf 3449251) (lf 8560145024297365651492) (lf 3449251) (lf 3449251))) (node (node (lf 6375596059) (lf 1117018059967332363) (lf 6375596059) (lf 6375596059)) (node (lf 96111964126363120197550110) (lf 9371900852629469298742) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9371954918371161129118) (lf 8560081958509419560968) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3391797) (lf 8191237178713918963774) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074117765) (lf 3506547) (lf 11074117765) (lf 11074117765)) (node (lf 15637880999) (lf 17046683720) (lf 15637880999) (lf 15637880999)) (node (lf 8486466157489704943750) (lf 116553870311496) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15235375275) (lf 936849886958714892) (lf 15235375275) (lf 15235375275))) (node (node (lf 1433735) (lf 17046757502) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 8265096193911231774748) (lf 12819226795) (lf 12819226795)) (node (lf 5839151171) (lf 1103473178103300116) (lf 5839151171) (lf 5839151171)) (node (lf 16577650871) (lf 7305658333195195957270) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517546408279781031942) (lf 105558217064459) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107957927) (lf 9150449850652492824628) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 7453151213295266594824) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211535) (lf 101166210727974) (lf 3211535) (lf 3211535))) (node (node (lf 6510092305) (lf 125354795368476) (lf 6510092305) (lf 6510092305)) (node (lf 4362592305) (lf 963875879145439290) (lf 4362592305) (lf 4362592305)) (node (lf 6913024035) (lf 8560172030501967134728) (lf 6913024035) (lf 6913024035)) (node (lf 3375425) (lf 8560289158177139441734) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205138888510980100) (lf 3441023) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1044936280432230536) (lf 123159664394326) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12175202411205714526218) (lf 1008922871206674508) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15638077617) (lf 7305586274501646270484) (lf 15638077617) (lf 15638077617))) (node (node (lf 5436219409) (lf 963864887317676076) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766673) (lf 819749694074175532) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531270608053633044) (lf 134701315375142) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007261) (lf 8191237156723686408214) (lf 2007261) (lf 2007261))) (node (node (lf 120407060603027) (lf 123151745384455) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651826838) (lf 8412724202890844700724) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 675614718278418440) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 882806693846089776) (lf 3195163) (lf 3195163))) (node (node (lf 11476983971) (lf 100067638165556) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 139646433067066) (lf 5033746499) (lf 5033746499)) (node (lf 13134550210374361710628) (lf 6124985642184786214924) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3162443))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 116560312827956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 1026938369496236090) (lf 14161584323) (lf 14161584323)) (node (lf 1099005867797004452) (lf 7231790286609372577804) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 79174032212100) (lf 105562176487435) (lf 79174032212100) (lf 79174032212100)) (node (lf 10994466657705893576714) (lf 125358956118106) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 981897982089117834) (lf 1008923970718318668) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17181573296) (lf 7010456383720266088468) (lf 17181573296) (lf 17181573296))) (node (node (lf 14026940553) (lf 1116987274648551468) (lf 14026940553) (lf 14026940553)) (node (lf 1450129) (lf 9371765739143089799212) (lf 1450129) (lf 1450129)) (node (lf 14832804037) (lf 134701986463792) (lf 14832804037) (lf 14832804037)) (node (lf 69826438225983) (lf 8191291199919214952470) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 981870491076804746) (lf 139646433067019) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953526455) (lf 100060390441014) (lf 12953526455) (lf 12953526455)) (node (lf 69825498701903) (lf 6125057697579801018376) (lf 69825498701903) (lf 69825498701903)) (node (lf 3375389) (lf 7674728336952530599984) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1138823) (lf 3490139) (lf 1138823) (lf 1138823)) (node (lf 125906229502117) (lf 125356540198966) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 1116998268757803072) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805324288199) (lf 675616917301673996) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 95118293082253) (lf 475147) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292621) (lf 810733699934355484) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 9371954912317672259668) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 7674638249566820237332) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 1144013269854748683) (lf 12013723795) (lf 12013723795)) (node (lf 169328347856932) (lf 1026915279751938092) (lf 169328347856932) (lf 169328347856932)) (node (lf 14967038151) (lf 1103503968053215306) (lf 14967038151) (lf 14967038151)) (node (lf 17249018049) (lf 909828290133966874) (lf 17249018049) (lf 17249018049))) (node (node (lf 990895282651873428) (lf 1026940568519524363) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058205) (lf 100060658991158) (lf 12685058205) (lf 12685058205)) (node (lf 140202833862815) (lf 747672312316477448) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309863) (lf 999907981276201030) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3309929) (lf 1409392645) (lf 1409392645)) (node (lf 15503646887) (lf 125357211287616) (lf 15503646887) (lf 15503646887)) (node (lf 98530627489893313900199942) (lf 9371909865326282195008) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1621361843598311496) (lf 8191102043237306908684) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 647199) (lf 15033491552) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 864776895462899740) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632502292496) (lf 1103473177297993736) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986798647) (lf 8560226080294565445652) (lf 7986798647) (lf 7986798647))) (node (node (lf 117110136348821) (lf 116553870163979) (lf 117110136348821) (lf 117110136348821)) (node (lf 1499191) (lf 7084369478396991160372) (lf 1499191) (lf 1499191)) (node (lf 16644751572) (lf 8559919828922833928200) (lf 16644751572) (lf 16644751572)) (node (lf 3211529) (lf 8191291207615796346916) (lf 3211529) (lf 3211529))) (node (node (lf 12819095707) (lf 94568469331996) (lf 12819095707) (lf 12819095707)) (node (lf 140200686117039) (lf 9371909859828724056118) (lf 140200686117039) (lf 140200686117039)) (node (lf 193520556818512) (lf 999900281473581064) (lf 193520556818512) (lf 193520556818512)) (node (lf 3408183) (lf 8191291221909447508030) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 3424633) (lf 1105927) (lf 1105927)) (node (lf 12416491657) (lf 15301640268) (lf 12416491657) (lf 12416491657)) (node (lf 44535120453641) (lf 981902372551442504) (lf 44535120453641) (lf 44535120453641)) (node (lf 827469) (lf 8191237151226128269324) (lf 827469) (lf 827469))) (node (node (lf 7600842271574581133446) (lf 85771235721244) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1369121227842879504) (lf 8265123215508996046876) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698586323) (lf 134702523662358) (lf 14698586323) (lf 14698586323)) (node (lf 25233924214) (lf 7305703369191469744150) (lf 25233924214) (lf 25233924214))) (node (node (lf 963870385950048390) (lf 1008911876090232843) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802102669479) (lf 954862082686812212) (lf 135802102669479) (lf 135802102669479)) (node (lf 999920078253867210) (lf 5682272789415183171592) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178773) (lf 8191237165519779430438) (lf 3178773) (lf 3178773))) (node (node (lf 1335331) (lf 100067101294636) (lf 1335331) (lf 1335331)) (node (lf 106115557171377) (lf 1116998268757737530) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892579) (lf 891787500392595464) (lf 1892579) (lf 1892579)) (lf 3195205)))) (node (node (node (node (lf 155659) (lf 3342673) (lf 155659) (lf 155659)) (node (lf 55528894275589) (lf 125356405981236) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235342531) (lf 1026943867054456890) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 8191020978444014092300) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 352267) (lf 10470088732) (lf 352267) (lf 352267)) (node (lf 11745452195) (lf 125359358771296) (lf 11745452195) (lf 11745452195)) (node (lf 42336231399437) (lf 1117012562409111628) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 828752501322055700) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 98959939239947) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 981879282807029804) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 134704134553680) (lf 1761367) (lf 1761367)) (node (lf 141304358756543) (lf 828753601236353050) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1946378253) (lf 1035944471588290644) (lf 1946378253) (lf 1946378253)) (node (lf 16711622837) (lf 1008906378532044854) (lf 16711622837) (lf 16711622837)) (node (lf 69825364451359) (lf 7231862342004387381256) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522845) (lf 882809992917844030) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 622650) (lf 1368103) (lf 1368103)) (node (lf 125358554259650) (lf 981890277923455040) (lf 125358554259650) (lf 125358554259650)) (node (lf 1108013067185963206) (lf 828747003226963980) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 774698310208405636) (lf 12885426187) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915728511141) (lf 9150395794262824747036) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449862223) (lf 8412724221582542372950) (lf 7449862223) (lf 7449862223)) (node (lf 2007269) (lf 936849887495585812) (lf 2007269) (lf 2007269))) (node (node (lf 7748434236364146507923) (lf 954863185621057590) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 1008900880974053420) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430036119) (lf 134705744560232) (lf 14430036119) (lf 14430036119)) (node (lf 3162371) (lf 7231871364596804927524) (lf 3162371) (lf 3162371))) (node (node (lf 1302559) (lf 1026943869403299936) (lf 1302559) (lf 1302559)) (node (lf 35738356244535) (lf 981884780365316150) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202699612367) (lf 7674611221371986198536) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309867) (lf 111063023337546) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 12416508069) (lf 622664) (lf 12416508069) (lf 12416508069)) (node (lf 127007486173379) (lf 9150593972437638709312) (lf 127007486173379) (lf 127007486173379)) (node (lf 16712016103) (lf 8191120057635816423436) (lf 16712016103) (lf 16712016103))) (node (node (lf 1302673) (lf 15301927012) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 1026906483658915868) (lf 4228243495) (lf 4228243495)) (node (lf 123159329751184) (lf 1103490769484300296) (lf 123159329751184) (lf 123159329751184)) (node (lf 16712130775) (lf 828747003898052630) (lf 16712130775) (lf 16712130775))) (node (node (lf 954862087519248530) (lf 123151745237003) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 65424633159703) (lf 98961147248692) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909840411) (lf 6124985639985762959368) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 855785095410728998) (lf 3326217) (lf 3326217))) (node (node (lf 14966841503) (lf 105563585773596) (lf 14966841503) (lf 14966841503)) (node (lf 864796144030826654) (lf 8486529194683838267446) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 17248821471) (lf 7305766411889671651336) (lf 17248821471) (lf 17248821471)) (node (lf 3359035) (lf 8191246189211708604484) (lf 3359035) (lf 3359035)))) (node (node (node (lf 581639) (lf 3539321) (lf 581639) (lf 581639)) (node (lf 15637881009) (lf 119860995244116) (lf 15637881009) (lf 15637881009)) (node (lf 57729259970569) (lf 1144031961552699464) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438291503) (lf 891789699415851020) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3288473613) (lf 1116978477548142603) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783085) (lf 8486529180390187106332) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134467) (lf 134702523777060) (lf 14430134467) (lf 14430134467)) (node (lf 17249018089) (lf 891813891356016662) (lf 17249018089) (lf 17249018089))) (node (node (lf 50031738724379) (lf 117653516124167) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642742935) (lf 1026919677798481972) (lf 105015642742935) (lf 105015642742935)) (node (lf 999919527894007962) (lf 6493929528659879837704) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162391) (lf 8560181054193896308774) (lf 3162391) (lf 3162391))) (node (node (lf 3422871587) (lf 116559775957036) (lf 3422871587) (lf 3422871587)) (node (lf 1153027620231151800) (lf 139646433034298) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1859747) (lf 936823496666382344) (lf 1859747) (lf 1859747)) (lf 3260743)))) (node (node (node (node (lf 548883) (lf 3490133) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 12214288438) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 1117018059967332410) (lf 1613893) (lf 1613893)) (node (lf 61029808365607) (lf 6272568601973985820684) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1400971) (lf 11543085067) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 126459138850916) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436448781) (lf 1144037459110920268) (lf 5436448781) (lf 5436448781)) (node (lf 2023669) (lf 7231871355800711905300) (lf 2023669) (lf 2023669))) (node (node (lf 1812127763) (lf 98961147199499) (lf 1812127763) (lf 1812127763)) (node (lf 3959840787) (lf 864785691555921964) (lf 3959840787) (lf 3959840787)) (node (lf 65427317907527) (lf 1103490773510832196) (lf 65427317907527) (lf 65427317907527)) (node (lf 140754602934462) (lf 7453250302382673575962) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 86322065875085) (lf 981902372551442443) (lf 86322065875085) (lf 86322065875085)) (node (lf 1414164371814629418) (lf 864791188845625398) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105785658223678075989245982) (lf 738665113061720072) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277089) (lf 1044939579503476798) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597587) (lf 3440993) (lf 1597587) (lf 1597587)) (node (lf 10846928735012479320070) (lf 16643981370) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125358554259588) (lf 1116998268757835840) (lf 125358554259588) (lf 125358554259588)) (node (lf 1108013067185733798) (lf 7453178237092054122508) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 253969) (lf 1105996) (lf 253969) (lf 253969)) (node (lf 792728653582860428) (lf 8412535038512355262492) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893198023) (lf 8486529214475047567450) (lf 13893198023) (lf 13893198023)) (node (lf 8523817079) (lf 8560145015501272629268) (lf 8523817079) (lf 8523817079))) (node (node (lf 46732801122309) (lf 1008906378532012039) (lf 46732801122309) (lf 46732801122309)) (node (lf 103916265447573) (lf 8412670155297269645356) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 6051162634893771505672) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3252619) (lf 7305703376888051138596) (lf 3252619) (lf 3252619))) (node (node (lf 778271) (lf 1117015860944044043) (lf 778271) (lf 778271)) (node (lf 69823216705591) (lf 1116992771199696950) (lf 69823216705591) (lf 69823216705591)) (node (lf 9371954918371161194702) (lf 7305703361494888349704) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3260721) (lf 127555697754216) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11074084997) (lf 3359091) (lf 11074084997) (lf 11074084997)) (node (lf 11879637129) (lf 15301640264) (lf 11879637129) (lf 11879637129)) (node (lf 1035941177349128326) (lf 9371972915721065496640) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1908965) (lf 882806691430170636) (lf 1908965) (lf 1908965))) (node (node (lf 1433739) (lf 16644104312) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 1035913683047907356) (lf 11879702695) (lf 11879702695)) (node (lf 5704933443) (lf 134699302109192) (lf 5704933443) (lf 5704933443)) (node (lf 17114783927) (lf 7674584207470803320854) (lf 17114783927) (lf 17114783927))) (node (node (lf 10256632915856606773254) (lf 139646432919563) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512780695877238806) (lf 7822284277342989189172) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558295504352788506) (lf 7010429355525432049672) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293453) (lf 936849888703545382) (lf 3293453) (lf 3293453))) (node (node (lf 4362313745) (lf 117658213859356) (lf 4362313745) (lf 4362313745)) (node (lf 9371810785588483047582) (lf 105557948629050) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1153045214564942032) (lf 7305793433487435923464) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522875) (lf 8560289157077627813956) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1630343) (lf 3359103) (lf 1630343) (lf 1630343)) (node (lf 1044936280432230564) (lf 136353669906516) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12101532530700077006856) (lf 1144037459110920264) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 13503584176538181550126) (lf 999876090472939532) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5435957257) (lf 94567328743468) (lf 5435957257) (lf 5435957257)) (node (lf 12953460909) (lf 810742496027377708) (lf 12953460909) (lf 12953460909)) (node (lf 1744981) (lf 134702523793446) (lf 1744981) (lf 1744981)) (node (lf 2105589) (lf 8560145016600784257046) (lf 2105589) (lf 2105589))) (node (node (lf 85232590831888008332066826) (lf 116553870311435) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361651925158) (lf 8412679166894570913844) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305045) (lf 7674521149379438624776) (lf 15101305045) (lf 15101305045)) (node (lf 3293463) (lf 855785095679164458) (lf 3293463) (lf 3293463))) (node (node (lf 11476967587) (lf 126455380754476) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 123151745384506) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 5534689831825006821388) (lf 7047258149) (lf 7047258149)) (lf 3424585)))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1138821) (lf 1138821)) (node (lf 15369347237) (lf 116560447045686) (lf 15369347237) (lf 15369347237)) (node (lf 55530505183301) (lf 105558217130048) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798886) (lf 7305586270103599759372) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 80999653353768227677749252) (lf 12214255623) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288703013) (lf 139654620758136) (lf 3288703013) (lf 3288703013)) (node (lf 5436465223) (lf 8043744303011894837332) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 7305676346494193844244) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 1026919677798285323) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 8412580083304722071596) (lf 12282388643) (lf 12282388643)) (node (lf 12618104422856248672278) (lf 1103496271203270726) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249067233) (lf 765696606430642202) (lf 17249067233) (lf 17249067233))) (node (node (lf 103914386137229) (lf 1117010364392734806) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559221) (lf 8265006136212335362102) (lf 12953559221) (lf 12953559221)) (node (lf 123710025195679) (lf 7305658325498614562824) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162407) (lf 999906881764573252) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3375461) (lf 872488965) (lf 872488965)) (node (lf 12282290339) (lf 116561118134336) (lf 12282290339) (lf 12282290339)) (node (lf 47834058006599) (lf 8412670166292385923136) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273498697) (lf 693631315811188748) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 385035) (lf 14362001419) (lf 385035) (lf 385035)) (node (lf 1433647) (lf 981870486714007580) (lf 1433647) (lf 1433647)) (node (lf 53331750412361) (lf 9371981942711529554020) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800679) (lf 8560172037099036901396) (lf 8523800679) (lf 8523800679))) (node (node (lf 117108525670547) (lf 1144014369366392843) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424759956) (lf 9150566939844758159404) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711950549) (lf 7231754255613330292744) (lf 16711950549) (lf 16711950549)) (node (lf 3514795) (lf 7674728330355460833316) (lf 3514795) (lf 3514795))) (node (node (lf 4228112407) (lf 1117018061242564708) (lf 4228112407) (lf 4228112407)) (node (lf 96114251522628260181950494) (lf 8043744286519220420662) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9371954918370892693662) (lf 855785093397463048) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3424565) (lf 8560172060188781084734) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221601413) (lf 3539315) (lf 13221601413) (lf 13221601413)) (node (lf 15637733513) (lf 14227767372) (lf 15637733513) (lf 15637733513)) (node (lf 44535120453701) (lf 123151745384520) (lf 44535120453701) (lf 44535120453701)) (node (lf 1851594) (lf 7305766414088694906892) (lf 1851594) (lf 1851594))) (node (node (lf 1695879) (lf 17046683659) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 8412670146501176623132) (lf 12819226791) (lf 12819226791)) (node (lf 5839151123) (lf 1103478675661520916) (lf 5839151123) (lf 5839151123)) (node (lf 9372063017957162926262) (lf 7674593214670058078230) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 118209782145171) (lf 105562445021248) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957911) (lf 98961147363380) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066955) (lf 7674512142180183867400) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 7305766428382346068006) (lf 3244303) (lf 3244303))) (node (node (lf 1297071879068286992) (lf 126454307012636) (lf 1297071879068286992) (lf 1297071879068286992)) (node (lf 175926223028272) (lf 981890277923356730) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504023779) (lf 882780301137838088) (lf 15504023779) (lf 15504023779)) (node (lf 3408193) (lf 999907976310145094) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205138888510980100) (lf 3506559) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1044936280432214152) (lf 125358687682646) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 12175256455500754599946) (lf 1026937269984591948) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17248690353) (lf 7674521155976508391444) (lf 17248690353) (lf 17248690353))) (node (node (lf 9731940489) (lf 981879282806915079) (lf 9731940489) (lf 9731940489)) (node (lf 12953460909) (lf 7084369473998944649260) (lf 12953460909) (lf 12953460909)) (node (lf 1531270608053633044) (lf 134702523875376) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007229) (lf 8560172038198548529174) (lf 2007229) (lf 2007229))) (node (node (lf 120407194820755) (lf 123151745384459) (lf 120407194820755) (lf 120407194820755)) (node (lf 9076653868811560468630) (lf 9150593965840568942644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034775) (lf 828747002958528520) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244315) (lf 891813893100847152) (lf 3244315) (lf 3244315))) (node (node (lf 12013854883) (lf 12080070708) (lf 12013854883) (lf 12013854883)) (node (lf 5570617411) (lf 981901273039798330) (lf 5570617411) (lf 5570617411)) (node (lf 128108474425541) (lf 6272559594774731063308) (lf 128108474425541) (lf 128108474425541)) (lf 3195211))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 117659824472116) (lf 1351717) (lf 1351717)) (node (lf 15235326147) (lf 1144031961552699450) (lf 15235326147) (lf 15235326147)) (node (lf 1099004218327990436) (lf 7305577262904345001996) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1138699) (lf 117656804573195) (lf 1138699) (lf 1138699)) (node (lf 10994520702000933650442) (lf 126458467762266) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388921925) (lf 1026938369496236108) (lf 44535388921925) (lf 44535388921925)) (node (lf 140753059315888) (lf 7231817312605183361044) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 14027202705) (lf 1116987273641295883) (lf 14027202705) (lf 14027202705)) (node (lf 12953460881) (lf 864785690750566444) (lf 12953460881) (lf 12953460881)) (node (lf 14832803989) (lf 134702926594110) (lf 14832803989) (lf 14832803989)) (node (lf 1720444884563640414) (lf 8560226081394077073430) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 981871590588432522) (lf 1008922871206674439) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 136902151184567) (lf 100060658876470) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825498701855) (lf 6272631650169745866760) (lf 69825498701855) (lf 69825498701855)) (node (lf 3391773) (lf 8191237171017337569328) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204359) (lf 3539291) (lf 1204359) (lf 1204359)) (node (lf 125905692565637) (lf 126456051843126) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681115943860034904068) (lf 1144019866924679232) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108608413863) (lf 6051225687487578062860) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 95118293049477) (lf 1138746) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460059301) (lf 7822230220953321111580) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731147) (lf 9150611997831264501844) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 855785094202769428) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 100059450884107) (lf 14161207443) (lf 14161207443)) (node (lf 169328347856916) (lf 954857684640301100) (lf 169328347856916) (lf 169328347856916)) (node (lf 16577716439) (lf 134703731294282) (lf 16577716439) (lf 16577716439)) (node (lf 2105569) (lf 936849887898239002) (lf 2105569) (lf 2105569))) (node (node (lf 990895282651873420) (lf 1117012562409111563) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12684992669) (lf 1144014369366540342) (lf 12684992669) (lf 12684992669)) (node (lf 122610245099727) (lf 6494019600652427411464) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326247) (lf 1044943977549987910) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483134469) (lf 3162479) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298467) (lf 126456722931776) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217785703672605851654) (lf 8412697187890150195264) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257893) (lf 828755799320117260) (lf 15638257893) (lf 15638257893))) (node (node (lf 81605370723245044590002182) (lf 15033171979) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 8043645193033766928412) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502259728) (lf 1103478674856214536) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7986667575) (lf 936830093736149012) (lf 7986667575) (lf 7986667575))) (node (node (lf 117110136283269) (lf 117653516009483) (lf 117110136283269) (lf 117110136283269)) (node (lf 30239992635415) (lf 819754093328646196) (lf 30239992635415) (lf 30239992635415)) (node (lf 16644833494) (lf 5534689829625983565832) (lf 16644833494) (lf 16644833494)) (node (lf 3227913) (lf 828755801064947750) (lf 3227913) (lf 3227913))) (node (node (lf 14966579355) (lf 98966515908636) (lf 14966579355) (lf 14966579355)) (node (lf 140200686117023) (lf 8412697182392592056374) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101321437) (lf 1044936277747367944) (lf 15101321437) (lf 15101321437)) (node (lf 3424567) (lf 8560226103384309628990) (lf 3424567) (lf 3424567)))) (node (node (node (lf 73735) (lf 3449251) (lf 73735) (lf 73735)) (node (lf 15637880997) (lf 16643981388) (lf 15637880997) (lf 15637880997)) (node (lf 57729259986953) (lf 1008923970718318664) (lf 57729259986953) (lf 57729259986953)) (node (lf 827437) (lf 8560172032700990390284) (lf 827437) (lf 827437))) (node (node (lf 1187857) (lf 963856091224653852) (lf 1187857) (lf 1187857)) (node (lf 11215908654132681342992) (lf 8412697168098940895260) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916739) (lf 1103489670912180246) (lf 14295916739) (lf 14295916739)) (node (lf 25233924200) (lf 7674638250666331865110) (lf 25233924200) (lf 25233924200))) (node (node (lf 963870386419851398) (lf 1026926274868150283) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015642841255) (lf 963869282075770932) (lf 105015642841255) (lf 105015642841255)) (node (lf 999920078253867162) (lf 6051207670890045292552) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195157) (lf 8560172046994641551398) (lf 3195157) (lf 3195157))) (node (node (lf 2617548835) (lf 11543199788) (lf 2617548835) (lf 2617548835)) (node (lf 141300197695665) (lf 5100863546) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007363) (lf 7674755336560062316552) (lf 15504007363) (lf 15504007363)) (lf 3162439)))) (node (node (node (node (lf 286731) (lf 3375445) (lf 286731) (lf 286731)) (node (lf 10773348923200854310916) (lf 126455917625396) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14161633475) (lf 1035951066443415610) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 8559955859918876213260) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 614411) (lf 10469212171) (lf 614411) (lf 614411)) (node (lf 783720904639398026) (lf 126458870415456) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5167996941) (lf 1026943867054456908) (lf 5167996941) (lf 5167996941)) (node (lf 811059) (lf 7305649324896429572116) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 864790088797028363) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 1026915279751823404) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470535) (lf 134705074077790) (lf 52232641470535) (lf 52232641470535)) (node (lf 140754603131102) (lf 7305658335394219212826) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 15944730714125) (lf 1117009263874179083) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711688377) (lf 1026920777309962294) (lf 16711688377) (lf 16711688377)) (node (lf 105784551419033653416149022) (lf 7305649318299359805448) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178785) (lf 891817192172601406) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335435) (lf 3342687) (lf 1335435) (lf 1335435)) (node (lf 30239724199971) (lf 14227767354) (lf 30239724199971) (lf 30239724199971)) (node (lf 116561454579844) (lf 1008911876090331200) (lf 116561454579844) (lf 116561454579844)) (node (lf 1108013067185963174) (lf 7010456379322219577356) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 774704907479523466) (lf 12886040640) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 97318390243469) (lf 819740897981153308) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 9371954913417183887446) (lf 14027448523) (lf 14027448523)) (node (lf 2007253) (lf 999900282278887444) (lf 2007253) (lf 2007253))) (node (node (lf 1220629) (lf 954863182198259723) (lf 1220629) (lf 1220629)) (node (lf 103915996995733) (lf 1116987273641558060) (lf 103915996995733) (lf 103915996995733)) (node (lf 16577650839) (lf 5460866824533992112136) (lf 16577650839) (lf 16577650839)) (node (lf 3187075) (lf 7305658340891777351716) (lf 3187075) (lf 3187075))) (node (node (lf 253979) (lf 1026943867054456843) (lf 253979) (lf 253979)) (node (lf 69823350956091) (lf 1008906378532192310) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202699612319) (lf 8560054936911655288840) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178801) (lf 999913478834339920) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630814725) (lf 3309935) (lf 4630814725) (lf 4630814725)) (node (lf 11208532105) (lf 14227767368) (lf 11208532105) (lf 11208532105)) (node (lf 127008023044291) (lf 9371954901322555981888) (lf 127008023044291) (lf 127008023044291)) (node (lf 1908967) (lf 765688909849247756) (lf 1908967) (lf 1908967))) (node (node (lf 1433745) (lf 15301640203) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 1116978477548503068) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 1103496267042521096) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 7305604289999667413014) (lf 16712130743) (lf 16712130743))) (node (node (lf 954862087049461892) (lf 125351036928011) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437260579116744491030) (lf 1026919677798334516) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1558297154224275530) (lf 6272559592575707807752) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178765) (lf 882806693175001126) (lf 3178765) (lf 3178765))) (node (node (lf 999903581552459926) (lf 10469572636) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1144019871287656622) (lf 9371972910223507357750) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 141302345490641) (lf 7674701293364533772296) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391803) (lf 8560181070686570725444) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (node (lf 15637815433) (lf 123159530176596) (lf 15637815433) (lf 15637815433)) (node (lf 57729796874249) (lf 1008926169741606984) (lf 57729796874249) (lf 57729796874249)) (node (lf 1648386740300070958) (lf 8191264172823892541452) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 5435957261) (lf 1116978478823964700) (lf 5435957261) (lf 5435957261)) (node (lf 11879702701) (lf 9150611967044938924060) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 1103489671851704356) (lf 14430134419) (lf 14430134419)) (node (lf 17249018041) (lf 936849887629803542) (lf 17249018041) (lf 17249018041))) (node (node (lf 50031738740763) (lf 119852807815179) (lf 50031738740763) (lf 50031738740763)) (node (lf 135802505322663) (lf 1144013269854945332) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305051) (lf 828744803935240200) (lf 15101305051) (lf 15101305051)) (node (lf 3211543) (lf 8560226090190170095654) (lf 3211543) (lf 3211543))) (node (node (lf 6644097059) (lf 117659287601196) (lf 6644097059) (lf 6644097059)) (node (lf 1153027620231151792) (lf 116553870311482) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876069) (lf 8560289124092278980616) (lf 1876069) (lf 1876069)) (lf 3293511)))) (node (node (node (node (lf 548899) (lf 3539285) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 105565330604086) (lf 125906229436579) (lf 125906229436579)) (node (lf 42336097181763) (lf 1144039658134208570) (lf 42336097181763) (lf 42336097181763)) (node (lf 56631493189671) (lf 828744804203675660) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1663115) (lf 12080021511) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 136354743648356) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167947789) (lf 1117018059967332428) (lf 5167947789) (lf 5167947789)) (node (lf 2007267) (lf 7305658332095684329492) (lf 2007267) (lf 2007267))) (node (node (lf 3422740499) (lf 98965375254580) (lf 3422740499) (lf 3422740499)) (node (lf 12282405043) (lf 7822284272944942678060) (lf 12282405043) (lf 12282405043)) (node (lf 52232641372183) (lf 1103503967650562116) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204243140798) (lf 7674611231267590848538) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 103914386186389) (lf 1008923970718318603) (lf 103914386186389) (lf 103914386186389)) (node (lf 1414164371814629402) (lf 864791189114060854) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195735) (lf 6494001586253917896712) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326241) (lf 891820490707484740) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597603) (lf 3490145) (lf 1597603) (lf 1597603)) (node (lf 10847144907794593103878) (lf 17046683706) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 1144019866924712000) (lf 1630279) (lf 1630279)) (node (lf 1108012517094375590) (lf 7674539165976971395084) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 385041) (lf 14228185172) (lf 385041) (lf 385041)) (node (lf 846773498580123788) (lf 9371765730346996776988) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14966972619) (lf 9150612001129799385178) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 7305793440084505690132) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182836931262867980292) (lf 1026920777309929483) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101716973625493) (lf 8043744281021662281772) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101255893) (lf 6272523563778688778248) (lf 15101255893) (lf 15101255893)) (node (lf 3260675) (lf 855785095276511268) (lf 3260675) (lf 3260675))) (node (node (lf 2080595991) (lf 1144037459110920203) (lf 2080595991) (lf 2080595991)) (node (lf 69823216705583) (lf 1144014369366573110) (lf 69823216705583) (lf 69823216705583)) (node (lf 8265145767599913156766) (lf 7674638242969750470664) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3309873) (lf 7305793463174249873470) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221568645) (lf 3391859) (lf 13221568645) (lf 13221568645)) (node (lf 15637815463) (lf 15435874376) (lf 15637815463) (lf 15637815463)) (node (lf 1035945575395639430) (lf 9371981922920320254016) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16712016101) (lf 891813890684928012) (lf 16712016101) (lf 16712016101))) (node (node (lf 1695883) (lf 16643981323) (lf 1695883) (lf 1695883)) (node (lf 12819243183) (lf 1116978477548535836) (lf 12819243183) (lf 12819243183)) (node (lf 5704933395) (lf 1103463281961631756) (lf 5704933395) (lf 5704933395)) (node (lf 16577781975) (lf 8191093041535610290198) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256777031044682629126) (lf 105562176553024) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11437512784544503480342) (lf 8043645206227906461748) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12765570287405265141786) (lf 7231790284410349322248) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326221) (lf 999900283486847014) (lf 3326221) (lf 3326221))) (node (node (lf 6509797393) (lf 119857237147676) (lf 6509797393) (lf 6509797393)) (node (lf 1144019320927797406) (lf 105558217064506) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1859683) (lf 7674728314962298044424) (lf 1859683) (lf 1859683)) (node (lf 3244351) (lf 8191291226307494019142) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 1044931881714614408) (lf 139652204838996) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1663051) (lf 1117018059967332424) (lf 1663051) (lf 1663051)) (node (lf 13503584176538181550126) (lf 828744804740546580) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 401425) (lf 954857688062918700) (lf 401425) (lf 401425)) (node (lf 11879686289) (lf 8043591158634331406380) (lf 11879686289) (lf 11879686289)) (node (lf 186922681647172) (lf 1103490771497566246) (lf 186922681647172) (lf 186922681647172)) (node (lf 2105565) (lf 7305793441184017317910) (lf 2105565) (lf 2105565))) (node (node (lf 85232590957989897410068490) (lf 116557561364556) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651925142) (lf 8265123228703135580212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 8191029983444245594120) (lf 15101304989) (lf 15101304989)) (node (lf 3326231) (lf 891813892698193962) (lf 3326231) (lf 3326231))) (node (node (lf 12013838499) (lf 136350985551916) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 125351037075514) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 5682263784414951669772) (lf 57731139018789) (lf 57731139018789)) (lf 3457353)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 12148056197) (lf 117659958689846) (lf 12148056197) (lf 12148056197)) (node (lf 55531042054213) (lf 963875879145504832) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214755541699262988326) (lf 7453160222693544607756) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 81000833945388945089052676) (lf 12214919222) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288702989) (lf 774704902915325980) (lf 3288702989) (lf 3288702989)) (node (lf 6376005711) (lf 8265123246295321624660) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 828759098391920660) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 1116991672695062580) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 9150449846254446313516) (lf 12282388627) (lf 12282388627)) (node (lf 14967038163) (lf 1103503967784779846) (lf 14967038163) (lf 14967038163)) (node (lf 17249067201) (lf 7305703371390492999706) (lf 17249067201) (lf 17249067201))) (node (node (lf 121506572181645) (lf 1117010363385823243) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559213) (lf 8412580088802280210486) (lf 12953559213) (lf 12953559213)) (node (lf 140202833862871) (lf 7674593206973476683784) (lf 140202833862871) (lf 140202833862871)) (node (lf 3211559) (lf 1044942878038360132) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3391845) (lf 1409359877) (lf 1409359877)) (node (lf 15503515811) (lf 117660629778496) (lf 15503515811) (lf 15503515811)) (node (lf 56630151028807) (lf 9150539929242110165056) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755017) (lf 828753600296828940) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 647179) (lf 14630838362) (lf 647179) (lf 647179)) (node (lf 3288719403) (lf 1026906483658801180) (lf 3288719403) (lf 3288719403)) (node (lf 53331750395977) (lf 9372063007504822370404) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800663) (lf 7674737328758622568468) (lf 8523800663) (lf 8523800663))) (node (node (lf 117110136283283) (lf 105557411708939) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 8412724198492798189612) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136354475983060) (lf 7305541231908302716936) (lf 136354475983060) (lf 136354475983060)) (node (lf 3547567) (lf 7674737337554715590692) (lf 3547567) (lf 3547567))) (node (node (lf 6375596055) (lf 1144039658134208523) (lf 6375596055) (lf 6375596055)) (node (lf 106115691372719) (lf 8265105215404137693238) (lf 106115691372719) (lf 106115691372719)) (node (lf 9371950412022486253726) (lf 882806691161735176) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3506485) (lf 7674737351848366751806) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (node (lf 12416589989) (lf 14362001484) (lf 12416589989) (lf 12416589989)) (node (lf 57729259987013) (lf 125351037075528) (lf 57729259987013) (lf 57729259987013)) (node (lf 1851562) (lf 7453340366678639755276) (lf 1851562) (lf 1851562))) (node (node (lf 1433759) (lf 17046790270) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 9150539909450900865052) (lf 1450033) (lf 1450033)) (node (lf 6107586627) (lf 134702523645972) (lf 6107586627) (lf 6107586627)) (node (lf 2039929) (lf 8191102048734865047574) (lf 2039929) (lf 2039929))) (node (node (lf 118209782210711) (lf 954868679756480523) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091751) (lf 954862082686779444) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066907) (lf 8191020976244990836744) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260687) (lf 8560145025396877279270) (lf 3260687) (lf 3260687))) (node (node (lf 1297089471254331408) (lf 136349911810076) (lf 1297089471254331408) (lf 1297089471254331408)) (node (lf 106115691421881) (lf 1008911876090232890) (lf 106115691421881) (lf 106115691421881)) (node (lf 1876195) (lf 7674737322161552801800) (lf 1876195) (lf 1876195)) (node (lf 3440961) (lf 8560289163674697580624) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1188989884648439812) (lf 3539327) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1400875) (lf 126458199326806) (lf 1400875) (lf 1400875)) (node (lf 13893198019) (lf 1117009263874179148) (lf 13893198019) (lf 13893198019)) (node (lf 17181769936) (lf 8559964871516177481748) (lf 17181769936) (lf 17181769936))) (node (node (lf 11879456909) (lf 1008900880973791243) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 819749695013699628) (lf 11879686289) (lf 11879686289)) (node (lf 186922681532436) (lf 1103489672657010736) (lf 186922681532436) (lf 186922681532436)) (node (lf 1810621) (lf 7674737329858134196246) (lf 1810621) (lf 1810621))) (node (node (lf 711654513434574986) (lf 125353654517836) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115288719541) (lf 8486529193584326639668) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332690034767) (lf 7231817306008113594376) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277083) (lf 936849889374634032) (lf 3277083) (lf 3277083))) (node (node (lf 15235080355) (lf 105565196386356) (lf 15235080355) (lf 15235080355)) (node (lf 6644359235) (lf 1008922871206674490) (lf 6644359235) (lf 6644359235)) (node (lf 125909316706469) (lf 6493920523659648335884) (lf 125909316706469) (lf 125909316706469)) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p32757 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1daa8a0c0752281417e3f387428eb3031c82f8758a29f0bc407250ffa1fe078a8a6c3fb08f9428e85180c6a2970b1c83e51498fd21ff643887fca28f025416980e4a28314b40b1407d80ce031c3ac886f0e8601f4003885685ff0bfc07250a58e0a16523f5c0c7214a055a3aec0c70eb21d74437885f0e861fac8a08444a28b01cc16a80e4a28711ac260513d8372022c89e5141801201f289fc349211944f608a834921b544ee1a283d68ec3031c3b0882d109e19d289cc0f3094644b289bc06708ca111a3b1c763018d44d6063875910de1d0c03e51338a121522898c06702ad402e2e1900aa25f4374404512d88ce42ee03390baa2571d640634857a0fe08da3d2c87310ae1a4a3aac09d0eaa1e92892c06722490eee1c983baa25343743d9512781e202060338080a24b010403c512381e20b04846512180ce41e288fc067008611b403d511d8b86131a846c067215e20b43d282350026001c84650af80ce1d2c3ba90aea147428c11c511b8ee21df23d6c82d0f5944660e48374a22f01c40e5852902c544560fa82b68fe31f643f8509fa13e031a3adc75b018d42561c980c7212a05ca805c0c7098e402c3ac4137807e019c078818b00f61d9c09b5113a1be0772888c16d1509443e86e8752a21b13642be8550a21715f465d5109838a441e16b83d2850702341415105875e0f72881c8790f9f21cc3e7510180ce03c40d881dd02aa43fe3b88792a18f20343ec87568eab20b43aa42af812203fc15790c6a1fb134c83a473d8e7a205287dc6b50dc52086439882090cb219c43250f98ec2031a408c873102143de18683268fb70f743e6c7db0f9943d68348324a1e71afc2c1870aa1e30c3419250ef838a0f5a876c86d1fd943ae3e087e310da1b92874c30f076a0e5a43ac87710ea40d23b3c76710e21d12873c30d072e1f3443b88610dc51e7607e879ca1cb01ac3af87a3018e19ac11d5093850a031c84987a8a1c707ac30c823aa1c3217c3d050df8f26437642f8746a19f01ac86750db80d2031c852815a8e5f031c3ac872f0f5e0ba286cc8770f991cd63d087351093212433850d781c20f5a86ac32521a341a43714751a1a21d42869c7a921a342ac17250cf807e01e2835d06b0dc5433607b90b0a19721c43a850c98cb21a02863c05b0151431616290b0a1871e7c860c8710f51428e85187a0a16b01ac85a50bf835e0634063809f213f1d64437874e8f3b024402880a88e731e743d2872f0e721d0c3f7909ea17b1d7406350bb818e1d643ae872f0e6a1d0c3f5909fa13e01f285cc85f0fd542de3db82e4a16b07ac11b50b387f6145c22550b1818e1d6439787af05c942be03c800502a942b604e82e30ea242ae43887b0a153025c25780e4a14f429406350a1a142031a3b8c85f0ee142963b890a390be1d72850c75f203605523dbc7390f6d427e0048446a13b0944340476d90de1db284dc069008203c483cc079018e41e43a1477f909a1dfa844d0890f3942660db8154a12f21bc3ce477b90e21dea3f3c86f0fcd42563bd909390e21d6a848c78f03bd060e0498182a11f046c0b047738ee621343d1508d82aa01e4845c76d211321bc3a150878f2242164388766a1070c0c1f950818e721e9283fc7a5018e1ce43b041878126061a83ec1eb0469061e0918186a0f70b8c06387af20f321bc3ac5077819a033c1eb50499fe61b827fbc093030d0f4635a8ff6879f0f4406f83ce8f971c6c388473f8e7e1f2a0ffd0490f9907f60fe81ff0d5141d627c9073902a1b9439ec73d10d51d063a0904ea0e31ad481a87418e8221d2837c3970d221542836c6b70c7e1b82831c815061a1cf43df8326a06b1ad4385473b8dc240d4432873b0fbe418a820d0410f9941ae193906990c61eee43987baa0cf218c37250598d624162832c8650e761f7c1ee47418e822184372506389761a14830c2df07b9417e39788050985417626884f8a0b71b0c220851aa0b30c5c19e50578d561c8432c86f2a0ab1a4419350538d6a1b92828c1f700711f6e3a087daa09f1b0438547c390ee1f0a826c4d90aa1412e43a904990ee1ee2823c30b064d216642c86929027219c40950458d921c42821c82510721f4a40fc877103d410643b8860a07f1cec3e38352a07b1a4c411886710b1206643b88188f7b219c3de503b860e0bcc072503987421c0281bc2db051d40d637090338b8a219443388348c071ab430150318e321bca817c6c107620d42816c4d109ed40ae00f8035085d40a60fa82a7051d14c62998531025940262049008a04f0b94812c79d10de1eba811c71f20430e7c380501f80ea115436b8452a03b1fb480dc84d0ee5406603a84b5202f115431086250d51405606b80dd007107de0fb81f90d51404e03a84b508a5404636486cd0b69403e24d84c4810b01bc042482990de20a2806c11b0295402e4378804a013025c25a84848b9f173c2e48700a00f1ac411086089fff025c2018ffea00b12c42dcc075080211522dac5b901c216d2801c06f09621152800c06f020a02127ffc4af09093ff62588452842f08a410b80389ff70e9c3804ff983f60a3a41fc873107d155e2c58557094e1c1a7fbc6e31feb1c247f9c8611fe321dc43a4fef8d721b927f6c6bb0dc93fae27384e900713fa618783ad07293f9e0fd82d904913f962be854f89b2153a7f1c44108e1) (ReplayFast.packedGroup 6 0x114a90ec05d0155486e86587e8a4330fec233921090b701a428b885b203a056a90bc5e50cb948562bb81aaa427010c2309211888e417e82f807aa41f39cc30c8e68a41b15bc0c0801f0155482e02880aaa413024c2d1859b01ca009c0c052078b4e13ac2b252058386048c0bf52038c1a19c28d5c09d2356077a900c12902fd47fe1ed81b3222547f60de834902a947ee275856f0b2e15928fcc17f030604ac2b250b7a16e1dd28b2c5ed22c947de3058458a3eb14b48d851f38d621c028f8c5790e0147be36a870ea3db103420586a8a12b02341649094a3d70e9419d51e9a1820a1a844d089046d479e2588454a3cb053c2bc81a6a3c7168c8f0c71d0e1d477e0f39125211208d28eec3170675476e25c845a9f5b12847d651d9893e20e28ebc4010a5a3ff28eac071039203921f2c3e50e01474e369871d0b3e1c4a8e8c03d08d6124c03d910fa21e027a8e7c1cb02c147361f083cca1231db484851cb8bbe180a8e4c735216945de16381eb011a01ac85e90e122ed471e3ba9081229546be87091ae8cfb19f438051c581d200f403c51c3859642f28e0c0e3099946fe0e683cca37b0e9c15c51bb85ae07348a8479b83d20a143cd820ea373077c3ca8018a36f052c0a9811f067546d62f28662a3670fdc22251b182c600d422951af868a452a8d6c1df013e46ae8658790a35308dc00b8446a34f0b043078670a34b177c33151a38ed21d4a8d0d0df03bd467e1868394a33b124c04f519b864a1eec3ee83dca333055c8cbd01b0031465625884cca32719e438043e387c61c028c8c52508a5463e200842ea31b00dc218518b8df21a1a8c4c2c10c1e461e8138236a30b145c0ad5183907242428c0c0330455446e0ab911b02e945fe4168672a2fb07248bdc52902cd1dae09c876b003145e614880aca2ef08d41a283cca2eb1ac43558390a2bf20e48af51738da61c3a8b8c1eb0f570afc3d5516f8c0210ca40ec81d10a945b61ec83cca2d7437403c5169820202b28b3d0b70e95456e8458078a1a70afc8695153880e1014354514d837620e28a1c0792116426289ec4a1098544e638e91378da6167c38751318f861ee2895c2bf0526434e0f487aba1a60a123cdc79b0f55448e41b85c4a15b03b4023829b2159439e87381628ea303b43a8511d89a6106c27b47518ea20272873c6db06e94396296845286f7438411a437386e61a841bd50ad811242b23aac0890ea92ae60448ab890af01ac42b50a380d6428a871c6bb21cd42fe16790e4a16703ac85f501780ea405a852c0530109426e04791388e7301b439c50198362426a43bc40920310ef603583bc90e703d48a14871893e4472437c08f2299219e25690a490bf0b3489e485d80da438a42dc4a5216504de087813690b306c48ad485380ea454a428c1b12261213e0d89122909b127489b407980ce01e203fc06700fd01ee033807a846b01ac11a40a181120282142c08d050905d6045817482ef022c0bb444780da111a04ec089013911ee047847a888b01b4222444b80da112a224c06d089108ee035823a847301ac11c415b80d2056a0abc06902ad0566034815882ab01a40aa4479811e11e204fc089013d028e04480a2850f0234143447d811e11f2423c86710b1206e433881a8feb219c3fa47c790ce1f1a3c3c8730f0d1cce42f87329087217c421479b90be1e6a3b4c85f0ed120e6437912a8e5b21bc39647fb90de211a3f1c86f0ff51f863f187e08fab1f8c3ea47c18fc61f023c6c7e30f1920de41c8836904b20e4412481d9072207240ac83910291fe641c87f88f1720e43c5484190a621023fbc8530fed1cde43b87368fb31f64428482f8fb220ba406c7d9101920b6416884e908b20b4422482b909a20aa3cac84d0f291cc643887308fcb21c43f2479990e21e62349c85d0d25215642d86928e6f215434940198e6e0062399c73300311cc639880188e5b1cb400c511381e2019c889514b80d6452a84cc11500d242620b9c1af02e540de04a9036a0631aac8185029812a40a27fec0751ff9121604b84848163024405840ad812202b2302c6ad0c090cfe358833e86831ac41a0424980e60922147c095051d3fe604a8ff888ab01d422a416180e205820b3c07102cd05a603881688157024405540a9812202a2057c091015d0596038816482c701c40b146098d5a1822303c6ad0c0d142e357850a867b1ac419e43438d620d0a19dc6b106751bce35586f28303024c0c0417f812605fa0c2c0930309115e03a845688b301d422c445380ea114a809c40920253f9e0398fe6a227444c03c508f80e2423a0b9c08b021e062c0b951658bd600e23a3c74710be1ecc17450cf87b60b0c17450ab81e6433a0d1c7270d0d06860d186ff03410b9e16180f705cd1ea685587a8a2c7014407e808485cf0f6c17351618c0210c28afc805098941f6013803508a9116e03a845a8faf16ec2de87a189d615aa1f8c71b0e290eee166806b03720eec1f8907c877b0b340dc839320fa0ef41f8c7a110be1f5a1f4c3f10df20fa259bc583166d200e3ec88028ef321bc3bc4755858203b483e82950ea9457604480ed0536011c04e515b821a05528acc64f0d01455e02b9000846f01ac11b515589661a123afc3db20f5031e3af80c6a2a7041c25880e4a2a3041c25980e49573427c0504aaf955e0ec455c476b909a)) (q (ReplayFast.packedGroup 6 0x4d9619a83a10721247e482891f041626e2481c9030dcd4d8e9b08d2f031a35229b0c191031634ca8d1c09f234604e29afc2cf1b914d1e8cd8dc08ddf1964377530d80ea01bc6e084631b8d484603a806f1ac2118c6ac48ab802e001c908483b80ea01c40378d7908c635ca377c8ab0dde20ec25d867e915722c439088aaa0631b24818521380ea484c232846b1d6d484e03a806f1ab211746ab519b88ca11ac7cb51238e861f9c2224fdb8d9e0e1c98648ab907601bc3798fdb115611942318dee9fc30c2c8cd4fdd87ee484a7edc0dd01b21b3436485bc9a9f009c00d814b074a053a1ddc07100de351c0398d4d01b60364013802907b20e7c1d083df051e05fc6aa8d4f1a920d241dd4f7384761dcc0ad4f71871a053a7b5cfdb1ee23dac3068f729fb73f847ed860f1fb93f8630886191fc120ee32c883a915701d47d2483b9076037406c88c511b64d1c9af889f11564c3436685bd26c20eac89153619f260ed445148ab913e231441d88db11560ec4891d04f224621f29afc0db01b201cc03883730d9e4c341e953479076236c3759346a6bb0ec4827935b87ba4d663f0887ea68f01cc037838d262a0e2444c88ab113e0c2c1d886c10e1621e443f87bb0fc20c949ab83dc90771b249a386f1071a4c541c488c51156227c44c830b00e601bc2e2883310761eec3f08325040e09dc16f83dd075a228a9abc20705be09da9aac349079a3eda9a9c07500e618d23b3c1390ece01e29a8d34908654d3e9a488cca69b15cc380534b91a222c422088baa69301d403985dd0c654d1e3648659206100263a487ed08ca1114004807aa68b0b0491253438582215a39cc739046d4d060e19140a67f079c99ec2cf046d4cee38d870ea673179431653378806121299ac6d50e21157e2af8ff6900311ec338882d10014cce0db811502b54cc603481bf21f14cbe20886a8a65b1584804532b858e08ea994c1bd02b5446e0db81150316446a993c735046d4c960cb8152a64728344ed813314e14c8644688b70266226298fc6d10e1d4c7635b86e0a637138c97ac6db0d51408639590208d171a2434592f4a63315dc2ea52e98daa0f0c974531789d615948538534a62b0e3c98652738c0a180c0319272a62701740585311812e02548da4fa19f4237242308fa8a61f36647a784611ea14c3639286f2a617024404a822505714c2610c8342a113422403d53078da21f2a982c12f09f1215642a881509ed4c0e2bc924692ff19a44bf51a5812e02548d24e839d060634700490390c61eec87b48f591ea025c04a8902a60343ac19349038cca469448152ff873e4bba97cc3a10122024c97c52fd831a37e297dc8630f7643c297cc577034d25fe04b80950cce25fa97bc4d309f14bb604b80930ae24bb282ec7bf102a417297ac4f925e70c9c978c7c1102d4796048802d003a024c8f281a0a5df024404a82b6a5db13942b552eb8122025415c52e98e3e1c4a96bc3a325ad4b8e1cf92e2a433128c90c52dd86a64b7437152e78dfe4b8e048809525c525fe8d2897ea5cb025c04a8660a5c70bd415b52d784320ae2742d2d71d094b7e35d92dea07f40fc43d52e1a5ba0d4a96fc3530dca4b7639f886ca4b71ac492d52db8322062c71b4847908e21ea943c39f250d4b6637f83f29d0b3a140c88e2ea5af062c0c68e02a5ab422c0aa52d380ba02b2968c20104061aa2967c08d057e43e2966d169074e02aa965c4a307f6112c8a4d14908f94b2625383fb0c32112a963c1150fd54b1604784a510714b0e16681c121794b0607f82a501594afe0e2817ea57b1af438452bb8a0a49fc24252b985a60a8495bc1f5051d110e08a81b700d21d6c85e90db0e624384221823aa56b0154042487590ea2182959cfe704ed4ac624484871c090d5e82f8444869f0d3c3458356a55f00f4244809ea55b153423c52ab80be053a954c7230e014a9e16b83cca54b456c0ab52a3812a0b6c07252a1821a04546fb529f82523fda3f5c0690fd54a760318038a537179c3d4c6d90d510a0e15f82e30f520a0a94cc4ab0c1a111a94bc1c3024605a294ac52524f712e422c50a7896a49ea0acc1b1214e0562949c1c525230b6c1e6528f8b8a20cc41a881110ca13fc27c845f0d121b82946c537085d1d061da8740a5170b5c1eb5289902621ea943c2f507e54a1610c833aa5071c9438052818aea1c0287ec6b521f949fe275856682a704740bf414d82a6007c0a6527d8d5649da93dc40908a949e632b8604886b0874938442d885a008c21a52778e421c0293ac05d24e7100c21752718ca648d2937c86320a549b6272850aa4d70ebc1cc52698db614d2933c6db06ed4996394926386061a02930c30307d1497e18583b106a5497635186050c06018c202842ea4b70e743805259862e0cfa92bc7d10f7a43da92ac57b0acd494e3938700a4a3204c3e8524f8bbe1972926c6f90cfd154e2c08552a4971a441cd50838e52420a924c2db07a5491e3948700a48b178c2f08038a4871a2c372524189ca159291fc6ad0e010bfe17782fea47b21947f6523b8266064a91cc6970cb948de4128552a0530b6c81452358bbe1812919c30d073548c617a83eaa45f1f44916c8650dc948ae25984cb01c948a62698554a1df0b6c87752278da61c5a912c06b0fde42e48409223a17a003c11b5221811e129c41c521f8802) (ReplayFast.packedGroup 6 0x142445d888111aa3f5477d8f9d1eca110421e86b90a261b8443081ed0fda0b04748c26d1f0d3a3e6c28d171cfb353c3804d858056006c2174d8381e201c4013801b1fa23c147ef8509036245bc0a58f450312358e8d091249abf0cd438049b39b8e117c6df485f80ea01bc4d9854710be19546f1485f8c7e217a6adc8630f76411a41ec11711890ffe1ff8075107a355675f807500de35642378ec3270e484a41ec07507fe3b042e593a48a3301d474481a1107a381a1ffc0dd01960ffc23284670a323b14764891f8b96133228cc117118a0ffc230846708ca247c6aa85cb1d5a1bc407880731d3201c473e88bb1102235422085130a3210f4370886103da1fb41678ec69aab247c75d8d4b8056006c21886472695247e015801b123e4a3475d491f8a6e143403885970b9639f475c916f1d224dac74580f1022a44948458850907b063444643ff87fe01bc6af81171079217e32089b1270226b241ec50d00de01cc6a680711a8e33046a988c50b3e165c2e385cb0b9a35740d880f92422127448f936b0e023524045811510be436c6aa834526cd0ffe0378d5f270a01bc0398d4d00e2351c6a980dd0362172c6ae921324221274231845d01f21bc41ff84410a26146441e891f0fda023c0458d5b1a9226e62b09336923f01bc0398d4d058209b46a8483d80de354c37880731a9a079c0f781ed1a9620f443086010bf61b844dc47ed8362215a0f6c1ef03da1cda1ffc06f00e635340388d4700ca221c4ce83fd00de358a1fec619059e42f485c844b002a0ffc1fe90db069a0d1c31ac6e10e6e218208bc06f0b824dec31a8117274a357230dc7ed2172406c85e800d02ad045e2e086ef0c6a4dec03a807300de045c6ef8ccd1b8215242a385070a1a263430d891f2326365248fc07300ea01bc6ce80711ae6036c013801b00520cd40a48391074e065c1a2828f1b0236ac8e393328c3701bc03a8ccd0b82377c2a48507131a009c00d861b0292360c31c8267232619542398d8f074e1fdc48f886920d9360e039807500de36746f1860f1bc9186e0378075199a0cd40a291930c3618fc6f1498d804e006c39487f58e02496c1d08148822f045c31a898d1b0a3a3c6c186190fe93a3e03a80730c7218346cac63111a13616377806f1b0a44cc6ca4de788be375a6cacdf308be37726c2c06f04ce36526c1c07300de368c1338d848feb26349bd8635022e360c377937b00ea01cc31887f49b0701bc9d282671b212636377937b0c6a01cc038806f1b8636646b7898d036215242a38dc70a12143433d8dbf1b9236c41fb84ab0c3203dc9a2844a931b01bc31a937b00e63664377802b0036117c3088dbf0a1214fc219938113824a3c4c6496991aa1b9483686e70d66234431c8641269d045e06e80cb0c6a133408b48eb8dce11d43fcc7f910d5186e47581d912d1045e037937b1bd2370c37791331bae0fdc027845f1bd6220408b826d1b6d045e038806f1aea06c40398d9f03ce03dc6c182c100ca1d6c9a187310c36185c08b81190e6e218437088d49b0701cc0378d9f058201c46ba80d900ca009c05f843f094608dc6f3879f0e6204546c185611fed18d69bd86ef00e601c49ce86351d1e44cc7688ed308c203c49d28f631df2079c89288810e8609b484b8f850582406421f82369dc7022c8594ed38dde152428385470a1a010435786ef01b601d40398071004e006c01480f11da619ec8c98335029206240ce9365074e065c1a2828f1c3a3b6c8a18f0e9c3b01d403880651e3e387477287551dc53c7e078884f22863c7a769c0f10c7201d40388eff11aa449437387430caa193c430876d119a234442885d90d6e045c08c87369da318d49ce8e8f26f63b4423082670dde152428386af00ea01cc038802700363b4c79f8f2f0cf6464c9d48f349da318d4377939d0a92141c8998e8f26f63b449ce82671d1d3b4635786ef00e601c4013801b1da23cf4796867b23263ccc9d4c335109e05241a29364a7371ff43cf4ea5859a44fa747ce8f00e601d43184e8fa6f63a3c37788d50c7e2342747c6ef11a22354819931c8feb4e6c4e04635a6f6037406587f50c6a119c2668ec4906b1eec1954635a6f603740658075099a3afa318c6350d3a18c23fad39d26f61bbc7528e8f0c724e6c32a89b90b8a20d43fa85f908e13a3e03a8e8e9d4b4e749bd93a51d4a099c7484ea59d4a01cc74c82c101e6079c8928743212e08dc30c8ec69d4b09b475253a78056006c35786ad086633829d2c0dd2747032c26653a1836237d29cfc28f0cc14e769bd80dd01964e742668eaca73b4dec37780750a92235428493990c724e6e81986e6a7334e6423684611f4d4e667cb84671f3d4e5e7d1939588c23e6a8b7c02b003645ba9c9c01108954e460ce80a89eef3ddc14a8f7c9d1f099c74751a38322468a9c7c17f271b06440c58e32a7171b9c39e902ca7131c6c380523f8e3648fa9c3c02b0036195421853858dde151a9c1c6b90dce1c044318861066a1eec40c8899064e1a4428d53818c8e1b5c9a4537f8d6a1c1a9bec349059a05629bcc07300ea01bc9bc8d9ca6f712fc45a5379859e37929bbc72920714dd60f39342a6a71b449a95373875e40d29b8c08b26d94dbe1fd8478a6db06dc963536b81b2009c7fb5369833205fa9b3c0db01b20f7c1ea488380ca0d24166888302b1))) (q (q (ReplayFast.packedGroup 6 0x3adc013801b110e346446a853d1ee1346631c863f0c822344466899b8bba180a443c3bb066e01d425d8f971f9e11c437887f711aa21a437347ed8de21fb42a3488384da3e123f6c93100ea01c437885490a06141c29a898d23261b6c19a839089f722ec0df85c10a7614dc46a88b70dce218c40884fb09ae134c0ab83e78b1e20bc3bb433787ce0cdc33ec64f269514661a290a2866f0f9c23284610776045c2868337095201cc0388065274e3ae473c8e95274a19e40df85d10cf6221c7508e050112333a19bc1170af614341f3846708ca118425483bb00ea01cc03885191f363be47b186f1037e0cdc2a485030a6a1b6c36983fd80ca03c444088d511060ff446d433788ca11841dd8f9b004e006c2e085370296053c0c483370fd9146649880dd019613342e885371a9e464a1f3c46708ca118408b84a907760374065807300e2019475e8fd31a323bf47b384cd037e145c2e888811176333c29b8f891a9e19f21ddc11701ba032c038802b0036350428c842f0a124e1c1dd846508ce39fc7628517099a4a3445d43bb80de00ac00d842f0a12141421881ed01ba032c03980711a8e35349088d610a2e357430884cd251a14f42e9899b0e024d242ee83bb0db21814110839087cb0f9c1f2451980ea14646af8d549b07079c11a4d7f80e601d474b82c104da3a8a39ec73d0dcd358e03a80710d461a7429a45199a82045c9d285191abf14246c245198ba201d40f685d30e02170406c80cb00e200ac013801b1cf606fc966842f0a7a14640bf806f00ea356407880731d2e036c0148189074e0e841d281df051e0e443c991af1d393506015801b1a8210ba6a1c8170f820caa6a0cd4100de045c03a80710a12354c7558e7708ce12a40df85171d6201cc74980711cee01bc6a980651102333c33d8e9e9a8301d40378d850a12354c75584651d5934d635386a10a69347639e84f6999f03cc16088390fd61d0c002807887fb0ff41e849a99a3a11ac68a499d804e006c1d183a7029126460f5885692770b1c85a4885858206c4032834907b608d4442907e90eb21d487d492d8c322342451c17f1b011ec63cc87b0910f032c00d92cd0e0120f6065801b27211fd6870823686f7036c037802905220a3c1bd8d35052634da289c6bb07ff4344823437b852a0a6c6c3432d852e369a0f6c02b00361abc3568432822f20f41ff807500de00ac00d811703da172c2e885d31b8a37841968def08be0dea196c06f065a09b46dc432d80e201bc6bb81b119a2009c00d80f70fea01bc0398da105821bc403a8de119a2032c00d9193066a4b346f883911a8612ac30c83450112428a0f6c11707fe01bc015801b03da0cb46f4845d06f7144c6ec432d87fe20f408b81ed065a171c2e6888708ba01bc015801b11460dec2898dbe914701cc037802b0036144c6cd437b893a00ac00d88a30006001c289893100e201bc03280270036376c6b887010de206c407c8335126605241639365217a0d141bd48a39262228c38086f1125a24ca498c02700361ac4498493381b601bc013801b00520cd46a781490a120e9c1478da8914701bc66988a31bb524b6499826d125924ce24e80fb0887110c3588d5e888707ac163808d00e201bc013801b029e052435785090e0235c40cb93651afe0d1422149318d5e053a496c06f1b66331c451c5091cf9221e41e85cd0b8e0ffc08b81ed065a036c039806f00ca009c00d8029199e367c6e18deb0de2221c2848dd70e020cd40a48189074e4d940ce828f068a35046d6804904da1d546db488780de333c2e685c71cf90cb6037802b0036118c22f85131bad07b608b83ff00ea01bc015801b1bbe07b423485131ba907b619681ed022e01bc03a8dc11bc61bc446a86b90dc2218440c851b09b222fa196c11700de01d46e08de30de220f46f085cd0b8e0ffc666832d133a14dc73e432d83da045c0378075107a37841ff80731b3a01c46b9832d069a0d24370886310c220447f89035117614dc2cf899125ee26a2196c06f00ea370407c80711ae606c406e80db01b2009c00d832d1b9a221c2df8537029e0e041c583d4910f01bc03a80711ae60364013859f26f2221c6f284a11fee436c08a8d80865b01bc03a85cd1b820eac196859f266a24c2196c0dd01b201cc0388027003616fc29b8527029e0cb41be892d127643f449941ed80de045c03a80711ae601cc6ce8dc1107a37840d880f91bc61bc42cd859703d922661e98dcc83db019444088d51176236c35c90fb10c23fc440c870b0e0e146c1668349094213748504117907a0ffc08b807500e601c40f6846b08da118444c86af0a6e14f42ba88a31fae3da477f80f10362235445d86b90dc221847f888190a36136445f859b11b63a9438548a380ea172c2e98fa511aa4e0c45d489988c211ac20a80751132172c2e885d31a3e39f244cc07500e2009c00d93971dfe053c0a58337031203c40d88d631e7d07b641e811707fe07b42e580750056006c44c851323363e6a44cc3ff107a045c0f685cd0b8e360c35785370a7a22ec46a86b90e020cd444c88a31d1f43ac87b4d83804e006c6a791f3029d1fb607880711df23cf40d88d628a27142421741ed80ea01c4013801b01e207b47e68fa51e0214240d8814f02960cdc0c48d631e8107b6078807300e211942338d830ba2174c74785370a7a) (ReplayFast.packedGroup 6 0x6c6668dc1033a1d543be8ddf0ba20cdc0758d3f259a23da19bc5d10b8201bc03a8ccd066e23da3bec5c100de01d40388d73036204340ab87710f261ddc4178ccd01b2032c01380f903be0cdc0c48191031634fc6c08181241a152c38085cd1bc2127c2c7475580de01d40388d73022e06740d8810d02ae1dc43c993a51bbe03e49bd81df0312064469f806f00ea01c46b981b1021a055c3ba87b70eaa1df46d5475581f201bc03a80711ae606c408681570ee21e4c0398d9d01b2009c04682c70fd612f43aa81de8efb032c00d80a9052201cc03a806f1b3a0a946da82c101ee0b923b4c19101d6027a27dc7690ef90d1e015801b0aea10ba0cec19d09f615d4393811700de01d46e0819d0b820d1c6ef80f9066e3334380433780de01d40388d73036204340398d9d01b6036403287f303be1e4c3b8885923fa0d1419b47f381b201d4037802703121d560c588a2877706448d64347833a0d1c1dd88d50a7a13ee45b807500de00ac00d88b5085e106c6ea43bb80ea01bc6f180730c7e36521a6c04501d6468a1a3c639022e01bc03a80711ae6067425d85c100e636746e08ccd0e4e19ec6da8de507760d141a38349069a37342e585d10de211cc6f091930fe61fdc28893670f4a21a498f86150dc227021ddc06f00ea01c46b980cb00ca006c0d880f710b21dc43c981df031206440558d3e866f37341ef83cc833b143403780750a8e1bbc9d2889f1bbd045e0ce93a5022d0cb630882c101ee48942258011002e4d0a08bc337077601d403781171b8236fc22e8dc2822f0eec19b84fb033a045c03a807300de019437881b5065a37946ea8d9d1bbe12b416780f90b86222442f89ad083a457a196c3bb066e0cb427d86f1022e15ec03a8071033a151c2a485030a6a1b5c039806f0eaa11742e18d9b1bba18644d8475580e601bc6cf892d1bd913ee03a806f056237546ef84691bc50ac61bd8ddb08ba37aa0cec4fb066e0eec08b807500de06d40ce8cc91aa637046df84a908ba0fdc6e185d105621d5469d883d11ed1d560378065011203ac9af8762882f4afc6be42b180de01d46e080711ade145c25487f1089618646e4419d89f60cdc1dd811701b601d4037806500520ac4449819d1baa356420b8de30de2221469f804911320cd44ce8d2104da06249b28db5051e0d143aa8daa913315ec47b8d54910b01bc03a80711ae615ec06d80d9107a23dc2ea8ddf0e561c7424f80f904ce09b46c78db503ce221444c48f78ba61c0220bc07500de11a46ef85d3082e34fc380883d933a20f220bc06f00ea11a46ef85d300e235cc06d80650052022407580490e020cd46a7899d1a4214f40c4819726ca0a3c6c083451b56045416381eb046a1e7c8658731082e027a0cec3bb066e224c0ce463380ea01cc36b86329127009c00d85d10aea15dc0a5832c8fdb01c40378d71088711746ba437b88c6379a0cec3bb066e0ac408b84fb033a494a196c06f24263572158c06f004e006c35886af029e33020cec4a9036a036c038806f00ca00a419682b11ae2351c6bc83351a421bc4133899d031206749b28d6704da0a3c6988345009e35b43aa8d6a865b01bc308845f1aae0cd46908d4f126606741d0853d011a0b1c69e839101d61462158c51701b601bc014832d0562099c6b08d451a9e097c4ce85371b760a3c47d82951b5d0ac603782b1107a099c6b0432d8a2e15ec37f86f90baa12a40da80cb00360dec966832c86f701bc6b08ddb1b26182419a8d4f133a14dc3f6891904162662196c6f106f609b406d806f005235446d98d891a7226743f6828f06590dee37f86f900de03dc160837b1126355c69e8d8d1266011c221489381b201bc01387ed074e0e8c690817f1a5e352404492c68fdb23ec6b185370c0e23dc20f890089f70cdc1dd811700ea01cc038806f1b3a36646b48d4d1b36145c22e845f1b3e368c2e885d309f6353c4ce82670a6e20f413688fb06f6365a27dc06f00e633143804337822e15ec03a8073066e13ec235846d12623d4474b8f6919ee3db437887ed1abe174c380807300ea2674133883d04da224c7978e4105363d2a498c4fb008611b419b811701b201d44c689a90b8217442e980f1036a24c47558d0b0e02338c69083a3264a20f46c38f23031a395a690c02700360522671c0f119c524c607885d30ba2170403a8027003624c46908ec30e020cd40a48ce38312361a498c0f10ba6174406d80d900ea01c44988ce31cf635fc3808da119c60f941ef8ea31b4e3aca6d0c26d1d46213c89f8345079a3aca498c6f101b6009c00d802912621c0419a899d029220f41368189032e4d9414783451c3926a606e93a3131b13ec236846b066e0eec08b857b01b6036403a80711f463afc77f89a91fb206fc378826d1f16357c6d085490a8e140c29a86db0da626341ea8fbf1b4f0d244274da1858203cc03880751dfe036c06c85d5109e1cac38e913f068a0f547df4d87a34201e26afc0270036141c0a585770a9135063a18078910f0a6c05044fb866e0eec08b8075110e3f2c2378d4100ea3e5c7e786f11f96127c75b80711dee15ec27d850d0a8a141c6aac7270ba9350603a8fcb113f170c462488780ea0eec19b8f971d6e045c2bd88870fda01d47e780731ec201c477b80db01b2346446a86eb262a0e249aa889e910f01d41dd83371f2e)) (q (ReplayFast.packedGroup 6 0x8dc370879f10c21cc440c8113036a147220bc19d056201c4117846508ce3c1c37880f105620674233807108ca3c1c11788d5082e09b4773441791020ac4038819d08ca01cc76e84671e0e045c01f822f00ca0b04855874304ce425c76a81e723be08dc35d843b0c2e1b843968863022604443d2433380e21fb423084651df10ac6117819d0562118423284670666105c7e980731ec6045c032843d1105133e35786ab0a91105e06e80cb099a045c158819d08ce118401f8333021a08bc03980650b82172c0d880f1082e3d9421e888911ed105e2e08117056206742338461021a12a428b88a31176105c3bb853b116e20bc46a88990b1d0f9634c86950a690ac6199822f033a045c15883e50c66152437784cf0af6358a319c12f01b2032c03780270036138c28585790ae222340c080ab26c1133e03786f10a7218cc45b88d10c06233420f863d1bb50f96267854685630ccc117819d00de0f9446a86f10a760ac445d85cb0a2e376422f8dee87cb0ccc0ce8117025e01d403986df07ca4d2c2a285750a161a7c351863687cb0ccc68c8117021a067429b88b70dce218c40883e508ba1274359850d0b8201bc45f85971bb206fc1f388a287cb0ccc68c86e710d21fdc23a8537116e106c45a4333845e105419983e50c721bc446a88eb045e0f9437881170362043401f80f10cfa21642a3467d87ca067444285370cf922160788117007e08bc1f286f1036204342a288598a1a4a92359c4d309ed133e44986ee87fb00fc44243e587ca133c4b4886b106e21a43fb88d50b82152428085470a1a06c41998415033a0374065807500e601c426685c50af612a46b185350c661b6c36988d10c7e11d41fe8f6e899f0f942e0819d0056006c3778517117614e421743e5845e0674015801b118a0f94375853b0a7a4d449a543e5822e23140d88415021a0674015801b11aa0f942198545116e14340ab8777105e1acc26786e5095221642c746b38d661adc9a488d0899f045c46a83e50a8a143445b888103620ccc20a810d033a01d403986e510c621a443088110fee3fc426788db0e161c1c25582d10c621fac46880f10c1a11d2267c07500e21b4c2cf8535099e13da1f2c19d00ea01cc29b863126950cce0f6822f033a00ac00d84bb26f623141a3842f08624a3429e934b0bba1c9c3238687269218141f287010db20ccc1c843bb808a0eea155c2ab051d26a683286e6933b077c3cbc797101a13124ccc09f03124afa4c6c5cb0a9616da499c561030124c60d880f70fd524b60458089011a036c06c806f004e00a448c8d331a6e0a3c1d3817e9233032c00d92cc92030d1494948f78362043447b87710f26077c0c88e6704da3942444c0f11112456c47bc8a31d223f52444c1ed111110f60d880f1021a42ac160874321ba1db484b8851088210f491148998dce21662698d1c8eab06c4078803f1b0d105e29b88ba845f1d5403788991b864c340ce849d022e01c46b7810d00e6366406d80d90196019444081b101f24dec46284170ee247f442c81571b7a0d1421c85171b8a08bc063879503c6077c1ec818903160f549048d7c845f220403780711ade04340398d9900ca0b041178db10e66012c1318d8a882f01bc0388d6f036201cc6cc8065004e1e4c85e81df059a06240c584171b7922663aa88f71132406c440806f00e235bc0d8819d136601cc6cc807500ca4d7c33d8fa11b6212ac07b80c6913301bc3aa819d022e01c46b7810d0362055c286851711324e1247bc0dd019600ac00d84cd085e14dc44cc06f00e21d546b7819d1176145c2e58dc491130374065801b099a4b3439383470e011d560788117007e01e403a88890eaa4e62444c7551111224e28b88ba8eab1d5408b807111021d0c3b68745033a119401f807300ca3bbc7aa8859036204340ab8439087a224c398475583da037406584cd0e921e5408b80710b82174c2e885cb0e02226477881b503be06440c58e170eaa3b3244cc8811131228e0df889f8a2e055a44cc117021a1d0c3b68745007e0674039806510a221640d884390a2e10f43988f57112708bc41c4889833a11840398f4f08ca3e6c3a187fb00ea01bc33d8fa11ef612ac30c82c50ce1217e14d809c907b20f4235846d1fb120f67e5846f1f9d0cde2368d14833b045c0ce803f00ea01cc038833710be20f444480c3036206cc7768edb1dfe3b94235846f21563bdc78187430e8a1bc484b90851b0a13d409c8013022208d496f88d49113067408b80f1007e01d4039807111263da477f8f8b021a22248554893833a045c078803f26f6361a41ec85f033a03c408b803f00ea01c4449937b113220f4776489991264dec0ce846f10be045c078803f107a01d4038826d1e05224e42f8337033a045c03880751dfe06c408680f1007e01e4444cd870e861d142e0876d210a214409c850d09ea1502442c0f100f1217e013818901b2045c0bf818900ea032c00d80ab271920f60d88d868fe706c40788d868eab03640139368866f036c06c807500e2009c0148337036206bc0da8ecf1e021d549b5856102fe0e9c9cf4755866e06c40388075036a3c0467485cf27490cde06e80cb099a067408b80f1007e1d5419b477d8ba223da3aad16b0f250cde2e0819d022e03c406c8075004e077c0c4938f0312032c00d80aa833b01d403781170196) (q (ReplayFast.packedGroup 6 0x40b2270c4bb0af6171226fc4df09c21daa76ec41b20e61aca76dd0330dc93b5e0108037085d1ea635685dd0f513b5632a82230c113b4e18586bb06a13b4630c9342916300a44584ecf8d6a1aec35b8bd09d9b12dc69e4ec989c6361a763c0d10b6d3b1609c908703bd3b0e35a93009d834d6c3844ebf8b124dfa75dcd6907624d6a75cc58306213ade10390d49d6719443794d7d9afa0caa6bdc5811af53a8e25f85c49d4316246564e9d8bc6084c302464b8bba192a74cc6b50d6e326a74bc6d70d513a5607b93749d2315c4272806300be142a6dcc7211b7139fe83286e29cfb0b7c3424e7ba06643ea73cc3b11fc136166c286e09ccf107c27b4e5186161e948334e41a5e613fa3f7c8450fdd388e18586c50e6d38866eb829d07b9387636c83789c37177498b4945928a3fb26f7c7211bdd385e182914e9be307645054def8d9e19646f6c3890de5379e25d86849bc3016c0584ddd8c7249926ecc20b1baf0c2c1924dc9881e4cba6e2c7210ca619fa6ddc6f304a61a026dcc6590cfd36be02d80aa9b2f0c2c6cb4dad85be0aca6d5c63b263936a60998d518d1635426d0c1010155350e099868b1a85365e10383248823104420186550c05339e2ee8ce69b2b12bc34246358c9a18d26c9c1331b17415427e4971805225c24a2c30b21e92386470923b12893526044808b1c7a38cc6a488d30c1a195c71d4d8987b61c144b54d878da61aa26c2c86310423f926c0d0f7064e0c2c5c74d7f83b22a32674c39f19d1350e6a186e49afb41a43734d7b8b0632aa6bcc6b5245934561cf8d149aef04740a449058e3224124b9c02912e5255e01489569aeb07141e94d6f806a008c0a74d6d8d564aa26b5c2f9057535a636083b10e11359e38e931e9acb0bfc3424d638e3e1c3a6b0c1331ab507fe0ff919e9abf0ebc87d9041233d357682192289ab743dc83490fa9ab31b4431b4d57a0961c226aac1c3024606026a8c6e51a9f218c3dd881111d5353687a86e68c97192c3014d498c9217746a44d4b8cae26b24cdc64913353526365862c9a8f04cc4f04d4585f21a126a1c83510c534fe27786a89a7b1b2499d4d3989de05749344d3782662732698c64110e9348607d875899c713446714d1d8d2a1c0268cc2fb05753456355928299ef48cc0ff90f099d30bd415d4ce38266338a673c64b0c09338e35c90749987356c7f649c185fa0aaa4d9c6b5245d05660348158936304cc4ec4911805224424d6c21d0c1125a610e8604925b04cc48c48e38052238a48ccd4309fd2416364871291f70ed487491030e1123de32a860891d7415427c4801894e20023a0c6c10e81239e031916091b703ac8d548d583724252032c0f700c90eee07583ba801303d400448d181f60ba2466c06b2585216e0df885a918b12ac90148bf820a4292287c4bb0a1d221e023888686f7119c1bd48bb8d5e4c6a45bc0ef233922d607791d090e303e443848ab81ee433a437c4a310dd219e0e0886690bb0b2c42e422f893608ba44cc1c71265036e07f80da8ed301143b448938e524a1a446c123268122261d8904e910b040496646338e3e18ca21ec1c70879220e1d1930a91031c6c98f485f8e32411242cc2d91ff120ee02d822a8fdb193c22a475d8e0e253a39cc6190bd11c1e045808d24651a4e25c8525243d19f632890308c6b1b2c98a463387864cd230bc75d000600441ab42e785260b9a2f4c8ab0e71157e0f5932a8a2b16a493f450f88ca20f221ec12b0abd105e0f382cd04690d4e07e920a868f014c806433389ca159a0a9c1c702a50cb62f4803886231ad48248706856310047fe42ab8e521a12117c3f9090e11e20f7c12b0ac63fda0f6c3d323de0f320cec577074e494a08bc1c907a903760f9824881b70a9402e80a881b3015c04240718bb218ec31a402b8c324cf2014c029056208bc0ce811701b203c42338465007e01c406e80cb00e600ac00d84cd06663b7478384310bde18041368ed51dce079c892874521961e64032820f22f2388206cc06f056201c4014819d274a0ccc6ba93871075030e0da81b310e901960c8885e80530ac4117819d022e00a4032846101861df403881ed19cd030e23385cb01b60364039807103de030c05a81b3036a3c247798edf04ce0f7c1e68ed7068a477a0f7c46708c20aac06580710056006c9668e2303de386a155c0f1007e17040c88d8683df4a346a54065805201c403782b119861df448c892d1a6201c403782b10052067411785cb1aee06d425485c1022e01140758191055635e403782b100e201cc6b4819d0c2212a40328d6703ce215c1678d7a80cb01bc158807100e635a40ce8611095208bc032825f1ada0cb416093430a2a143c06390a3062207bc34987950e7e07841ed8352855701bc03880731ad201941368d6d05821d6c865885f04ce359a014c071056201bc20b8d75045e067419981ed068e20ec378811704da35b407d80731ad20b0424e80d9004e1c9c3808029055640841d383a302fe4c841c88d650a6e0d140c581af2146110447342ab8562105c0ce833303da0d1c038806f1aea118c117883b0de2045c1368d6d00e635a41338d6703ce1c9c3808029009603ec24e80650056006c1558d310536241421e928d11f50aae065801b015900a606d807100de00a404680891ad60aac698443d8582110421c86b92686) (ReplayFast.packedGroup 6 0x19da1aac06900d60d529f0c39f05ea0aca9e9d16304e5465e1aa93d300d2465a9efc7710e66136c8f753dd8ade166c2b353db8236059228ac5710a29459e079916700f54f6624d84c2a7af018c11553d58bca1aa29e9c35106aa06f40ab4847908e1c2a9e8c6d30e1e16a49e7c4b709094f362f2862ea79709fc8cf53c99b2a19729e3c7290606195434053c5890615929e1c65524694f06181872921914efe31c87290d014ef631c9234a7770dfc82c53b9873e0bf439483eea76f018c90151318d8244c29dac6190c1e3e9a81fc6c1207e413a9d9c0fb098544d60339134a76300fc087818b01e205d4992807aa75f128c1fd8444a75b043c0d7817484070a3c101865ca30b06fc8c253ab820a4ea62e59082a74f040425780ab00461212199c57106654e9638f93a387424e7e35791f0a0bb417487b4ec3861a3b0a9cec3ad2721147608684dd0a394e6636f8546a6070e8498153978f9e4e422a1c6df0a854e461868396a1bf03c40ee90df00f54e3e0b590e89fa711847e953878ae21c029c2c71b26694e0e18783ad06a14e0639482fd0d01019602280648013127400448d1858a23421c5c39d07153bf61d28efc910f03b444352cd8ade4b327e8c5731fa14df6035937ca14301a485052bb88064aea7d6c49b1f59186e034861aa6ff06c48f7537b88d6010c03d53798f461d2403c8007046d0d5e00484652036214400a800506ad4dde17c821904f90bb617d82ed01c94d3e38e856f269d4db6030902b0295179e2f38452a6d70e9c6b6528587464a129b4c4d902da15429b3c881260e191c8dd8680a6cb04cc87b536187461c029afc061085d4d6e38e8700a6ab1c749405351878e0f14072534f8b3617529a5c581209d34660528d18a267197c42c863682f71ab432a817b074a401c11086050d4a419c8998340a693024c04881a6a68b0ddc126837ca27f421c89f53418d3e1a84096533d85e21a0a997c6ad26ed05ee32a817b2657087491a51f381fa02b27f0c5e10852180a488c5731fc105ee0bd865525061ab4995857926ee479448850fd88563b52488c5790caa177c3018605085210ac103821323a2244401c850921f925ce129837c92831a9434e837682f70c14181932b0caa177c301860508564b4c103821323a2493c0bd89119222255c014897323e625020bdd2030a1205ec0d0532b8caa4c32992c77b0e894c861d09214a6371b5c2a24a15875e2852986c5df24e6493a985c1cd07a53f867f0856b240e071c07252f5895e1332979c4e509d23fda955c1ab034e0474955529b80c2053a7c5cf8b18b13c06276841284531b6c78042178452085a09dc3a50356069c09d929a9aaf0ebc6ab90f0a5c348b434252cd8b2e49fa963c6b316314b0e14983dca55310a4273850aa54b0a4c8cf51f383fe09fc32f51d1a49e46bc8e881f523e534fe36b8d3ea537024c01c528f90b23bda946c6f90355480e04b9202a5071be43404afb87620ebc57d525f875e0e5a92dd08724b53bde3188ef720253f460bd8fd0a4b713ac97a47d78fae15a26bec12f1af948b6169865ea4474ae432f521385a60a3a783c0cd1e0d48460e18162a41b3de4729829b1e6d22de02488b6a417070c0918160a41307147fb5203880600e28fec4031b2a12128f9c0e3051d47be0868156a3a31044242440f881e12128e3c37906ea07240b151af8bbe197a7c3c0cd1f0d085e1d28216a357057c1bc51a3897211528d0c6c124bd439e28b936c9f17306c1d68bd29f0b439c1b94db79b6e3e142308f8aa33b479c34151319bae44c492f517982f2159a8b7c6b525c2414a10bc217219e45ba83fc6d9210e1aa2806d00d20fd45be09d833c970b0ebc5c25161807e01ea8adc379024e1aa28a7c0cf019a0f4a89fc6db1a7d43f60bd81a48bc7181435285e10bc60d04875c13b0071433e18c831b0071421e18e9086a16b01748b450b386ba1aa2855c4eb1fc1425682086e6a10f0c7c01c508389661332784c6b51e11333e0358ccea0ff2f941da8ba2a0eb0ebc3859103073141ce36d84ef063e1aa2834c4d90b12416a833c57724a54196353837497170ebc1d88b8aa0ab0ebc1ca5049875a28da799cf331506162453d5045951640ce2be8a808c2f01b430b502d97b20ed45cc500d87620ebc5c94ff982be49a27fac7c710f535b62bb8d6c8243047c09086a89fcb0c7c1ba4fe18ae615920ffd0f1075e07fa7efd2fb21f53f5e93e857309093f5605281a69fa313cc2b34ef98aee408277bc6d70c5d35c677c8d7108ca3bda1eac0cf019a0f527e7c40108ad3f3676786e087170e2c8414fcb87620f72630c42118c13e2686384c49f0f03442df4c61883e3182595c66516553dc63328b689edf1994598432d8dae1aa42f3832c8eb303e43ac4d79a1e635e443d4f6d8422087c01c4f6789da4a6a7b2c71b11021a048dd867e9e971f8c3a74e518d763942363c6c10d8e32ba7a2c421083e31727a0c0c71056163a79fc16b03493cf620f8c80966f160459b4f359112412c6eb4f338b02160c53c4f2f883e1aca796c4b70b6d3c8e1c690309e3f47b422d4f0f81a216f2784cff50dc93c1e07084cc9e0b049c0b24f038da21c426c3c4ed1b0d3c0627686a89dfb050411483409df71bcc36685409de7204c3594ef180ba06a2773c57324f93b9620a86b29dbf195c98a476b8836))))) (q (q (q (ReplayFast.packedGroup 6 0x37daa46d4912919524e00b802aa92303ec16784650e714c9e30782c1291e003c993548f858201ac42b90b103ca07ac14890371bf95236697908984ca3802462c003001e4222424d42f1c1101f6047849b00f9210e162860d093a212416280fb118a0b9430684631086199c32148c5858a23143d754899bfe0b1407d84650e7237eca44948b849a3802a44cdff2912383c23282c501f637e4020807b0e8623163fd88c4a9130b1407d84650e7237eca43c25b1c0152162948e0ca90706bc9058df6a90300ac703547f84e23802a3ec61907ee12ac225547ba4ae4e423dac3db03661ed2a3cc3a7014a06aa8aac71b01ca455499d5477860a1a1c082827ca8eb0cec82c805f029551ce741944393e619a45324f6f8cce3dba65fcb831952354465f4e838cce2f4633289ea938b2f444e24c1985f2510a5e8c6672645248e4918e8296432bec590866717212e865d08c19075a2f425c8cbcf18aa0eb460b4b218cce2c465838b9f076a2f82583c3b1075e2e3a582cba107622e42295c52b0a421aa257dcafb15fa2c1c1da8b2095f72bec58283ad1621412607d87aa945328548248a4a81bb037413e4a15942a28a27c5d00d1f1551a67f68bcea8cf2e741da8bdea85703c40ee4b2f8cca2cba4f6c9f914ed27164f689c50266278a8bcc57322f14f6638d942aa58f03dc89550c787ee4a62625c4ad107105460308150988b121c9ec47d78fae0ae25b1d0c709852c6e36593cc94731fac30d8a1d802a111250aca15142d27e66a38a128b9f1c842e786809067040484145cfa8d220cc35585cf020e420a4f2c2030cc120cea3394690af61bbc3908c450de6172c6f79315071a27e44198a7714de29c451e81d9143a28144e98f35074e082c4f6483393f21c8462294690b961bcc1c68def097615ec37789e5106527e63908c450de648d412f868090672a6451c8a930b8a20cc3dd8a131a8e28a41d38dd913f128e651c88330b8a2a4a51cc7bb102213e427f8691083e0c9c5b149e58e423114a3485cb28ce1bcc2a093151bde1bfc25984bb0af622c4377945b05be041c12f82f905e2035c91a85ab1472279458d85c5106620445228667083e4b1a58dcb1b0cce312a4f2d35d13ca199c5125471875e0ec45c640d78b76035c0724c45a8d21bbc2e594709807276c33289d0970b0ec45c24bbb9776300c1d68c40980f301c5e283ad1889519ea3486ef096614f47839466a45b48b434054718d9a51be2598f070b7951b652a8a4d8cca2932591c6670cca2c8aa35c421149928e652d8a3926ba2862944d2890d652e461d78b90a8d31c8433f4ddb88ca11746ed54678a7a14e42de5423a4e610b2377c72125ca508c69e867f0af6172c377546589c63a5aa31cfed20823fa296bc091012a4b5c47a535b8dbe15228dec57726b525fe048809523791f5e00e802f0fad23d64bf88f4a8c30e9409dc6b120cd00969768025012200c4016801d005e052c0a7857302751f5e17c822a81af035c069809701261f5aa2fc6f70df24d22a2ec2f90d014bf635086a50c5920f631c846710793a0697e8e80a71b1df43434de58c2237927bbcf771cad26f69c689bca8b71c843405459803a032404254579bf217dc70254558b7a15bc2b55453812e02543315451831a077aa27c50d02c551362848432a8970be415a5449a1b24e4299cc6d12671511e01b80350641511612282f90c9e09dc8b192830575510e1d18219056551062d49172a87f27ec50e8133139150f635586af0a89055e08681bf02ad434635d90d11bad50ee3328a66a8730c0c61d5437859e0b04682537b858208da822d0cb0ed129ae2ec8e22940f03d49bd45b18b624cea4eaca0713aa04cc5354f339e664114549472f81f61cbaa11c719284619fa6e2c6530e323714a11d4230d0150d61d68fe907ba36b613f8daca867029415d543185b646fa8f8c6af074e47c2a17c525202550b6357837506f207248ad88bb02c54d9e38f839f078648c20a9c1530ac94636010918c92e325c4546866514c525c6464897126cd44fe89f8038a6cf1c6c32393670cfd37b63678deca8571b4c2d98712a8530e4413a54278da218baa12c4eb081d07862e181e0a15b0f6c16190ac85c70b8c89253878d5e4e1aa11cd3d2376217a762c10d03623b128f9c05123e550861da830f0729409e2f2865e81db0a6c0769026a83f1ecc172541d80b245a2a0dc5790a1550661c091dca0cb1bf437d81a4924706444914f1b8d3e419262bc61127dd2f8e046808b1e352e8662b8be3076a2e8239cc4ab0e71505e074807aa82b12c422c47db9fd20eb43ed4e898316064471849bd937a381a743c18d1d0d26f60c68e889247062c7164909937a242410589228f6b07843ca87b4a82700c42185411822a055a6b6c3a11ad9503e2ef922d22a150361d081a6a8174b4414749b9896e26e2930c38524c1502601e87f2880f101c2185129a5a240da171d12905c54ffe00f93fea80f0c3c1cb54058396059aa01c08d011638aaa00c5ff27ad1cbe162872e850707a41498282a7ff00d421853fd82061a1a9fdc037006a0c848a950ff836243fc0aa53f98bba19243025211824648429fbc053029d4fd60b38165019a4fce00f8084a7e312d4204845aa7df489422393ed80224fae00b8856a7d3160c9f3ca3f03b227529f2ca4b152607644f053e3895a) (ReplayFast.packedGroup 6 0x4492999c2cf094203e40f28856a3230b3c28b86192665444e25084ab094e382c7038e09012e214a321c1b10216001495094b52225186e30d84448c1312e48c84417a102157a027c04f1c1a4fbc69784171c0e0384066808500464642027d3ef1a5e18240278e0b01f2105c70386431bf606b407080cd093e4ad40428df90046015c22a8e050c1611a4a509375294d4fbe304804f1c1603e420b8e070c8637ec070846b1c0a16e490f86930c1614342968e0d1c2237d49f782cf04764dc470181c51bed18260278e0b0c12126c704849f1c1a105ca178e068c13515c697804f1c1603e430494a10c8637ec0d680cd256a37e40f3885729570b3c70854a1809e382c07c84171c0e190c6fd80e1011e022c05e8e091bee10240e181c51bea380c11d850d08a5515e0278e0b01f2539470691df8102400e3a6880d10e1369e40684c08c13182c3048d2f082e381c07080cd08aa227e01180848c13182c20b8e07035a038444f8455214e10047048e05011e182244fc6431bf60b341198e0329e6539a304c0432269105e0278e0b0c1237d407c81c31bee022c0d686431bf601ac0e48e03059a072c70684171a5e119480544178c8637ec035804f1c1618246fa80f9093a070c6fb808b035a072470182cd217a438485c80cd082e02141a2805727ea381428687b188ba46ca304c04f1c1612743218dfb035a03e430485171c1a07340e38e031bee4a8416683490116428220bc6431bf6033495a84168c13013c70580f9093a1ec470181c51bee4dc43218dfb058237fc0278e0b093a03e41ab86088f63013c705849d01f20d5c69786431bf60b3411d86112955013e0278dff113e1826a508d2e809f227c6978da71c1e4224027915728ae182452a404f913e34bc8ab8da71c1e515c3218dfb1bf2079c6d3889f1a5e03dc1608e0f019a38143d8804f08be37f470380850042008c801860b046e1e7c87087990f66083c4558291206e380a20bc4171bf1369e44f8c4ba8fe34ba44fc6431bf601ac0d6889f1c1e312c70181c9038a07346fa8df725423834078808b1b4e381c9f791df20362144700850d04da0ac46ff8e050582534e0219078a3bf227c7078c4b1c06073470681c501e24fbc6fb808b0c8637ec03581ad0e9244946fc91df018d4fbe2568e10a3bf190c6fd82c127dd369e6258e03038a37dc04580f1039a38340e48df52542227c70786431bf606b425485171146333c80d8dff0e924494a7a4c4b913e383ca698da71bea03c40e18df70116072c70686431bf60b3403581ad1156384462587ae9b4f190c6fd8349059a227c70780f11b4e477ca6f54f584c637e2a6fcdf927df098c6ff489f81e253c43218dfb035a537c703861108ce4fbc1668e03113e53ce8458080a9bf53cc704808f0c8637eca7881ad29be3842a79c4090c8618e407090a7203e4f32a78d4eb1c2153963218dfb035a072c0e68df51d4a380a321ce0104b253940e48df50c86384244fc1ad039207140e68df52542227c70654ef858a0ba2a73c1c9038a539c6fa54a7a94e383aa76c5750a1547de8fb8e06a9d712ac25684a71c0e21264248e0ca9b3145c22446438c865362a74d4d51a5d5366a6a94e4a1cf450c6ff4643a9aa073470684ad038a37dc04581ad01c234bc07890e7058a190ca6c54e7a13237daa72cd2f01e2380c8a18dff11561ecca4590dd29c744946fc514384a63802873d0e729c6381a321c0e101be34bc05b82cb05a20b146fe8e031bfe07ec0e481c5039a37d46fb92a11c1a092c6fc804100f2450c3a1874b068a1db4422824910a2228c305850d1c0e487c702945708da190aa71c08b26e24484286804329c3487c70254df80ce0b3c30794dd90ae350641c80071a81469e03a92e501ca4a8c15e82dd05ae37f46fd8dff03d6523411b87a70fb2469a03ec2cf093212e425884b50cea38347058e0908de03d403e8587098d536e0e48168a9b3383c12b8dfe8fdf38141fb87eea9af095412e8dff1086383aa6ac2591c011ec60f582c71c0a37e4a2b804f052652743d8820ea9a737fca68c26d1c01533e23694cd88aa1004702548d8c1e3842872ce11094203ec30582bd01c614348728df500d206f411d8dfb05b237f4967882d0cea1c14a63423b837a01a41a48f73217a436c870801304753dce006800f1ee5409607d82bd05ba0b6c6fd8dfd291a37e449d90252939439622790e4a68702340f59342a9970af416a82d71bf6380c0f58349266708ec3b99332a993384425584ad1c0e531e2928e0ca98b06c40d9836d9bea0db470154af836a52bc70654c38b82078a8b6c1611be90b8e15f829322da0b8aa54c50d0a2e52a2805c49f201551562508e0a9e3f51542df4367887a0d9c7f3932d242d0d9e25c8cd706ce0dbc35486290a4a3c7aa60d1cd1c0152fe700824d1bf152f68448df8a977004c11b54b980de040c07254b788ca172c70554b5831205fa161c1b3058620e2164c08d059242f294ed153253952ce0398cd7224a01e46fc803b03e6010c01c91531c0952c670083631be952be0d681b1035e37d46fb85290246058aa56c1cb02c552aea3f8e0ea95305a46fa54a784de37faa52c0f500f5528e6ff94a184d63802a4fc0fb098d527614982e4a9370d8c70047ef8c1a3814a2b845f25321fbc321549986be38024c8c08d1321525e6fe9495a526)) (q (ReplayFast.packedGroup 6 0x37f407b89908ee753546fd4677806a53247088ffd28a9189e70192a31bf9188e0938df5004e00b402786228a6300d429884548c4746ec0838e03228a0d246fd4595a9ca3f9c6fe808d226914c60938df529ca042c24c84b9096a12c47068e091c1606fc04780f90fd600d428684568507049c6fa94e5021600d41418499097212d42588e0d1c12382c0df808f01f2436c2868457050612e470681271bea12640df84b11c1603e408594e5096a382404790db00d21d8c40690f9105a420470880d1003e182c0428d2f0a62383c31382391bf514c623784c70b0619d2141c01f0a62382c14190011a5d0a0e1418dff006a114c277850d08aa049c6fa810b0a4a38340df815b203603dc30581271bea539466b93791bf618a40948e111bee12b49b84283806a114ca6482828a6300d422994c701f200d422a860b08a613bc28681271bea53940858cd7037e127c86d808b1ee637dc6fd81290c51146646290a28507049c6fa810b006a0a0c16a82d705a637ec7018dfd08a61154286860b2652116e3b9855e8507049c6fa94e5021600d4013802d009e335c07288532972039c7058d2f03620554850901b0116000c3a48df700f604a4095846f202e383a127d1431bf506e61a48234824f384409381b91bfe0b4c16a8dfd1bf6093c3cf82830c1624ea141c24f0f3e049c0dc8dff05aa37ec1698dfd03d6520409380e320f9093e0918df7024e06e46ff82d71c060b4c6fe839305aa37ec0f594e523d106e61278e07037237ec09380e3006a090c296845a849f06e46fd824f1a5e019c0918df7024e0b7470180f70a32022ca7284ab21f21edc1ed80f729dd093e0918df7024e06e46fd82dd1c060b646fe83931c060f6c07b8283049e37e20dcc0f70372383425685308adb03dc30c9375297914c628c806b024637dc04594e5217a42e487c9081009e14c470386190056428c00b8345089614340b34531824e038c02791f486c3010ca6641b9806a0d8425084ab1c1606e4703436181ee14640918df70116539409380e3006a013c1b08e070c32428c1a2917a8a33048c0d78df686c314cc22941278a62381c7088035024e12b42508e0d1c1606e62998ffc824f048c6fb81af024e38440168027009e0d8407280e70c4637ec035808b29ca43e441681b90ced049e2988e07024e3824305852d27e106e60918df7035e0d842988e07006a1c0c0dc860b08a906e63118dfb024637dc04594e5005a009c027836101ca039c0dc85191c0514c6708802d004e013c1b080e501ce06e470186231bf601ac0918df70116539430c84ab035e43e4851882d068a528433b41279c2200b4013804f06c2039407386231bf601ac0918df701165394253856d0e06049c7038619035e1d82093c56d06c2049c092803519ae14c422d86d127a914c62b687031c22129c0168027009e0d8407280e70c4637ec03581231bee022c09294e50a1a14c470681bb0a9a031c41585948adb013c0dc8e030ada05741eb456d9096381c70884a708ee00b4013804f06c2039407381b91c06188c6fd81231bee049ca72803508b6182c2b68f1f1c19212e70886231bf618640168027009e0d8407280e70372380c3118dfb024637dca7284a30ada38340d7808b21460d148be456d811606ec28cd13b21450d861b086230246049c07c8e0b096612bc2b685190b2303c469745199bee03e470584af1c1212cc706854d0962384407b8dff0a3209bc31845199bf603e470584b11c0e186454343618372380c28c8e0106c2520a28cc4990c4637ec03581231bee022ca72801f21f242f484090b91c22146425a84af1c0e382c30c949301a221340428d2e8a33048c6fb86231bf638247088499011653940358763100643e4416924f0a32153470684b91c0e18643384519893200d400f847d07f210c470241b9824637dc0dc86231bf653940858027005a013c708851901ce03e40728e0b096212cc7038e0d0c321c142c8884b27c5164607c8e0b096638342578e090a9a02e43bf882b02ea075c2c845199c22048c6fb81b90c4637ec035808b29ca4524a7b90bd21721464286852d1c0e18649f5844a8a33048c6fb808b29ca06e43118dfb00d653dc87c882d006a146470691db0c32115c70351db8e0a53949f14519a9ee00d48ed8e07280a188c6fd8619024637dc04594e503721462a7bc125024612b425584a71c1a381c704853127e1452602791490dae1b640b35149824e049466b93d48c47526c09381250066335c12486231c0e18a6314862b0d51188e093812500660924708860b024637dca7294f729aa34bc31184ab01f203cc7058dff095e12cc12b8e091c1a383c1fd854d08ce45242234623a9aa188c69754f79c22009c016804f01ca53dc69794d7020a382aa7bc02d004e013c07280e7024e04940198249024637dca728622a17709446fc462399ae3844255860b0116013c0b386d70d52188c7078467290642eaa72d4e51c2153d68a18108a9e7382c0828d2f08ce0202a72d4e5058a439aa73c50d243e381aa72d4ab1bf5537e38794a78d3a1972a50c70307ad515e1628e10a7df0704a4183611c05402e0da900a80fb183c16782370f4e20343ec807ca66700cc027916d0c164ccc11f8dfaa66706c407c81e5005e013c1679333011a023c6fe8e0905a607d425a8df9297234bc11b90970e86) (ReplayFast.packedGroup 6 0x4b52015ce031bfa024c6fb8393114d005e84b87e70056005c94c42c982c60584291852f21650a0ea688e0e82ef009c027816302c2143429983451c1a1c1443383bd0a963fdc6fb4127836a4b1205acea51bf5009e1418e070c1238441418e0708b637ec30c82c91c1a02d41b78027024e37d4a7281b10a6102d6013845b1bf60a0c70381271bea53940bb80b51c22186411d8e0305ae0b6c6ff8dfd204a24ec70587a70fe24b24a3e8e091ffe381205ac0e3004e116c6fd82c91c1a0a0c70381271bea042c05a80f901ee382c6ff862305a6056c7088dfd0eea186420b41779c2205dc6fb82c91c1a1584704854b004e116c6fd82831c0e1864965402788b637ec1648e0d0506381c027850d004e03e407b836f1c1637fc07185cb0c460b4c2db8e111bfa18642af939b0ad9009e0938df50362116c6fd82831c0e185c701802705ae0b6c6ff8dfd1c2202340f58ed0804f14342ca80271c2116560938df508b637ec2ca83450c2e380c1418e0700d2539485e90dd0eee116c6fd81771bee049c6fa806929ca00cc4c888571bfa079c81b92931bf24ae414883d920f637fa3bbc61108820204315cc4b1c1d165628685948c2f049c6fa850d08b637ec1a485959c22165422d8dfb0506381ca7286192146009e1418e0708b637ec30c82c91c1a05dc6fb8027005a013c046808f11a637f470484b70ac203947c3865b1ab1165622d8dfb059238340bb8df70506381c02780e30b2a02340478dfd1c12158470885bf0cb618646ac88d28b2b116c6fd81271bea01a4a7290bd21c238441418e0729ca186411c445b8592383422d82d91bfa0234a7282d51bfe03dc0938df500d20b7470181bd0ec6200c2b688390f1e038c085804f07b61fac0de850d298616da2b6c1771bee0a0c703854b0ac221bc704445b9c22116c2b68d2f0506381c8a194888adb0a0ca6b8e0688b70b24706836f02ee37dc1418e07024e37d403494e5006a009c016804f1c1612cc07281b1020a34bc22d850d0b9616dc2b08e09011e20e4890874300860104a798e051bf2239c707445b859238340bb8df70506381c0938df529ca042c3f58617011e11847048e050ac23ffa1b7c027005a013c07380f901ca12cc70542c988b637ec16480f721cd0b260bb8df70af60b241b783450066116c6fd82dd04920ddc6fe808d0ad90dde94990ef0e3e4c7a1b7c45b1bf60b2416e81271bea06fc1418e070a2e05dc6fb812b02525394085803319ae46143bb87f106ee436c046808f002237f4704844b0c16092432d836f0d510dde1418e0701ee18ac6ff83771c210b2622d8dfb0506381c2ca82c901ee37fc16a8e110c560dde30682571c1d0b2670187f50506381c08581271bea16548c287770fe21dc422d8dfb037e145c0bb8df7025201a4a72803321b60b240088dfd08960b6430582491c220ddc93386d50e0a26823fac5950506381c08581271bea46143bb87f108b637ec0df851729ca094c3fa8dff088a03dc00890da8b2b116c6fd81271bea06fc1418e070a2e53941a291431bfe380407b8259049a1fd46978df9008201ec3a68595226a1fc430593928feb096c12c8e0f08ce34ba22dc84b1bfe0a0c7038e110c32116c0938df5009e1fd431583451099116e1418e07024e37d408582d305ae37f4701834908b6461242dc6190a61212e07b87f5824e37d40df82831c0e145ca72879f8a6219de30c8e108adb049c6fa94e5037e0a0c703851702161faa298d22527da112a0bbce110a6237ec0938df5036e0a0c70394e50c3212ac2b681771bfe03dc3fa83491096380a0bbc56d01c60a0c70385311bf618640938df5036e042c02782d305ae37f470181eb29960e4c1a491910a1a21743fa8e0d0f3e03e43bd8e0b131a05da2b6c2831c0e14c46fd8619024e37d402786770ada03dc3158dff109b0d24a608e028adb0a0c70384ab0a6237ec0938df5036e022c03494e521f242044268dff0ada00ac6a08d2e909b049c6fa85311bf638041418e07095606dca72808b00d243e4840861904be4cfc6fc47f58506381c25581271bea06dca72808b0a6237ec30c90a28cef0a0c70384ab0a6237ec30c81271bea06dc04594e5068a428c315c2831c0e049c6fa810b004e00b402780e701f2039470584b3095e383442d8e088a630a0c70381271bea042c013802d0066013c298862b01ce03e407b8e0b1bfe0b548a29151049212bc7088e0d068a095c7048e0f0c1a216a315c62b024e37d40db808b0506381ca728e111c02096c12c8e0f1a5e1834896462d8b9616da315c2831c0e18262558e108a6305ac0938283290e4d0497e862d0d4604b2141c1271bea01a4a728cd7050614c430586770c1237ec70887f51bee022c0db88c521f21edc416862b1c06450c6ff94ef076219d2315c1271bea01a433b8cd70a6218246fd87f51bee06dca72808b1c22090c315860b05060d14013802d009e2132462c5310c1237ec1218027005a013c07380f901ca12c4705484d879a0f5c3818d630cea12e43ec80e501ce1d8a3fac129025618a2304c1271bea00d43fa81bf0c1238323fac1271bea0a0c1a48e0329ca14c4305867710960d140278e010fea47346ff47f5a9ca03dc33b85310c1626446fe81271bea0a0c1a48e03068a523c3fa808b07b252523fac0f7291e0ba400787f50f65212e16b82db1bfe))) (q (q (ReplayFast.packedGroup 6 0x6f400b806f1a5e009c0278e0b020e37fc84c83db1bee52d4a15407580de005c25d94f480e700a46fa8e03037a005c073806f1d4a34ba014c029049e005c01481071c1608ec286852d0a52381c706849d036a53940394029847608e46ff80291bf608ec2869485058212a40da8073802e039c3cf4029804e013ca4d8160802f00a47038235002e12e411f40178052381c00b80731bf608d40b48df5037a380ca78804f00ea38448d38e0f254637f416080f702ee1d2c3db949d1c02099c6fc423b804e013c0b14177847605dc70580291c0e01bc6978a0729c108ee11a80291c0e08ec6fa81bf298d08ee01482398a5a381a11ac1771c1653c40148e0700ea005c0398dfb058201bc69780f7004e013c11c8dfd04763814021846b140e44d43a1808f001e425c7048235096a0d1495183bd1c0508ee0148e07080208e46fe809502ee382c0148e0700ea005c027823b08aa4a8c072845321ca380a11dc06f1a5e019c00b80f700e637ec16080291c0e12d470484b91c1a4b143d782e907b208e46fe804f0476380c12387032491091e00b80731bf60b0407b806f1a5e019ca7880291c0e12d4704808f0ec61f643398e108477005c0398dfb058203dc0378d2f00ce00a470384b51c1212e470692c50f5e22aa11cc1771c1653c40148e07002e01cc6fd82c100de34bc07b8067009e02340f58991259e42f430587ad105a43745038e050802115470880e30e5e0a1c33983d9075e45dc70141778052381c11c860b282a05dc11d823f836a383211dc533274108e670880291c0e12c4027807502ee08e49518dfd00e637eca788017058247220bbc1771c12023c0148e07096253c403a801700e637ec16080f7009e08fc4c8823b0c4d08fe00b80731bf60b0407b81771c12023c0378d2f00ce53c40148e070c164014a698e04847753c400b80731bf60b0407b8027009e105c85142398366380a0bbc0291c0e429c30580730052381c00b81771c0653c46fd82c101ee404c286823b0a5a37d20bbc0291c0e102425894f100ea005c0398dfb01ee013c9518dfd1ffa429c30593430a5a50bc6fa81bf1c1905a60148e07004e013c8a04029804e013c0b480c5005105a6013804f02ee0d148b681b102d105de00b80731bf60b0433b8e110e6a08e20b4c027009e00a6014944f02ee12a40b48e0c82ef005c0398dfb058203dc3cf416982d2382c259806f1a5e05dca5b84cc82ef005c0398dfb058201bc69780f70e723842014ce1102ee182c0378d2f002e01cc6fd8df502d2382c16080f7009e1ce4255885b0052264428685171bfa38342e584b30b7a4a8c9834177802e01cc6fd82c100de34bc07b80671c22186425588d329b905a600b836f00e701cc16c8dfd002e03dca45912b1bf101ce039804f02d2382c8548e09047e05dc703423f82d2382c039804f096208fa0bbc1691c1601cc02781771c1a12cc11fd2e501c905de00b806f1a5e009c027817708ce383c708823f058a03dc0378d2f00ce48843a1825129c505de251808f002e03dc0378d2f02ee383c70882c5036a44d402090ba847f0d940df916c82ef005c0378d2f1c221834162909b048e38020b4c073002e0b7c02794871c1e4b94072816906da0a0c703416980de34bc707801701ee009c02783491c0e12e425a84511c2238347048245047e05a40bb82d28693005c141c8431c21091e9f78177837e37d200bc0171bfd01f623294a4802f0a0c127948d00de34bc03e807300ea03c46fd8e0708ce380412f8df9008201ec3a180171c2101f670892e50c7201bc697804f06c2091c6fd8631059e01f48a380e51bfa164416b808d1276380c3d190e110560ddc0bb8df5037a0d24a75851886ef01bc697846d1c0a1a4ca7588cd1c19091e1b08e1125ca01bc697804f228a091c703824b1bf203c41bb424789320b549728027009e214c22684511c160e4c01d9015048e4cca1c9c06f1a5e0b54972804f10a6382c23780f9294a1d2c3a68845101a191426386df0b82151a1b0c361049d0dde0378d2f08ce010424c8027009e486403d8e090e8612dc3f38e0d08925364a5894a886c338440378d2f009e0b3c03e91471bfa164449d90970e860d8470384ab07250d860378d2f299e01bc697836100f501f6167806f1a5e12641bb83931c0e01f40f58dfd2572079c6fc439388ce17a21bbc06f0b210a4e16290bc80df528c8448e1125ca01bc1bb8e0b020a013c1c984b101ca37e43b9947f1c1e0af407b860f03ce08dc8c490e105261ecc6fe88ab05b6380a20bc345077b0d248b643939c22381c1bb8e0b28fe383c84491570fdd0dde3b9947f1c1e009c02783771bea0e4c1de91411c0d0ef6160849d08c61844a4f8809217243848d44377858203dca3f8e0f03620ddc703849d08c6315a1bbc1b1058201aca3f8e0f01ee0ddc1de90f90f6e22ac70193271c210ef624d849f10910dde0478e09011637dc0468dfd017e06c416080f7285e404c853850d0c163dcc11d834506ee380a1c9c0270b86445c706436f9bf63844a4888430c550db66ff80f706da07cc0fd8df9225637f21b6c4b51c1212e47068e1101ee009c124836529d20b4e23782d286cb06fc0e0836c85a7019c04782c50932348489a92b10076100480a402ba98a0d146ff80f7004e013ca4c8e0307b600ac700836306ca0d6c6fa94b30c86) (ReplayFast.packedGroup 6 0x5ac506866520a6218c3e78c23146634861d79390984719945224beb8cca41c4829886b106e2fac75183af18452fae3328beb1d46303260acb4f18022afc6d48c149a330494a6d4b51a6022d4266bc45b0ad5333e09481848a3713642c4851a98e30ed48794c65876a413a5e2c6bb0d6a2f12437c1af10dd14ce32c853298af06bc9d841b9859a06e2625c4631bb531063579464984f12849d94bd38742346249dc93b260d20ce251936e86df1ca41b747b1893a1ec22e4c5c910652c6e3268b1a97370e149b34b5f8bca509a0fcc1f928012cf601e94169677062c9d64a298ae249022d8c6d30b6128560449402830f070c0c34991820248722f1c3a50bc524462758910931b0c7c8ad40718d6e01c249dd3531ec92406200840b0a1523366328c710b0631ba1f3c3e723dd037606e827a837b15840de48c580be4142437c0eb28a106de0db941090cf0e9c909485d83ea40da42dc05d080610c2428c1c525452136804840908a64b348ca476188be431a0e0c1c10e0a1d82425d3471f450b7644082dd260d21263e38350908b0e14297484390c61f3ca03482b8b5a4cea3fac3a724f91fc635f83af220a4d6438547ef825e3cfa3dac3ad0316501a141c6af0505164607b85908f5b0e7c39492308f4f31040998aca8f4747e42b447a18b5645e23cfc65526551dde37f86f7071a1bcc350833c8ee719544b444518a1211423a3c08d21251ce6030944c8e6b177474b472fa88e47b233bc22d05be09d2339c0610a1240ac0a7466f861a0ca2322c6571fb5190e2bd83328c57175c32f4627a07e21e43dd87cf21ee446c92f4623a5f6414a30bc3af21e5182697981a08bd3459433145958a5248422c8c7b511550c0618083f28adb49449c84357893a0d5a2afc1b103bd156e29494048a671c84a2e44bd897a161473d45318c761adc86a452f8e3e0fb228cd035093321e43e7882120dd116e0bf8185038e1592228c0611ade10ca226d1ed08a51126010803302950b7616e91be88432d742108b5e882f4ff4042440793ba29cc0998a0e87c30eb41da8c2687ab12bc24243bd894a4ab203ec07d093a448a1cec1a700b206921c9d05f275d0dde03382c120f10dbe1cf938682a7054c3d0436d823a06021b3c0591b410d9602c80aa86c30e0c82c4349a3da115a174c6d30f950b9e5c58b9a85c740345e942d98cd2199459d42d3991a19a459e42938b3a45e2143c5b5039a4c1a141c7272501093e329927100c6472a123c21b1ad508fe38d82f10d0108ee6eb904b1ad108e61d381a4846f0e8c10c9418846b16cc7fc41f3806a008c0a441bd838e3cb20bbc1c71fed05a692784070cb905561638990819704cc83184fe818b1ac49b040b58dae1b2c2a34081839a16f203cc6a50d3a0dd203ac21d19cd01ce07b829280df285451483b1076a28aa027c3a107dd00ae37b928c805303e48ec4027873a4eea00bc05d2405001e00b8dfb2286001ca2b8dfe802f52ac003c00700de00ac70486091c0e00a46fa8d2f004e37ec00b87430eda425c80990a70a1a182ca5d88508057129c7084017804e37ec0148df500de34bc01580170212001c3048e0701ce01e40b480051c0a4014158860b0a1a4de480d8850804f52fc0378d2f005637fc013801701ce033c02791250e961edc0398dfd05ce0b8c70140738e961edc3a187fb005637fc013801701ce3f9c3058e1129de22ac1ec8e0307aa1c0c337402b800e005c067804f22263842013c007018a00a46fa801701ce01bc6978345004e42346fd4027868a03140148df5002e039c0378d2f291637e40138e0b020e0554857802b25421edc7088017004e382c0838dff0c12381c25688ab1c1a0d9c701402789423842003c0291bea06c403980071bf6009c03a8dff005237d400b80e700de34bc0339079007600140218041214238146fc83450195009e00b8027009e0234047808b1bfa38246fb81fb257e40dc7fb855b28f1001e00b80e7016a37fc04083d90e8e005c073806f1a5e01e4a578003000d020603980291bea05dc0d88007816a37fc0148df5002e039c068806f1a5e019c41c90bd20f2333c3a190e1000e14340408237088247da0bbc0291bea005c073806f1a5e023404580bb1bfa37dc480908c816b01cc0148df5002e039c0378d2f03624234700834507c201d4046808b292d01d60148df5002e06c40838e0b01ce03440378d2f00ce20e483c8743000a010c04087eb1c0a1194a734073805237d400b80e700de34bc70181bd016a439c00b80e700de34bc0148df51c0606f405a8073005237d470181bd00de34bc033801701ce01d441c874302d238140bb803b008237e4065c1f3002e033c06580c900de34bc01382490c1600e490184011c120944703909b1c1d05de0148df51c0606f40378d2f00ce005c073807520f105a60378d2f0086005c073806f00f234ba03ace0300de34bc0458df70006009c02794b523fd01ce0148df51c0606f400b80e7019601bc6978027068a01cc6fd8075011a023c0068dfd1c1207ec0b48e05276e37e40aac155211644920b4c075001a000c1a280291bea06f400b80e700de34bc0b48dff020e382c23592d500f505a603a808b1bee00341a280291bea01bc6978027009e0f6ca5a910080eb0d140148df5037a005c073806f1a5e019c41c90bd0f1e1dc403a80291bea)) (q (ReplayFast.packedGroup 6 0x28ac09881d9146110662c084188aff0e7c1d381310afe16341d583b505d24f922c6c6bb139a1b940c588428aff0c3c35d850d05220eb47f692df10c621849bf87cf0f861dbc7f4835121820a1616381eb050915b61d6830f1fda4b7c431886d036a04349bf87cf0fc21dc47f4940707ba1e4c04682bf0316446c07b89310afe077a2abc6a50d4614660ae812c883305b428c42eb955e05c61758171159507f60fe8629048a0c820b8c3b5156105be31085b88263170400d83a7074614ec29b855702621c0c2b6858d0b3e1ad4372886310da275c4e989cb111e222c4e789e10f9e20443f0878d0d6604d418683af0c4644140b8841901ee05ba2cfcae90f4e2b7c3c68ac08b1b2aa45568aa715461ad4372886310221acc20d8aa48adb04c42ab853b074614dc00d83a7052215b450489fd14220ebc0b685190b1a162c35a83af112e1b9478481d510c61f3c92f839906260b2c3a3456d8ada1e9c09985a705c605b4536456d8ada29d47618a2e8adb35445448a3525ee0c340b6880f21b2497a098c5370a76006c1d383a30df204c4313866f0266354454e86d30b3e1c4c1d58a89146a4bdc0b6856c8cdf19bc1d591d314ed19be5368a75145e29dc527816d0b3e4e443e887bd10ca19bc87b4627940a189c89b89f88c4f27f450986d30b3e1c4c1d58a1114124bdc0b6880f102a43644359243072d04c61d383a3138e0e8c29d83a70aae14dc00d86f913a6275c0988627158104c63c681310f4d1e3683192f682630c342e08d511a8e04d409886d30b3e1c4c447888b139e0eac337886310da1eec40887e1064a1acc1ee841901ee1f3c0b7c397072a05bc0f491b88cdf41b444084068aaf14dc29d801b074e0e8c1cf8557139a14dc4ff866f1b5228f2337c5370a761be46248c3f0f4e31645f292f70da6167c389816d101e0eaca244557873e0e8c1d3829113fe29244e686b5148222a451e8a2b02da134c09984f9101e205c7f8881f21b21e343e085550aa2155c9c8923b0cde16341db848f008e03ac55c49e193c2271c17189ca8f4f29d44ef81331421028607580a086970eb4a0342eb875e0eb455b401b9686006a065c41f01950b8e4d98d208037006c37f83a724fe481436d9317204e0a9ca2240b996f62aac0ec8b5880371be4a20801b074e0e8c1cf834b0f4e27ec05c83ad075e2adc5dd81331aa20b8c5d380cb082a107c6a58b1081730a441cf83a3074e2fac00d834b13f60c343d383cf0dfe2e442a5850d05d6170496685970a7605ac1c8814d27223ba47c98ea70fa227b40d883e710ca02e48298b9917690bae1cf83a727ca27ec3d3839f07460e9c00d834b09d6152c28686ff16a207640ed81d318364e440b585670af60bac4e44c1b85220e7c1d183a700360d2c4fd830d0f4e14344e48b998f9e1f743ea887f0fa21f1c3de91a1205e35a419383dd23de0b3c85b4b51861a152c2868a2305d615ec0da927f02d64e743e887d50f7a1f1c43f8327234235a425683e693f70e8c4fd839f07460e9c00d834b17322d445094b9987462e6429d8a1097330e8c50583a3074e1e9c5c9c1d9138d1e9e1cf83a30f4e27fa5a8c6c1076a1bfc83886e50af6218c93f87cf271d1e9e1cf83a3074e006c1a584eb0dfe1e9c1cf853314912d0e00d85970a92239e32c85ce8f4f1e9c5588da917311e9e35d86e51d1e218c43087a70f9e3fc41da90e91846413a1a5c6ff172228ac1a58a3110ef07644e5434b879e14ec1c8834b16862e245c986278b4e35421a5c9fd029a0c2c2d38e771d4e0d2c1d88b511835169e4e58133145d0bae1d6830f0c4e222200dc6f90a722fac27583a707460e7c37f94410a6e006c285812f186a4f9482988630f760bac87b8a0285d72aec5eb815383b22fd200dc2eb0dfe0e9c0a9801b0a7213ac42d840308623a4402b944b07460e7c37e82a304fa0e4413b86db06b60bde32d86a882a713ac0a98cd727fe142a00dc2eb09d60e9c37f8877025e142c6fd86ff09d621dc097850b073e0e8c175853910b6100c473843100ae006c36b86db07220be406bc2731fce0ad200dc2eb0df21bfc1d384eb10ee04bc28584030862006c473885b28822e4429b82f7056a035c813931681af169c2d580d685ef1bfc43b82eb0df20e7c1d38beb288214e415182f709d604bc28584030862007c29b927f02fe3c1c34248778df21bfc1d3839f07462faca208b910a7214dc31c84eb0dfa30d46fb86e71926218c36d87bb0f9e37e42928a2924fe4c5c43b816b0bca0c2432f832704fe0e6c5a64dfba7fe335a6fcc6f90dfe0e7c1d183a717d62e4431c94410a6e14e461a8df7192613ac17b92689bef30dc5a98d5b17ad324e6498df5954a2dae0ec8b6a9927324c5fa8ddb83b22aea649c30d1ab641ac35d8bb6986b2b5c61a81d919250bae1cf8beb0df214e4a2082eb05ef15ec51d8a69145a34bc53342eb8dfe0e9c5c887730d3a386a0dcc2c103ce03b40dc40d785d60bdc06b4beb97d64cac32a8bea9b433f9c8d74d5986b20f3a4d6c6551359350620a80ca86534bc41944d2f875e41c265fc1c5240130565c8931697d72fac1d383a30df214cc3328c152646510465f8a971d8628325c8c529240a49fa588cb1117212fae1d383a3073e1bfc37c8bea984705ac92a4beb8a6e2faca2093e497d714e429b8665152e2a345f5857b24fe) (q (ReplayFast.packedGroup 6 0x359645891549a9722c483f4d47916249126a2c8b11b893506458940e85db22c41764c9f91624d42488c8b11221178e45885e2992722c49014c779162496a10bc8b1042d31be45890ce98c722c48434c6191623db262cc8b1228d0bfe45882fe989b22c49154c4b916246ea620c8b12075039645880e4807322c401c4c3991623faa61ac2630d0928060998a00984717ac6c34c218266417260dc8b1074215cc38d92e50e021a5434b882b0f96358c32e93510ac20c1c8328fd5281a50743424c158e360fc4387869f0d3a1b542b392930cbd2c963348b2498131b4c60a4b578b361a548f04b438b362d0c5ab83f10d3e1b5432f929327b92fde32c8f2297db1a8435283190f9640dc32f4beb8bca44ca422c71b1a890d86982836087870f0c4224bdd91621c6c8f1922b1ac92df616d820316fa44a25a0c6611682197a5c9c64f17252f16458871b0cfe13f497294df0cba46ec34e87ca976b18e4297c2f909f90fce458852f078e0bb41f94b99a79e19725c9d3392012485a5bec69f139a1c3a5bbcc6318c231da5adc8b1138e4f1401c4b578d3a2d0a5a8c6a9169322c48b24b438b364782377c6590ddd2d062f593ce965f1514369927f24164c5a587c8b1028243aa584c11b02c52bbe2308f6295d31cac572c3a107e52b7e357935495b715bc9294ad78ae249b2565c6f70d092b1e24e844495871a9c2854ab78506151a558c597262d2abe1d692c31fd12aa60d2888503412a9e1d382b295471c747814a9d836a077a544c727018929de0308ef08a1f143c6f58fd31fb129d63328bf28a1f143c6258de294732fdc3348b0e946b2c243348be6945f0c3c1868b4894570f2c9ec4a23a6a20ba250bc1cd263e0f3a4fdc9fb1d0128260c6818b000d281637a867e93f706440c58e2693f312d4a1290128c370f346b183d6802328e4008861a93c302240478e3493b31aa44e6c55d096e103a4e5c0d307a519d625082c50ce9272635c8bc4845308a489f44258fd21f9421249b1936216da4e3c4f309e200e24d8c5bf0e3a1c424b8c4a1098d255e08a90fe9277132c34248af96764c941fe48a9835e06c476548298bda0a2c32f481787464c22096c4f302592056045914c85d703cc03382c5095641e20b8c2eb02e22b0a3dfcea119751e362c0857d18d9169e7f68ff31ad1164e7da93b51eb116360d081ab0ae648222a8c08d057e42f227ec71b0d0104d609a8c970cd22d0209ac667165d04c637c82f922b101c61d38070819717b4102407195ae19943cf8aee80370e9c038801b13be04c4038801b01962a42050c6651919006e45480a103b2006c1d3858d0a7222a42d3829109fa274c4e589dd139e134c362878d026a154440788170f86436471187c127063fa42ec8dd704661e6a2a8c4d30d66399c20a8d4b13b513f66f789c88037006c1d389d70142032e0ec88a88143006c09883a70a7222a42d3829101422b9464f8c0918de032c4578cb2814314e451880a115b626c43c640a194de05b428684d302664d940e887b90f7e207c86c878b102a48a42a88d21247613f4252848d009202842c988290e9d22a600d839f074e169c03888a918922b1c5ee8539187224ec62380cb184124ee454801b073e0e9c0388c490a7230e45ee8ac70b4e22be6a08d4a915322a4038839f149122a6454839f115d22a61cf83a70b4e22a440b87c11a6e43dc51548a99a6e4bda43bc16d069504ae0c281831aaa04ac01a80e108aa14d22c6c3a300e216344548877073e2d6c09881d916f923960e3818291530e7c038858d11522f9443b801b189205b40988c4d11ca3164813921704fe11dc91990430aa523961cf80710b1a22a45f28877003631240b686d70df24c1c1d593910fa61c3c90b857b08ee48da471c5e5188122a643b80710b1a04c444bc1d9152116362c685a710ee225c1cf88a911c604cc45748e38f1a22be29c8a3c9153225c43b858d0b4e04c41d3839f1152076487b816d0f724364690897127c922a643b85a7026204cc29c8a6f03b221da44bc8770262006c1d180750a72225c45481d916ed22a645481d9181122a65368a850196294244bc3a3073e2f745ab8c21112e032c61c4877874e01c429989de80e3169c2c6807110ee240a44bc075188d21de31c86f928b9210e474866511c91ea65cf8665172d1cf65eb866517c119be5168665146518a65c28bec8b4f169c09883a3073e282c0ec89fe8c4f11dc1cd827f0cc1169e1d183a7138d167e327893a8aff1f4420f8ef280e30e8c1d3813100e2282c1cf8b9313fd155e00e941280e315fc097801b074e0e7c37f80710b3e169c271850b255210ac4578957142e138c84388bb0f5249142ab818301c2071c22a8ff88b4f0e7c0388a3d073e0e9c0388d368b3f01c41cf8a45073e01c43328a3a89bf190439e8e6685c716046974071874e0b8c471858d061a15fc097801b07461bfc37e89d71392273c03889db09be274c2cf8075080d167e31f906d1a9a218c10388111dca23da26fc6db1122138c2cf850a80e30e9c4e7888b111e19043738d4d10c6081c02585f904122044359944513ba137c03842e383b216342bf813100360e9c37c8a231506294c4ec816d05c62a4c4b88a8f20da218c3e7939107564cd22cfc42b2552421c2ef86a88b1b04c451883a7073e21dc515457f874e15fc4e5839f0afe) (ReplayFast.packedGroup 6 0x1136312844c972b363c6c8845d1b1923366cd8d9e8f1b2e54466878d18e9366e6cd845d1b392bbe577846b08ca3d82577caef1ed136ce01f803d000d143e6d9845d1b69078e07881e286f70dec2874eff88d6118477f5089a56a02140a3834286031cac180484b909642249ca8dc281db079c076937aa11b38d419e508ba4f634f2844d19b08ba36fa843c0e321ad0f5e0e6808101c60f5a83fc0610e7200d40a55021a0420d0a6a3cd4718c622ea83ecd2120f7062c87b47d7812a02443eb82b692ff25fc17f943301c941e61039434a0e70d9c15d506f8cca30a2544c56f151134de13f9420947b34dc51e506387ee01f2062c71b0189418645f84611b8d220e17c90428bc7220c2f1505f8e361a1216ac2d50491417611088f6a0a329144f4c66713d1412e38d91f0a0870acc15d8fe727a540ee1d182829aff276c6bf8a4492771c9c49d4971873e3f5207dc0fb12e1146e35f851a83c303e40f0435781e20d5a81cc71b288131f638e8c7c93c3022c4f04d1986d2346208cc11927bd03b616080ec86ef03cc1bb4d41862e51d2426c4b1109901f6232807c858703dc1614029836a00a20f0c1b503c1085e8d28d408283085c0a050259f3e3e9c22e8fb0a04301848db46b388361dac3598caa90af030c07b82c5095a079c42b50178dae1a9480b8c6e89d3107c20e8a5c89cf1a9c27484e718c20cfa2f3c41f083a2fba16ec64f0da2220416e85e6939703544e55017889e18da7b3c3170db20e0412283790d6205747b38c60a02b41041cd500d843e01841a150079c6a31841a150058aee4c8408e940ca0030c3c1cd4ff386a64aca7f5c4b30c353d9635c86bb17813bf616091669af70b043a841cf879e073a3dfcd7b0f7d16ce2d991729d8719945db4bcd8d761adc5e64ba1874e029c1234b05960a2e825e1c6b717852c3e0a0821f04222c3a0a0c3a523d60d0c0a08c6e961f0e945878c6f0679070625681c08bc7178c30286a51df916ae1d18c1904320be47f385ab05752f0e35c86bb1785390676182b29c1b04cc7204ddfa47e05ea6eac429063238d241ec6af1c1916ae8b1827686f720f41bd8dd508d2377a2b5c4e30ae215942b58ef10b56480259fcf65167d3f6e3dc87c3205d3f66320946c9fa7033c8414fb59fda21b43f085a7095a3f2c62fc1b52199295e08d94ac8bc3295c2f086df0a8e1c7463e86d525ca18e41e491e318be0392607c05b00be06aa2eec5dd0c5d295e6078a5687930f249c24f998aee1cac81c4d4b84425062607c63907c7177c91a91cb181e3a746c3865c8447088c109803887bf0f7c1f14b13844248d22f0ca570f3e352c36f8a5702f62c4c2f08575278e1ab41d492529edb0ea41414d4b8c724c3452b4c0f8d5a177c8394b1394ae1b7c0bd93c716264f922f0c6391d3a4b941c083170442401c302833f0bc238d49af4b1394ae352c9e386391d3a4b946078b1326b63f8487e8c3918c600e436f85470db605747b683ab268a48d2589cc1d0cd21e7c5894c0f8dbe295c6a593c70c723a74972863f0a923f8487e8c3918c600e47cc86df0a923f8435a85470db605747b683ab075e499c1be8253233a34e42bd868309763b6c6074f6da0a621b43f08f6c9f3318fc5234f7393ba07645474f6da0e215ec934906123393b0e6d782b69a971b7c2a386df14ae192c67380630bba1ab497286390a923f842718d4a98fb1b541e585a50e25317e6fb8ec28c47414c43687e110c61f3c1d78623254a4412592cb2518bd30c6569866915412cd659a866918f92c7658e866918613a963328ad494af3a9431f8a5714a93d963348c8e9d4b295c7528a9494af3a9431d864114ad3d8e2b787009e7f007c0564f2d89c614d2659c63f19791efe3df8cb2873b0e74056940c8f4313ac3d04f23806e0a3a78fc4e50ae2335c08e856a9e1f13ac2d58ff89e07033406885ba9de703347874ef18d5e13943544ee580b20aea15cc01b0571312e625867e9c6b051c71a45bd8b7a071c2b545e78c6218bc25c85e69da31ad42c08eda9d971bdc3404ec389961a1a4d7c667135d3ade36f85449d4b18e4750c6d9048a4f3274bc30d040e43d2747c66713dd3a0608e81849ccf16249b94e35827e00e2713c599090215924c6c98d238d0ca62688133065213e2711cc630d512d7e5af84ed90b2409a196c4ed0659386e1858eb69c2f0b148664e1185be3f2a24cc3b5269616040b6849898cf0eac9dc4bd5897627025d3c3030c512e5646685810b12319a5c2c3b51fe24364827857b280e05ac19947418aea4082314c72b009d05561da830f0d6a169c7f6886310c221b43a081b50f9e1f0c3f084ad28420d4488280f702a90f863148b950c520f845ea46298c520eb45c28ba696830b6c5a04e0fa10637aca6f4b7d8f961c3c5be8b4094d713645354e0d89c60cb2604c5a91811382e36887169c1338247058489090e3952705cf9909263962704ce5b1f5612347cd4c9fa5ca327a1e1c3a10785381e904804e9c0b3fdca064e03a7f610c2700c1c90a6937fe13c82751bfb040c0424dfba41606926fcd447089928060e281a4939f28044e74a238b62288a4e3c0ff015d22c645889c6845322c411448c591622312428c8b110a137de4588e168bd322c42f4432d91620cb2511c8b1144537ae45890a8802f22c400b4dc591624a726c3c8b1276d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24d440a494b971a252c4a68fb4913b313c5ef8b9d0d6a48bca1047a9804a0e347be9473183209fc10c83a307161ea444e8a371d862f3a51bd463146d227614890711e12414c2c2886310da1f3c3f083dd03b60b1417287af0cde50d41cc889d10291ea639e8c550cca30da39ed05310c61f3c3d494210e792126424947128cd2b2e332866716592b0e30c8e9485b30b64645448b89160eea529cb491de1155e6298667163d139e14980e4882f0e8c15d4249a82a19fa0b8cf6f153104ee6c388a6810728a4799402582e22b0c01286f90106105c09d842d1dae088413e413b804a1be4561808302e2105c34083a30276155c8c693ff04fa484c10f8d870bd104ee11090fd049102a611093c2810705c40418ac3071600941e783a3074a1bfc37c86590caa155c8c693ff085a2c8427380a90a6e1b74529813b00ae455c06c84310baa34fc7c34a538d62371419f413b8a6e059498986a50b822b2c742920101be0a3c32f40a98cb2009404181710caa10b42a3838b07462b0c59093ff231a0e94054857b02760cfc10f8d9e82771a84352865d214e04ec7964171a0ba05c23bbca4f28d629520b8c38b004a0e8c0b88b21079e3e34a3684e91186106c53241718106009437f81708107020c030802506722b0c1d286f90492142483f42498caa3a74a3b808504f9020e01283a50106112419c8ac30df2092432c9477214a09f2124cb8b004a0e940418d8d067223dc561838b079e0e8c37f86f928da092445f85d523462c847c88f8d08ba3e3a124c38b004a0ce447b8b8b074a020c2248d8d15860f3c1d18b210a8a0ce447b946d074609f43bb8db10cf6172c1398fe70492197c06f86a30d3a294a5c5cd7301072b0c0418537004a14f436e8147027e0cbc3588b898a061aa46c880951691020e01281470672020c09f8ac31bfe3f9c6c84083804a1be404188bf04de1a12041c147027e00941d2808316922b0c19c88f728da0e8c6c8865d10b2429c139867b10952b0e01283a30a55105e02b9157082d05c6561850b0422087c0b84ac395860cfa59acb11083e0b522d5c5ab076a0ec45eb45ab970e0ebc5cb416182e2142a09dd20b239e058407092ba804b009409d85aa952f199454b4b25a42609ca565cdbd1dd2502472949df9436199451245ab804a16ac96b8b0e8b572b2c01285eb13be197494285ab08124bf2565c0251192277e0118035006e229c6c8848308fe277a464c64f1191277e1479213019e037c05684cd1596277a524c60f0c1a3d724efcff7034d237e7318fc709263ef2464c219110521266088c4f075a2f2a173c2e7180d1c263608709109221ea173c2e7076a2e2c5ed48c3966a19943338b26912f2c8c59244138906104a2cbc597112e329a453c5eb0cb922863588f6285ab2eec81683af07622e2213ec27d05aa09e244bc41b083e325a2cbc41d083e31fa24ccc350cfd0d0e9768d3f200d073e3659056815302a40d1ca49112e277a0b8c6a328a630e2054d07127c9020e9768498804b00940548e870206020c08281cf18ea09a40d140a981520074016838b079e3dcc0e7814a81533e0c450833d0d42415c450833d06360d0c108821f007208840e7802507161ac42a2946d02e210b40544171867a1a843538343079e01bc0b88ccf1bc23a1460141718b2e47ec20485348153482c2968161019a02a43be81709143073c4508221236e408476a48a1839e41fca3680250d62494c29585d1109622463bb90a7081b103432e41cf804a15d43589252804b0e2c0e789cb1ee6009424cc8a11192237c45388910932230a7b9c091012601bc7428890839f073c10c8f731f070864441864f26ed3dce74391631b4b040c15d41cf839e35ce2a085490d9a415a3bbc455214e038c4f2452b8c9e409c2f2928f242d073e0e7852b1d0e098413481050d0514ae3bb852b0a8d1dde93e86590a0e1dda295c1cf0422087c6d285eb006a30e4110838b1a7e51b40c2865d1ae611fc20480b10a560cf40b886a11e0e3ea2295c211044251b401a821f18721ac4198852b019e37561478d909b3f324c0b4452b8bd614ac2848413109611fc2664d3f806a15c466bc48319ad05c61e78d3f02e236c25f5cf73148d073e19d86a1039e415c2a441cf86760d0c0e78dd511ed073e19d8343023e0c6471a8f7b030a051c35286a10716197423f900917d63e0c9ed85b5039e37dc6cf80cf2112197c42c82729b3f09246cf8dfe9f070cec35286a10cba40241a1811f28da3ea40668f829f5305842dd8f2c9f070cec18c86a50cba35cc84484cd10953df6a1d8a969ef7120c78f4f69a21632e2700c6a10d4e07347004f61a8a608a277fc481240d3a266f5865c9d0f4ad40428053068537369888dcc94a7423c29a4a5194a2296c2c08a529bcb14249b646218c4214aa6d8cde51b6211842358fbe9bcb3ee46e584651f6d37362f2832c9a7f26f49b184611d123a1c003432d9a7e0cb401c4db588d611947c1458d805616341f74db19b9a11746e74d9f8cb2151a6b9d00d012e100c6d24d719b3e3662221cd711dfe110c6b94da598de42326cecf331f6518466ce860f0c223ea26cecf510c1a3d6a6c7cd8f1b3a18346d24d9f9ea211947aa4d9b88fe19726c8c65f0cc2025c5a44d8f8c1e3792577cf7d1ef611846d848cd95de23326c6c0350046052a63ad1b70685) (ReplayFast.packedGroup 6 0x1b442f2931f13b2485a069cdb71b6a143a054cfa71f3e4184812402581520e9406280d3025a009411b8d4b026904b609680a9074a0314358871b25ca4d34587803704962fb410191ea84970e9411b88c90a5d04b6a3080a9818a04b40128def018a04b401282370152092a146c59716ed04d66f78134825b0a3411b80c5250a1a9432f8289071604b4369813a851b04b4358873c82771c6c09d87ca84432f8460681d9157d052e1468038827f1a8c2f584310a1504b609f8221063604b40a5805906320cbc123431997da04fa110c13f018a205c5f6412d827e0c6c18c86a7018a04b41a183a317d904b65fb813f062e03141108331065e220c11080d3027e236418c812d02690886069813f06321a840628817066a46bc09a413f97ee034c0629285027e04d4110905d26da0cfa09fc339018a4a1406980a9068e04fc0a3861d0d9204d21a3c0a90672139469f80c5067e2b5c10f843086731ac41a383391b1a03149428449146d0d1e19c8147027e1ac41a386c917110d1e06980c5250a02a409a4339818a4a1419f8bf70442092a101c6b3040624d2062c33907020b94062852e86830f5433f433d978a1acc44e893486730e340698135018a2c4a0cfc5a507990316136826707020b9419c841706820cf40cf80c4868309b41338339082e0e04172833d06ce417a19ec26d04ce0ce420b83a307020b941a086a1018a1c6c34285c90e1d0cee38d8685274e1972096d05d025a4db219cc0d3071a099c9e18134866b0a3c81b80df01c626c438b424b81a604d210cd2091fee071c38a41ed819a05fa0b0c65f0cc217ac24240d381a608dc17286b107160e8c0b091bd0432031438d82f918321a1415d82891e0e17241e683f082c3034c11b82e5074608640b0871b05f241cc34241618716034c11b82e5074608641a086a10d4a1c6c3e5865f28621c3a09dd1bf0e1d034e05480d2825b10a471a40d3866a034c32793110b3e3a8401240d383da084419d821f049604b419a80d302761b7c1a3816106722ada125c335025a0cec0f680d31d6e04ee10f8211062e0e2c35886db1ec20de41ba85eb02ba272c63040d383da084419d821f049604b419a85e1062e1ac40698f610bd610c409d8161a0b21bfc0b0413b91ea38d2069c85904a2087c10880d30dfe0ce40b0843127fe04ea069d05905060e2c09f80d3067a16d46ce424b83da094412592830d6207b410f812d062e084475b8f6104a2092c19a86df11220dcc6a08b4928be1a021b9c6b11a7215242e6938c868f10c49ff8c93114d0a364588412840b092c84e41ed825a0cd492c831703da08140a3813f117623d45a44205825a07b436d9419062e0cd48f5925906760e2c2248d8d068e0904102866107aa18b2120c31723d60de488c8636840b1bfc27582410ab22e4493341ed825a0cd492c833b062e0e2c75b8147027e034c5a481ed040a0a341b980370bd10dce45f8b2512950a3642c8d90840b496409f81471692506437f831723d60e2c2728d3f1c6a08f4102828d06e507b6096833524b23adc09f814707160cec0698b49062e47aca0c86ff0df24b845258037047a50b434f83730cba4f3c24280e103da3e121b9c5591f0a0dcc0e592050665292e096833524b23adc09f814707160cec0698b4928321be49708dd49297471c49ac69d0cbd18b637c868504ae49322f4c3d50cb90d1e42c903724260d1c1b945599aea4c2c2b3433d8072120c2f4433b825a1b7c35886d507921c6c97287cb0e1e0f2c19d8499189a24d2096c2e50e36292c24c8211066a1ac4096873d0c5904b610882e50e360e2c3588b43025a0ce438082030cbe198434e85590e1d080e38d8499256e40dc067908307e104b6172838b168640e45f6871b0932087c972833d0dfe0e9460a894b280a04b42b086611fa6080a525c2e506770e2c97283350d622fb419f91eb06761bfc5258147027e36445a488590cba294c42c871b15120bc4909803712992a2634288bf04e5294e9728147027e2d2432e8d910e360e2c7bd8c15090238d42d7828d1bee0394342810504e5292e39e8eb6946f1c6c51b86b30d0a1a74909865e8c5b1acc51b869d114e197c23f92b701be18b481b83f0946f1acc1ea94a6929b1c6c9e7848507e203840f640d381a6272ca298163128118de18b8375071649648838636929708444588cd718c118de1bc8347868e09ca30ed2ed14a515fe2ec861c89db1b442f28d67154613b489c85a50c6e0f3480982db23690cd62bf894b07020b9438d838b0d622d0c2ba9253066a1acc34f869d0a16197c32e918d242647f24a5c38105ca1b7c35889358e7a151a44ec71b09fa19fc909803707a91ebe65f8e0a8f5315c4604473d8e361b4c81c8b7c8d671c6c5be457fa6b60e2c1c082e525ca167c5a1913928da3a0c5328bc30dca218c46188110d65155e133825f09f90b96054838b00de00941c68f7d05ca51cc60c827f13be518c33742e585ca00941c6838b0e7a314c5d18be5061e155c60c8a89207609fc6248c3f28da15fc1ca45578e7a0e2c012838d0aad1cf61c58a4b07161ea460c827f0e791ea61c5905085cb0e2c0378025071a1ea454887a928e6306413f838b113a0b94608946317950b961c59473183209fc3d4889d052241c47849053095a218c43687cf0fc20f7407b82c505ca1ebc4a594630732)) (q (ReplayFast.packedGroup 6 0xffa2c5c9170b162dba2f3caf502e22c2c4618c2122722ca22cfc84315b22a7c2c5c6d518fa1c741f7456d82660cac2fc8d8a83a3035c2f086670cca0cf420c85990ada43ec43188110f76199c0e88b4d17de167c6c941d1a1f621b43f088611fe2218c3e787bb075e41f49b9910507a207540e8891512262da42c590c48adb035c2f090fb10c61eec3e78665067a15b4a22833f1d6d167e2f38be68b3330a45a98d6117ad15b633389e90bd22bd220cd0fb10da1f8443187bb158a2aec55291051abe43c407b90d2825b1c6c09643ff8daa31f41f7c3c917ba1c3a096c6af270e1aca062c71b004a2d1c0628b87025a0c342988bb2862f09fc82a42418482197a06bc33d01ae199418b92e50c760fbc1ff8a690b3e32440ec8ad487ff30dc2cf8c3287df190431c833d004a1b7c5d283ef16ba0c2c33389eb05f21664116902f0f8a1eec2fa8dd687df190460e4317867a035c33280250cc2199c3bb86bb0dc6218c43487bb0fee375c20c85f107de0cf401286610eee1aec37188630f76375c2fc92e50b3e1c6c43487f707fe199c9e1946d10ee0be434284bb062e15b456a43178d761b8c43187cf03b2062c18b456d8d762b4455d8fe30ada3b6a43bcacb03b22a7a2f8c33d12ba2c5461b82f90e36167c3428c33097630742fc8fe31856144681c821088330cf401280d70cca19843bb86bb0dc6218c3dd8dd710da1f8443087c31fe20ffc18586670be21e9420c88891ad246847e582c50a2203dc85b937e88330cf45628c2f1b5230a45eb85ab170a10646164777867a2ebc5cb81d9156519866fa8b5288eb076455243ef867a220a139c0f71d89035e9e18fd9067a1c9c01283ef0cca220c5a1913917261ddc17c8685278651b45e18025067a1b8c431886910c21eec3e787f710ee227487885f90976009419e86df072211d403b827301ae3f9c9d38660913b2e1c5fc8bf314d62fc243bcb53168e2a945a6887716d11dde19e93c307520a0c3bb488396de2edc61b8ad917f61aec18583ad21c6062c83548178d46159a3cdc2310f5517a683e8b0a87df43ec43087c310c61f3c19e8703079e1ad439380250dbe0e4433285ab1f2a3cdc43a83d10c9e12b474182f920863de4342801b282a28b450d8f8f061e50848748351011a06bc56143df85b6197a19ec33d05ea0fbc1ef93e119d21c7c155828902023c1c70743ef8bd2178431c833d0f5a0fba2f4d3c3102e1e6c2f48af1278600945c18171073e0bd43d682b306de305c65e827f19720c3498e816d202917a63cd881707be4f0c2f48c8f067a4f0c1b78c8b0b022f5473d45e991064f8413f879b06de0c0c39493c307be205c0128a8d0ab217a45bc4883a786205c33489f2902f205c41ec66514d1205e3cd8665067a0dbc181872907be298c2ac8a608f5b193c932479b87be4d6a3bbc6670cca2c8c4618b290eeb107c9c5474194ca29c420d8a5489d313a43bb43dfa7860f7ca398717870a224a198c9c50662230a227c6670cca2bd21f7c2f5073e33a47f982b287bf0f7c32783030e561a021efc44f067a0e7c6748883073e0c0c4e093a70e5617441f7923907bd113e3958303089e18e434046d1a8da1904659444f867a113c3279380889f0cf41b7856f0dbe113c2cd8b2e8d17139469f46378d5e3b222f1c5eb1b35089611285e283fb00940fe43f3873e0fca2ccc02528510466034811883830b440e0450f81f2402a1d1c3a316b5113e19e93e11fce0c0c6748353073e0a4401293c306de0bbc0a6842d0a1e2a644f68cc119ba338466d8043089e3cf477e450f867a0e7c17793c306de10b4012814d28da143c191932316e62db420d8ce08a1f0cf476786e110c61eec01286650b32143a19ed3c328e50c1e38f8bc509fa0bf417983070cfe37ac1e3871107e21a542d7833c8c5b2ad45dc8c211781187655f83351801139e97c85771c4e139a2f4d0fb10c61f3c191836f0bd22afc633919e8bd343ec43187cf14664444919459993a228b49b28a5c86470c8c9918d5b157e36a460045698d5e1d022accde71da1143e9f0827f21f6218c3e78665168e50845a644818cce2cc2227c41d28d9112657c866916d9105e6c08b8288272bc419a8b8287cf511c6e443a38126025c2b442d985b2199c595439d87424d321c6c665118619a457c8da915410e062cc848114510cfe36d856f17220cfa1bcc3850f590dd621584291a8d0dce2bc814303550d0e79f834286cf15dc1d0839c868f147c2ea432d865a00e4353844f0a690d0e2bb90051c090cfe2b78ab0867315cc997433582660cc63458d4f0dc10cbe1d5919e86370b9c1f0844116090c6606880aa858f0b1c3cd4317975e30bc1a58bf485df1cac7b142e5a2fe1dd216ec56f0acd0a160df83e683db02c4057801f03d9092e0668ec6848317ac4a68660847f452c8618284846f429c330421f89661c52108c71b0da60ba409d8b410e1d080e35d830f25b9051e06782ef05b6390209ac27f28c5031635286a102760a2432f4025826a009410180c52622009418b86d70702091470e815d1ece051c2cf8240828f051c41e4203804a031409a831707021ac492c8211043e373209ac2e5026a0092062c203004a1b6418b80c5048a1ac42f2898c84070e2c01282dd05c9067e38e9027263e2a8c144819e826b0e2c32793070e36285c11f83cc825b) (ReplayFast.packedGroup 6 0xad687b87ef272109ce1b383431fed090612080c5274a09ca151c55717a509ce36f8549018a09041d086df0aee09cc357938884e744e42a2424184821abc98180c4848317bc06283a104821f5c36f935b0f5a0bf439483a10aee18a40ce86990d2a1a5c9e4827317a6029495542738aee0f7c07291d5140207346b784550a6a1512120c0c50dbe0c0c2a483a120ce1a5c314865f127643bc1b342119f8618647af41478e36006c17485b3028e0f32101d1391d6d07ae3208a4c818b009406b82070cca07ac0e880c50c8225145d240c581ae081c86880d7040e199c5598b97160236a45d486af04062ecc813827f018a2e1c6af888283d70744332821103a207ac110c6bb1c36035a0f5c1d10cca035c3d6820717661adc0f590d48423035c31d8207128a1eb45d942038a6207ae1868b8683a31994501415380be46040a4412da31a4f5a06bc12d2786035c532412d804a4f0c06b821103d6054c19e85e1148a07441018221025a09cc35c8ce30dc6218c3e7848106462a6436a833d07920ad43e5824107564f2a139c0d727860764656412da7860cf406b821103d617840a98a4503a20e341d4812d02e108862f08aeb15c62bc436a871b0f961c3c1d5857b0b3d080e06b93c304e62aaa0e8d0fb10c23fc40e88221169e0ebc20c41d195d62b8c30b8abe82a707ac0a982110cd2035c19e93c303a20cc47b641d18bc2035c9e182a307de104a0a9c6b503d61784371821102a6035c9e181d104060ffc20b8a0c87ff4f0c337420390c23fc443187cf15562b8c55f8d211cce4dcc0b5864315cd07460f585e103a107ae01281ea826b04d481341eb82a619a410881eb2786035c7b283ff0dca218c3dd87cf040609cc82387b5064510665ba8d7916f50ffe7b28aeb156a2b8c55f8fef28c60eb4430886d03b61f0c3f0938322e20f72191c1d9181909ce0ec8b7a840707645e441eb83d6054c108832304064f0c19e8f6d01ae2ed454c420386464f0c06b8f6504060ffc139441790c61eec3e7907c87ff18e428a4273978209cc7f74323a7860cf406b8f6504061b8c43187cf10420c8c1ff833d2786035c7b286e310c61f3c3dd8417168619bc1a587b502da144c5bc43ff96962f045e78b8f16860c345e384d902da189c2aa4323a786218c3e787bb08322832139c8630f9e1eec5a5907d171d080e2e084f52786035c5558ab506461b8c8688513157e21b402583ad04061f8413983dc83d70cf49e180d702a608447b281eb01721b9443183ff1b5212060ec8ca087ff3d9455a8ae315ba0c2c26887a50bae2afc09a865e83d74f0c06b82110cd2054c15183ff03d618e47b284810b1618e437288630f761f3c2978417982e1ed420b458b890214567b286e50e4e21b434087e11c2107ae9e180d71eca1b8c43687e110c21f0c43187cf090214541d68fe927060f740f581d50f55104e2098ca88a2b18745a74481969618b45c743ff84224f0c06b8f6515c62b7419186e310c620443b58acc8547035c9e18c3111862be46718b38842300940a9848104221abc15186db07fe145435992e50b150ffe0a982110b324f0c06b848105460ffc54c85e101ae4f0c19e90fb0443218c3dd87cf20fa08821ffc5e101ae4f0c4748c310036162c1ff42a38b920a8a2f3c1d9197517260ec80d727862a32151c0d727862ad47f6886d0fc2218c3e78ab51862006c151459981ae0cf49e184810171162e36d801b0d5e16c438d8a2b27121c3c17f82bb0b921a12240c53704210ffe55f8af1075e1ad46af8dad1cfd0c8e06b93c318621c9c17c9159159a18fc57642a3a86a2afa108c0d727860cf46bf93c301ae0cf4991814d0dbe0a8c2f0839119be054c33489f300360842151c6df0a920a8c0e8d3c301ae19a40e88a0d06460cc61f78a9885474f0c06b833d1afe05349e180d726460cf40a9866903a2006c36f839119be08461518a9915b60842151c703160e0f3c75341d1a786035c1988af882a74f0c19e8a4501af00941ff833d0cca12040e880d70b1616644e882a30ae2179c36a85f102a61b541e48b930f9609041d5827f233e1f444328dab03b232422f8cbd7185a2e4c3e5816d18660eac9c885e9a08236aa2f3cc3703b23252151c1d10d5e199406b833d0bce20f42f485f10daa1c6c1e492e527121f2c120870f07960a8c1258d648be31abc00d93888bd3035c36a833d0cca07442f085e9056b4bb436a85e10e360f243e5882b07560f2c17f80e50d0a040415a827f212a467a28ac7a90b5214543d788e28bd32fd438d87cb182a40e41d5857b0b3e2fc22f3c5e1186e2f5c36a830d27121f2c00d83ab18561ae47f7906b10c6062c9cb459f8d721cea2ccc3a91ede04b636a812c8b170cf4332866109030ffc0e8866501ae0cf424083ef14d112061d48adf09010ffe33283ff01ae178487d88630f9e1eec19e93c31476280c20cd07d0cdd0ffe33380d70bc20cf420c41d1804a0ffc0e8866501ae178419e858b0b320cd461481d918f516665b58b528b17199c2f08ac515a22b6455d8aa50daa1c6c18687cb0dce353438783ab10c621ac104857b13521f3c41b85c52092467a1ffc1d10cca035c2f0833d0cce43ec43187cf0f7610642cc8b6b20fa36a45f741d18cca035c9e181d10cce167c2f383ff0b150fbe39386d518fa4b941f743ff8bc21c9c19a8c8112ee))) (q (q (ReplayFast.packedGroup 6 0x40471f808901ce1d0c1618839035e3c322cac56d1eae15fc7a781071e920b140828d9900ce040471f803d0a4a404c7a984a7091a3b8c78682c3238915b60838f49058a04146cc81011c7e00f404480e70ad90b0e3a290cb0e8615fc7a781071e920b140828d9900ce040471f803d0112039c2ca82c310723d340d88ed9024626642468f530ac2061a2cac4ab094e3d449968f528aff15fc7a884ab020e3d2416281051b32040471f803d0112039c89081b50b2306bc0d88f571e1a165476c457f820e3d2416281051b32040471f803d0112039c3498f570adb12b40da91208a57081c9e145198bc221d21d1c3a705760acc05383a289df081c9de44d18d964c6a227c9cf149d10ce37b947887c71ab47cc43bfa5124d2a1b1c385250d0d7e0789182868f15849e7433f831e043c045806d09560b14063877f02ea152c242430187f212341de8f4b013d0936284929a830714042194159804a284c01286df030605642f0839082b300940c18253049a096c116830106be0d8c19f89ff004a1ad43718869108248d41a288611fe228342bf866d0cd61a043938a0b113627f41d7861703b6056477a433f804a283a180d2350d6a1b8c43087c3045a0c045ac8b4b27062d3a180cfe725060acc2274183849a0e1418082412786060a180c025071e28420c1c38f004a2e041c28241049a00949e18a0c821302348e140cb8a9616d2017c645005a0f8c2a3402d860600b42c5838511260f8c012838515d200b42c58537029a49841e087ad067e060c1c686db0a760efc39585c107b2134418084cb0dfa1bfc2ea918b068e445c065802f04d220ec084402f81ae10b41468518805b0094017801d005a4be48d2814906064bfc1158def01ae13bc4774519868a3e6c7908eeb01f2255a214c2070ced0d4636083511fea413a1a0c8110f7615b20ffc34103fe307c52693c718d107fe5268c69235e07fc636871b149a31a432a87af278507fe5f48a4d18d2177c8d7827f03fe081c30292790c72357c63543ff871e224a1a0c02516c10a7e3e087d520f9088e37190fb044509465568af3158207fc56442238d6e31e205ac0b504461a0a113c5ab16dd085611382150071090e34e86a512e62502111c5df0c0a177c911417d816a1c9c33f40b5812e12bc2ef91cb246a090c99b8403016a1c9c2659423245a0ccc6f5817d044502d68e5923500c6100c25793370486177c04b86ad2846139419981f704a20a7c05a8da0853f1ab4214829e84a31ab42ef91cb246a12bc99b942309ca090c19981f700c6100c04b82510d9e0a7e63b854684a3472c20184af0d5a177c91a933728461394121833303ee407c31884cd020e0414359821704a21b7437580dc84a31ab42ef91cb246a12bc99b942309ca090c19981f70d9a1b5c2668107020a1acc01280dd278e0e420fbc6a903ee04a46c34243a46a025c2ef824304a225a4359851884a31c9c9168c4c848712bc8e593370b3a3c1a10bc71b07e212dc32a91cb0cfe1a0499b85af042d07f6036808f094642f20fdd0e11b0507d60d581a7023a4fda098c5ef1fb2016a054c1c91611016e2f29453242e409c2f7864f1dee07eca36852b02620be45d08683187212bc357819d048600942bc8f07099a25fc7ea9479049a02d408e81fd0151015639d87bf196100ee38d8341178900ae0fa903700aa1ed40fa803b0ae600ac0bd8ddf0e360fc443386850f56420a01dc7b5007600ae315805b00c600aa01dc17b249e16641f8402b907a07d4012865504c6193c1ff862b004600ec8f3802b0d0900ee41e86550c5600ec133825104d2098c0c48897261e198457782c1053e1d4202ac83d0caa20f40fa862b00c6015402f805b10ba4854433864f04ce0a3c44882bd108617040c485cb28da190c7d0866115de18b404480eb0b22460c0da8f9290871c9c24c483d907a1c9c3d7483d83ea0a3c06780e3099a4cf2415cacb167d1fbe8f3867e8593194c92e87210d563bec2a0825f0dd61a1c29a8f0705911ed639086590f5f4ae434047ab819e4ada315c1f5004a08aa18bc68f062e18aa3d4cdf908a51dde24d848710e51dae3b687e70a2e12a450e88a280ff010c03f473b8f7e3da236cd3e714f51b566e484848d67033c8e042d785ae217a34cc45908ae034444f46619cae34ec2308e548a27144c22b464380ce01b46e0462d895a12ac7d246299d56354c2308ea88c4f296c54d84411501187637b92d88b1749842f8830307820efc49d858a8c0f00cc00f822a8bf33d442548f568be337bc2a345d78bc20f422e4d249220e0ada2cfca0925b63a2a2ccc411279d0e3618f838c8b17039426482aa8abb09a4303452f8e361ab436a87cb235e1c3c92783cb225212dc2ae85b687c719541f14519a56e197a215c6d50f9640dc8d742298c061814031822888531b3c355842b0a0210a47114515874e3b9a289c1f3120113be048801d005e024c484822b13f501f66d9807c89a303946ca89e4847b15e40a18a772835032e18e823d03ee4b4406543a9883e2d920a5cad7028604f45a4814a848b1b6412283a889031c9c264868488331b543594413831644321ffc05f04550f362c493688753193c9e643a385160c8a1c6c4ef0a310d9e20f841d18510d0e0228d7a867b1eec3e782b4866303ac8d640a988a202a2120c02504810c8e2b98fd10745) (ReplayFast.packedGroup 6 0x62419f847b1e1a06240928f4f000600140e9815105863d540738d9900fe010c45a87430e92437c71f87790f2a03fc0ef8f490b820f6c1258f4d0a9634640ba81151db111ee0c481251e9e000c00281d30d421a9c0a882c31eaa039c0678cf508f63664033807f116a437471f80ff04f602947a4940b265a3d1c7a9849b0aa111ee0c4836d824a3d3c0a882c31eaa0cfe08180fd1e9238fc24988b70eae20346138f5a824b000c00281d305863d5407381251b32040c07e8f491c7e02243498f5100da1274226833f1d2601141b6809d0e9e128441c444d800603340c48201831a480478641d3836606c47a681c19a323b62005c191001504960928ed9036201dc033800305863d5407386931ea212740e980ff1e92070486e85511e8e0804226808f01163d4c7868129002d113603b86931ea2074c07f8f4900ce049476c81b105863d5424e81c121ba05ba092c003000a0494a5640118a9600421b6c0030d421a9c0678cf505220a541b64011845e3d4a002c44d000a14947a8400580223d3c07e8e3f00920b0c7aa84930a1a1ec43f487fd21960012226c50d00223d3c1618f551b3214947a8804320c500461618f55002212743498f5086db502c7a341c182a2449a008c50d05863d5429285291db200440e08d9880233d440a880e702063d240d884a100210cfe012811f04990706292844d1ea1020616184951ea9002e2558e92800b03f471f87691d26039c066809f038206240c6854b06da3c32001c0811c7e11ec0018f4f05863d5424981031e9205447ad8c27100e1a0c865857e800711ec0818f49010238fc1618f5500163d4400180e701a2015c00284891ea6100c1a3842f1e1a14240d78e93067e3d6a002c47b02063d240408e3f05863d540058f51093a054407380051e562d8c443400588f6040c0408e3f00163d440018151058633d4261800528da180438d8686800b0b0c7aa849d02a2039c0668ef31f0e17042a584c1100e1dec3fe90cb038220cc3b480051ea63a4c2b084ab14ae3c3445481748987149c28f86a90bfe51b223dc0030102002c7a881d39c7e366401e82c31eaa12740a880e708f611343a987930ffe20240e98f4f098613044378489098f3c344dc8f5289870b0c7aa85c10496152c24a81c181ce03343b4809f106607020e9c49d0926130a040c15101fa366489382c31eaa000c0058f5101fa3664226827b1e9e03fc7a4849d02a2039c06887430e961d343fd87b7101a131c2e081d31eb222ac7a680810e063d6c3088674889b143429483571db1074e07f8f4905863d540738f5b03a63d4c32a885a83a70b14036922103a6234213dc0fd1b323d440a880e7008601ec3a1874d21ba20341618f550fce1ec428680ff1e921274036815101ce31142638f530b8206f4786808b035e05be0398f5a8017000c0688cf5001605bc71f80fd01fe09ea0b7c0030d263d3c0a882c31eaa039c249816f1e92040c6cc850f227a3d6a0b7c003058633d4068800b05be1a0a005c525089a49ea001c2c31eaa3d5c2e18f5700163d440018e3f1eb605bc7a481031b3205441618f5510e2143e404847b82a211ea0b7c08900da0b0c7aa8151058a143a001cf5705863d5424f815101ce131c07e8d9905863d540a880e70b1e000a005c00b02de38fc2c7c0ff0ad905be7ab800b02de3664081856d89423d220b7c2c31eaa127c0a8816f101211ee86e8b3c80170b0c7aa8f57093e002c71f80fd02de36641618f5502a2039c001c0671012201486e8029000601ea0b7c15105863d5407384c680170b0c7aa8f57093e054407380d10112002c76c8069037e20e43b18805105e130424984891e9e3d4c804854b0b1e143490f400b81120b0c7aa8f57093e05bc286856d0fc600a400590131ea6122423d456d82a20b0c7aa80e701a220142608493243e3d3a0b7cf57036a02241618f55093e0544073856d10723d04402854b098212240b7456d82a214b44b641c19d2612ac7a9415185863d54068859102a23d6423784691b323d3c08180fd243e1a4c7a48e3f0a1a14b47ab85c3036a3b6403481c109430b147ad41c185863d5424f808901ce457c7a084890a9605be8048f5282a316441618f5501ce03440648cf51eb612842ca8f570b323d3c2dc8401243e05bc30586210c4a14342968ed900d206fc2b68d9903823d2407f8e3f0112170c30b8e930a12018409090170c0a05447a6818905a20d7a30bc19121224dfa302c0cd019e0324631861a838301a47ab8f5b01ce033406780c905be181471f805d18c6186c1f48f4d244e36240e0460585863d547ad82c51eae128407380892662167641686708adb0b0c7aa84a101ce040c07e8f491c7e0b14044909f0ad916662ca8f5705863d5425080e708d6366408180fd1e9238fc249857f0b863e222cac2c31eaa12842c880e701a20334349942f0a4a3d3c7a9845308d6023c24380351b32040c07e91411e9238fc76c857f058a01a40d8909e8b230b0c7aa80e71ae23d4408180fd00da127422e84631e9238fc7a78f59011215b43a790cb1eb60b143ad80290b2115b602b857f09123d4c201856d085e1424749457f910e09a4795456d886201943008f2a895706240c68f0d023a24ca161cf5b020a36640808e3f007a039c2bf8595261e01ec2ca8f51095615b47ab81071e920b140828d9900ce)) (q (ReplayFast.packedGroup 6 0x152c0a88f570afa297a0a8d29509720a1c2db41419eaa002c7498045093a05047a7807f8926117403f4141805603ee7aa800b1d2601146cc8141092a03ea0a0cf551b3222d47a780ef1ae211bc0a086931eb23d4c7d68f57255e12243a987570ee2203426285c100a63f3c326854680a7002c749850d0a5a055c76c401580024b4c00d921d24ea216c29c85051bbd00260a0800901923d52004c00900563662004c0ef02a23d4424e800b1d260114201850d00f61d0c3f38445002a002476c85291eae002c74981910b86014a004c009203606dc4518f0d068e3d5a0a8c4bb000203646b84141a85e3d5c0a08403096a407c8539013000233d480489f90a9617940fb81511eaa1334673853708590546286800b1d26127c2968ed90b860a120a7d0450edd0506a1790a70bca4024199842d0c8e49ca074c00b1d264dfc3b790cb091e1da2064cf51095e000467a80c9028236649d584cd1eae03a471f8051015a06741a9414181923d440058e9300ee03c407f87430e921e540a08189032238fc9d389910ac24c3c7ab876b240a3b620a0c4af00021334092c5c10b96077c0da8f5681ff002c1fe8e9281933d440058e931e1a043c0c581af0192366401f80f1024a1e4c3c890dd0ef601ec0ba80ff261d04967a880c91b3203c40058e931e1a06bc0c584af0002077c08ac5c10999032678684af001600049d584cd1eae17440648e3f00a22aa405540ff8a963ffa074c5c1011212a4036800b1d2600040da80eb0322460c0ef82bd0f2637ac3b881c31db2145c8f740c980163a4c0228089095201b42e0810f0376063c075886f11b6460c3c88291057a1dec0ba81730a960a041ea8f231e8d02a6286851724223b62008c011080202a402b842e81533d54008840120263d4c04c8d9901ea002c749803f0b82403c8b5880881331224217805d1c7d02060058e930396071c76c8f0d0316157a01ec6cb1d6500467a785c11eaa00f46cc8029002100f60059013007a3b644468046807b3d3c7aa8f53090e126c07c85c100163a4c0d883bb1c7e0d4c0c487970abd00a6503912f0eed002e054800b1e9e1424200935e8017000404090a51b32032471f803d01d202647aa85cb1eae00a47a984a507f2123407f8f0d001604543ff400b823a3d4c00584790a96061208ad0dd238903fe0c6830080530204054800b202614dc0144099815200048528d990132127c24d8f57285e3d4a064c00100160d92054c001214a36647a880a91eaa35c424e80991e9e142404c8f4f01ea002c04085c1000248749af8e3f08062cf47a9874d0912369a054c0a91e9e002c6f240a98102172c7ab81b5000242946cc80f10bf23d4403685c108c2010c03d87430e9243743f3876b0f2a46cc76c81e30a1a046c9ed8163015222cc63e8f4d217a0ecc52d4099801602042e080c9140e44bc439400b99ea02040058e3f000201640ce80ac801702040c485c100163d3c07f8d9901323c34049811d022a3d540298d7108021ce40a0824c80a703a459e80530e923d5c3ca8a9c822b02647868197010233d43be409980163d3c04c80810aee05ac0d383a50ce503fe0058f4f0057000406c400b801603bc07480ff1ea9002e040800100163b648528049031217046cc88b51eaa06c42af88db0f26437488f8f590cf600ac7a4400b810215dc0c485c1000233d408d91171eae42946cc88b51eaa06d40ef879321ba2cf488f800b1eb20e948c940ff917e366207dcb3d01d2443a029c0f9167a1d143a490cb0f2a4abc43784c68007046c02980028193000424983651c7d02060408d7281470c2c7ed9046810302047aa80a301023d542848f4f019213d400090a51b32010c50387450fca293421340c9800211ac8528d98814714242488f4e810300042848081232a13348418f57145222fc98780a30f1a34f42a340a38b622942040c00125e900ae148829505363d1c0158f2a80ff03bc5b1809e808f00049f991171eae3a4c00080d91e9e0134786818b256a458c0128f2b1c7e068407583011ea6011c7ac826f1e9242b48ae8f4d0e9e07248a08f510bf201b42508814808f3cac88b8f4f0bee011c8098f5108be23dc5664047809a14342968f510bf20fdc22f91b3139e1092014c025029900468098f528017046c1268f4f007a01dc987846b0a5a404c7aa8ffd24223d4c0f98f0d03120c02001c025029d00060008e3f01fa36640018f5705863d540a88005a006449a000c0031eae0b0c7aa85c3093e054407380890102130440388051016432c3ca844d03c2027c0008047007a00a47958d9904c23d2417080a28007000c0a882c31eaa039c00281d3024a3d3c1008d9900fe010c3a187450e921de4865879500223c3400588b721be077c71f85c101fe092c7a4854b07b605d47a681150381002e0928f4f02a20b0c1008d9900fe1d3440680051eaa002c71f80ff1e92032412585c101f63d6a064c00b1c7e0044786818b1d260164001811f024a3d3c100827b02a20b0c6cc807f0e861f8c19f8f550192152c1178f53081231bc0a44011824a3d3c0a882c30402366403f87430fc60cfc0018f55019a04a40c088990021002e0928f4f02a20b0c1008d9900fe1d0c3f1833f00063d54066818d00163c347a981290302152c1174201867e000c06680fd1c7e08041b6433f824a3d3c0a882c31eaa) (q (ReplayFast.packedGroup 6 0xf617c81990f390056004800b1d2601fc7a7804d000a3d4c00884a5036a023c040803d015202dc00a8d9900ce42f486e877100f6447c9878f590962014c22c864d0a7d005600a809e816f03dc0ea81d728723d22054c08100fe00f44e94015801201fc7a780051ea6004425281b5011e002c74980eb032212344458014807b3d3c0028f5300163a4c0008ad70302007c08580ab0079020603f800b01520204979941a815300240058e9300fe3d3c02680051ea6004425281b5011e36640789120810301fc7a780051ea6458c71f848d14b900c627d8b3a801300c46cc8009000214340238f51113e3ff2023c011001602a428b8046806301dc004850d00fe0014018930f0962485c22c403180fe002428680b700163a4c7a7804d0022000403d87490f2a00c47a884b11ffa102c266812529da0624012844e806302dc0028f53094a10dc7ee861102123d62004c0b700163a4c03f8f4f009a00147a980811db203046cc80091ea24c3c1c94009857a0004258852d1ffa00c48ea8008818303047a382cb1eb503060408ed909423d2415e807f1e9e00147a9800b1d2602547ad82d11e9a07244298f5122c638fc137848d1eb21da490d8760810303040028f5300fe3d3c1fc800b1d26013400881b5011e04349bf919901de36640748e3f00a23d2415f8f47021209d4154883c80a301441308f2b03d20202077d01b0e9203fa03fc07f1db2004407a80ef000a3d4c0748e3f216a0be42b640ef802201fc76c80f500163a4c08680051ea612940da808f0fd624c407580ee81eb143428b80f480ff01fc8ab8d9901f63d64078800b1d2600fc0028f53002212940da808f224204267ad82c50cf63d2207dc46723ae3d4207ac2b11ea101fe03f81091e1a024c07a81c301f600147a98011094a06d40058e930002019c01f80f100f61d0c3a487e70fc6049c3ca82bd03be03942588f5107f64ebc2be847c81eb00440058e931db2455c6cc803f01e201ec3a1876d0ed603d2084c011000a3d4c0058e930a9a315c07dd1571b3103d69bf8f510a1a0ac2077ce3f1e920be485a407f80163a4c0c48191132238fa01ece3f091a0d3200ad0450eb500467ab8011002a00f4015809f1ae100f67ab8001275100567ab80012752002c7498f5700fe366401f80f100f6437401e80111ea200ac71f805d002a3b640d880ee802b3d5c01e802b1c7e0174048801503fe00447a880051ea6128c1fd800b1d2601fc6cc803f01e201ec3a187e7088e1b0c86e806d011e33d407781af03a606cc7868f4d02464a5c1b88f5b22a6184c01c81e50e5a0444089881d0a3903be0028f53094601b4047816f1e923d6c0848081a5823d1a015c00b00563a4a03fc00101b200f6000803d096601fc266403d800a3d4c0088f5107f63d3c03f803d100e3d5407c8c4480ff3d3c0028f5300223d44251800b1d2617042e58f5501f2121c01484c11b32201c8658769013d00f60058e93009a00147a98001007a420c7aa403d8fca121c5268422802b00447a880051ea6002c749850d0a524ebc0408ed88023000400580150a4a1a4c25c8453081600f4a768010807b149425c845308164a54002807f007a19f4064c5bd0b6901fe2928546807b1bdc01e40158972247a002c005002a50bc7ab4005800a38fc0058e930322032403f4015836a001471f800b1d26064403f84af01d60004809850d0a5a3b6408a8616801303d47a6400580123d3c07d8f5501f2005425a84b71ea23d5c077845d036a170c0ef818906a600146cc401581f63d540048f4f00163a4c0a880150a1a14942948f511db2127422e91b3010340749bf4015802a054467a80811b320d4c8f983a7026e17342e38700826f02046cc91f305220d4c0c4805101f63d5424e806d02a203e40058e93037a3c3411c808b021e06bc2b985b7039a3d3446a8f4725823d6c7a482d10ebd020607d8f55093a00247a783f700da05040a8857b01f2002c749804d08ee281c7ee87430fce1de43d886c3010217040de8f0d0116043c0d7818b026e05d40b9872d0a9e136418685db2079020607d8f5500123d3c50387490f2a1274036815101f2025c0058e930002020407282bd02ae3c340de8561068e17342df80350431055e04581af03160d7a0a8c0fb1eaa03e40048f4f1eae06d42e180ef03be06241a98d9908d6477a077c78f01de00543c780ef028200247a7879321ba281c6cc90b91eae002c3d880a90ed6011e0238ed8828300247a7845d002903ee0048f4f00163a4c0008cf50192213480490a7232a2b5c3258adb09d200940cc932281eb0b447ad40ef8a1a00247a787e70eda1ec47a8852500a63d5a04fd1631c7d00568098f508013002c74980151c7e0024015c19100fd002600a8e3f0012404c064401580ba000405592d3080610bc8f880151eaa12bc2e984cc802b0004969805d0156100c217885b0bde13d40058e930056366401f8189002a404c7a88291012e119407a807b0e8a42143cc81390216004c10a820f1e5501fe7aa800b1d26011400080fb013e03bc7a8807f01b23d3a03fc49d00fd03be0058e93008a14942968f571db2014c086876f2196421445b81391e9e13d402b918e813f3d54077800b1d2601140a08f5120263d4c244849b013e1d3c3ab87e3101a13140a886930b863d5a0a8c5c120263d4c7aa8f4f045e) (ReplayFast.packedGroup 6 0x1b6c012801f05f2006c27186af25de2d440a181d6803f22ec00d86af0a0e1c0404a8159003e1c3406a401f91c634e400f823682b3009447186af1176141c04a813d02ba1b6c933824306fa096c0ac40958036491a00fc8bb0bd6007c14488e300361abc69c850708aa038404a924702ba1b6c00d83d304864d1415d4095812a22ec2f58d3911c6115406881b2803f04f400f88bb0bd6238c0ef8d39063211520efc2a5027a14dc45d865b1e3e077c080905f1e05077e09e836481ab07342f585ed07a649242e4914f220e035402c8039027a39020acc6db0d5e138c00d81d703e646740ac8d3883af4bbc0f988c51dca05220acc6a50d0612ec36d87cb025e14dc29c857b0a520df493381590bc2068a0acc1a327ca056435a8d5b1db628c20eac5b11456469432a8df709f902de05b8cdf0e01074e0128a0a839343c451841c3a0f64e420e0c441024506ee0128390836f107c091418f831e19ba0d9c5b114560f2407241af8bc21b9a0c6c6bb0319063e51693c30cd208744f340ad815a0144519418d8f7a21946eb84ef0dc5061629c85f0830714cc5e84123949a29542ef802527861dcc1098081030628642158122830700945268a552786081c0408183128a29620c1ca4d14aa04563298114830344149638d5e80ff01fc11240c38d721b8443588371d72160c061866d0cd61d642e2417d880a060a0b9c6b91b09049e070812682df040405741638dae0cb2020c041224104fe2ef813e82af1a745cc4151874216320a0c71f07e504ae472812a826f0e9c4bf412781c63faa092c3b11a61048e0918a5500a219546f7817b246a00bc1228207043a04942f0822310c61eec8788a34824b31cc56781d91849048e52a8655246a087457f86691749045691a8435107a46ba088c5e121f5011e023923482170e1c9b3410982da28c207fc6cb0e422c6c3268dba81f71b2c32485dc81eb1b7c0bd40ef8e5203ba030c06111ed03be1c2830315c903aea3c8971025e05aca3d40e9a88e308a06dcd7d15ad03066cb93c2805300a45a140b78f4e031499140298052132c9a740298b3600a464f83f0805302dc2cd92e90e3a15bc07180d101c24d3c257821f00521e8a05bc56f0e3a0e7c5ab8700816b4b8c2c540ad8cca28b2055c025010102a6272856715ae3a446bb409fa46a472c2e785df049e40ac21784010591020650181d1141a4f0c3348080813302d49274081843a278a03fc65302f501ee22784070882275203ac41b1259014e35e8ec080a3195492785df246a180c0be9423050640a48d7403b8caa00ea026cad9154a2aec6af8ac4808f1ebc8d7403d8c22164a018c6ad0e6900ae28b89ee8053186c139869f09cd006602c811d032a052200ac037004608aa005c3af0bad0026651800918762ffc0058ca5004a2dc400a8ca10cca31ea00ad1af04fe4f0c10390f10f724e1486c832e801717845ff83af0a3206d42eb90fb10da1f841ee8987001612b44c48e1680132ffc65185e100162ccc5cd8ca521f6218c00487cf0f76002c599830d21e2081c9f0827f072a0eac1bc4011871e35ca005c66918f500260128b70800b15dc06b4001800200440da80091eaa00ac07c85c31c7e00547a7921d0312077c3c98019002206d40048f550b8603e40158e3f002a3d3c0008029243a06240ef87930ee20174056857b000a3d4c0058e93080202642188579145208e40c38ed926fe143403a8fce805300240158e3f0052019c0404029802200247aa85c301f200147a984a5036a023c8af8009005638fc00a8f4f00223d542e180f9000a3d4c25281b51eb60b141658f491e8e036c0c4899c803300240158e3f1ea200648b18d70803300147a983fb21ba42e40048f5501f2002c7498ac7008e45846cc4015801200ac71f80111eaa170c0028f5300520202004c07f1e9e00440da80051ea6002c7498031002a002471f848d0ed2122c3a990cb0afa1dc401e937f1ea23b642588053038646c2004c07f00123d4403d9163261d002600480051ea601fc7a783f900163a4c0268011094a06d4047800119ea02a4286852d00a63b6480d8069021a031c00c893101e23d240288d9880f700240058e9300fe3d3c0268011036a00147a9809f03fa42e486e807a802b005400480051ea601fc7a783f900163a4c0268011094a06d40558e3f016e3d4404f81fd007a42e486e87fd08f2106c03dc07b275e011c6cc40b7800a3d4c252800b1d26000467a80a90a1a14b476c82850b824652055c3f9091a1da47a5847881533ff4011919501562214833403d801200147a98011094a06d4047806d013e1d6a018c015000a3d4c03f8f4f07f200440058e931e1a153459d878310060ef4246841b1c7e315c040401580163a4c03f8f4f009a00440028f53002a3c34087818b0a9a00c409c401580fe3d3c00881b5000a3d4c0058e9319ea00542e0848b1c7e02a407880f71b323d2401e877c8153002c74980051ea600440da807f1e9e00542e0848b1c7e02a476c91630ba21704004800b1d2601fc7a7804d000a3d4c00884a5036a15ec0478d9900ce0d7c85e818921ba355403d91fb0aca4c3c2788ffc815300542e885c10012002c749807f1e9e01340028f53002212940da808f021a3b143f581890a1a145c7a88ffd006a102c22d409f81d603c471f8081a2c6366200acf070029))))) (q (q (q (ReplayFast.packedGroup 6 0x1f42b88d15112901f60458089012a064c03e8788812b04cc45c407d90261ef482383270d2213e4497810b11f10186332866713d61b7c03082410bde00742a340618482051403e8a6f1e8a19945d7897d18ba3fb4320806110c621844368c85107e20443e187e10a2213dc64a868d0d22025409285a71f9617ec817860b10ad01f633285ef28da04f420f84df0d1a19043738863107e17ec103814510da1f840ed88610f861f3c269869100c20314120866713d60e9c074943501fa025c5fd807d17e1025e32080c5097a04942c38fcb205e15ec16f93751052025c4bc40e997562eb428880e9176d03f606283a7083e137c34686410dce218c41f85fb102213fc025886d0fc221843e187cf0f76135426b86910d12018407e8355004a2d34104894317e2465c03e823302523ed4092413d828a0314333866518b62ea43208fed10c621b43f08147040e434409e41478f9e2c9c1d38ba9286a2fba0a2c2410cce41bc06282410cca2c544ae8b97183a0e9c35d864109be0d9c03086e50d1a134c6158863185a01f441f87cf0ae61e8477f8c370bf60bfc5eb82071a6e0aca0a1c02516a904f60128b6482532edc5b78bfb20f2375a07ec7cf075a4e0c7f481db0f360f72074d05310da1f842d58b8720e2441406ac57b05be034e4148097874e15cc1d18c0f064502565d783b10cce25ec4be8c910c7636ac43a83d110da12b433687e118be0f7203ec2410a210186320877480bb43ec43588370b063a8c43088191d7221d4168851b02e641a402cc439100100e683b83e8803b006c00b853700c1006e02e8019002e006c00f83ce8037007c284801b0af20074271823d0072051409785390032005c35781bb0e02377ca3680591f162c443208665044e16ac4818bfa80b33e346de846b08da3e4433c8f948073021407e81a6803b0be402e813d00fa05140ca81430af2005c00d805905764e7c3938721003a06ec04a8d87012600e4204848328da3fdc0668f07214a212a04ac05d028604f40498b490cb901f61b7872905fa381a02ec53909c6506c00c817b00ba008c201816880bb138ca0d807d0861006600d805d0af2025c00c81ab00fa0a9409f865e8033034c00d805d0af24d24357801700be1b4c01284e3028604f400c8095118a0a2c15c40d380360174357801700be0094271823d01a604f4414809481a715e40d24097803601742bc93490d5e005c02f84e3012e08f44148039027a069204bc05d0d5e005c02f80250036138c06980972835034e0a1813d0032016404a4097803601742bc93490d5e005c02f86d3004a01f409f8e030c6e04a4190821505160aca030c1a3018a35fa02ec01700ba051a02fc02501d1017600d86af20464b9c51182fb00ba0aec080905e80bb155c38f928680b3445415d404d8cca32da00fc72923e100766ef814900be018200bc059003a007c18e831f009a009400b8097007210240a4857909c6120c0ae86a50036069c154865e80b3138c00e801f063e009400b831d009a324c04b8039081205242bc848302ba11fc29b86a50036035432f805d06ba0d6c1ac805900360aec05284cd068a048c4668db10886034c455884f059a1ecc0fd8b9480bb006c02e82bb014a1334053c84b0245017600d8059854a069a026c01f0d4a197200ec01700b2029a00bc01f063e0c7435286db0036013403e801d0ad62b5c00b8246803b007400f86a52012197200ec04d0436007c352804d0046007429c807d01ae05641a9805d14b219749e783d51a6a0d744254159809a029e00d8246803b007c026807d003a0c7c18e86a50db6006c2b8856b1e1e2b5c77f8e91002e0bfc15d407d8036029c1b9404d803e0c7c18e86a50036138c02692eb007201f464984010cc60a240ac857923e210cc488823902bb0c7c0bb8ff91fed056602685390a6e035c38b81a281ab458c6d2808480fb013429b84e30a16506c37b853901ae0d8c0d1404d803e1a94a29801f0d4a0c7418f80d502ba14dc01284e300720564345815f0a161bdc29c89ad0a4a0c74352831f00723c041fa82070612006c286836302c603347838235010a36bc03e804d04fe0be47204163896e1a9414885bb05fe51b482f81b30aae0cec08282050002248c5778661068618a20afc01f0d4a0c7418f8c930cb901f69b1859f00fa26f20aec01b09c615e4a0d815d0351056600f831f063a1a9400d84e302b215e4a0d81ab02bb324c154866282b3007c18f80d50612009400d86af02b20dac1ae85390002057c1ba85050e021ca438d815c82bf007c0ac836b06ba000429c836901aa0c2401286db0036138c28586f70e260fb44d6815d840e0d14148823f009a248c1548e9b03163c42026c2510bc21b9c02688630cca1eec1928aaa82b3007c18e831f00721a9436d84e30a6a102432e412b9fbe2fca06ac01f063e0c7435286db09c61abc049803901aa071c0af8ff902c610040ac40d5803e0c7418f86a5003605fc7fb85790646158433182a90355007e06a801f1176238c01286db0036075c2bc857102560e3410d85eb0bbe17b40ae41d781aa007c45d84e30a16018c09f415d8fae00e206ac01f117617ac2ef88e30db6006c27186af25d603545a8838d0862138c0accad7283604aa06ac5390e2e007c29b84e301aa506c06b81a281ab006c02e8d6a812b00e48f28148803f) (ReplayFast.packedGroup 6 0xdc2bd807f1bde02c4452808b011a41d467b86bd0d82081c10588d327f224da058c08b011a02c4479407f80be237201bc08d006e01fc05d8089017e393203fc0bb006e017c044808d017e03f40808e4900fe03a2080c089011a01fc1e740fd8112023472740bf833602fa074c70512d625541d6893c817f066493e4037817636e40068721219212bc9098107006e31640bc83d4817702ec0068859011602246dc80bf2426008407f865911a645a47148e3d0c1e38ea05fd45b017e022c04486f11c5902fe2578101099902ee045808d1e3202fc78b91af001a170c05d40bf895e058432f8573102d02ee4d788fe80bf34f402f800d017602fc046808b1e3a03a432f808b011a179446993f11e2618643068f0b17c6096c78840e9817e3b342d48160817f1b24355885f139a44a205dc6c9001a1aac05d8d3d10be10f489440bb80be02ec38180bf017a02240468d3d0ac206f40c381770a1a385408e80071c9e0b949bf407f8712391a02fc7190d56017c03f885f001a022c047808d1e2a0b6c4f240bb8e321aac03fc19903361c0202fc85f0112023c0468e4b13c2051c949400d80be34f407e807f01d22784044808f011a392c0068e5f229e2142006c08f01d2022403f8e730a2a27840c38e1f00be39bc00680bf017602f40a487050a1a25ac4aa83ad05ca056a07ec07f01d2017c69e8089011e038c4f08d751cbe023c0448e6f1ce6493c38289bf0cca2612074c05f0a2a01fc35580890216038c0708ecd096a0f4c094813d030e4a7c0f7865b0d5203f436786cb02b2234c7f3812501d1042e085812980fe285402f83a71a7a04a488482b68253022403f808d1c9e017c69e8e4d142a145472480fd0291042e02f851500fe022469e810b0d9a1b3c36583cf11a64fc47f3813d01d2061c094410b80be145469e86ab0216492409e929f03de0bda09ec05f1a7a145403f808b011e022471c8e3d1c5e0524382853912d625544d58993075a48a449e88270faa38b43838383124904a609281588217017c69e851500fe0e9c3558089081e402499b84850daa00d409e8187241203f40ac81251cd63994085814512c9042e08588310b8a11740948491130904a6085880f0e424e7c094896e824b049404481491cda145c71241598112398472e8e190a2e265c4d08581132904f602f8d3d0a2a01fc04580891c7238f46a48e31027a05247178d591c5905263828125136e15f44d5413d8116022429c8e011ff238bc59a83e080bf145403f808b0112017c06681c7039607344f081a11c264024719885f0b6a143485292f51a660d5c71b405f8a2a404403f86ab0116022409e84b7279e16dc2dd80351b92017c0bb8e2d06b2217a09ed0110d56278494f843d0d5205242db8539004a04f42ef88ce8293022404784b90bca39cc73488d3241e18347218e7104b639620a3c3891cb105164db83af146104964b089a1075e251a03fc3a70d5601fc38c934d00fe1c64012812523e204f60a2813d0cca25e209ec08b011e04f491441458cca25d209ec13d0cca245209ec8270faa1c1c3328942824b01fc38c80250116023c21a894f134a247438387d323e22094914898a80ff0e9c773872123e2022c047812512aa26ac4c289932452209c33287d5137e1c1c03f8924824b0e9c773872123e20494085880f025225e433289a5235e0aa493841298116023c2a98581104e20943ea887d025224fc4af870718ca134c4878361125104a6045808f0aa6209c3ea808d24d62292092c08b011e02344b289a3146229bc6ae926a8217022c04690d90216258c4d5926b1291042e86c881f0116023c04685530aaa492c4aa40fd830e402435586cd1a6a14d436a80e103dd03ae332895a80fb4dac03e40e99c8a39d430c8e6a816323c4043c6c120e901f644a80398cce014446740278072009c29e88b9071601f46b6888e80fb01f43c487bd1026020409988ea80fb022c044923b0101009e01389070072199c03cc0511375009e01c839f0ad2263c03e87d312a60e7c03c80390e56022c044808d0e0e0e641cd892107560c3c358893905de0dfc8ee80271d020fac15782a11c5501f603c88ed00721cac045808f01121e2c412923b2452248445089a680f302c401c8ef90d2e00944908079075615dc1d0872b010e0bf49e4895300fa03ac09783df14020392058c90700720f8c0584079974e00e6463803900f2235a04bc8270faa025a058c667137501e6012808b118202c445c8539117a048c26c857d221a208c40d905b00f102c6040808f011648a441387d5015f1c1c452407da4ae1c1a01cc07d007203a203cc63511a500e6392926307fe1c9435586f10dd20e74045808900f200e405780b11c5a1a8c2b1865c8163502c17986b30d0902be044808d1c8d00e64e38039015d01e61ce808b0112023403c8e4703da3c4203cc39d10b201e406f83c11e36502a03cc859011602240588fe500f23c6c0bf940b1c5a05bc97040b181160224894903709e600840bf80b11c5903a607489bb0cca2602074c0e9067223b2074c0e9004a2482074c0e9012a241a074c0e906de263a074c08b011248ec3c290d9012f1c1c4a9407d81160224012807d1242254c38387d30f16306c476923b131e025435785712046241a04ac669130101f6055807d0d92199c76f88ce80fb1aac38f839d111e)) (q (ReplayFast.packedGroup 6 0x6ec32f92b704f10506131826d0281055e678825f1a21054618180e50d56081c0a091750bc209b467c806b19a60d143578a051a5a0b3c6c190e10a92172c69484ad036a03c408341418d5a1abc13c8cc90cf63434091846b027710b46844137998a333430c8cd481cb094c18186ab0d5e039401c8093079e01bc68341278df61bf46fd40e584a6095c3558d110bc200e2057c3af0569024e0278203012602bc01b8203012600940d7886310d61eec41b80d7040e05a438d849909c21c3a01bc04f040600dc04980af8f9604ec38d870f039a4a9c359905e806f00dc049871b0e1e15ec3e583cb079206bc435883710c61eec1018025108a12ec25985c5026e081c0b440378406024c3e583cb0e361c3c1e481af10d620dc97289e5096e039401b857b1056171425d830520bd02960128448812f518c55782c72705024e36486d30a890246057837a809f013c3cf803b009d01e62ae91ca809f1c7c0bb804f078e025a027d47302ee0e8403c871f004a270402793a3078a024434e8d1d0cba4b9c1ea8deb095e0bb401a80a51ade0542048c17902ee27040278127078a4b8c0a082a301c9013e0bb80790e3e024402782ed0bc61c440ab871481230e84049809125ce069a0bcc3c302ef0c0c27e864f02ee099c06b4177860618e431980250102063c186807904822f344ed8a8502da1b8443187cf072e0eac1f4407982ee05e49768079277e00dc319824100522a340bb85a9006e18cc1208f650dc221ac41b817925da01e42bd85c509760aaa0bcc1770b5200a42a141779836358c34a869d01ae0c1c1f8865f257240a492382670c3901fe6c7807e81330f3c04c41738e361a043888c4b0e1d05be0d78fcc82d307245054163a09600ea0a3cd69111212b41d8830b0fc21f0439f83dd1bae40bc07b81b5028d050e5248210813f027c0b18548813f14cc012809f040e2d5458b820b24e230f204fc143187a194c0b1809e8287058c0a18061187e199c2998b168287050c6f78c3e828706bc43187bb17b243c40a1416380a241bc61e40fb84b203ea01dd3c702c6493c208871b00a24f44297803b235e493c10b929305b646fc1994163a78e46bc38d816305d207542d9929082c746946a280510a7d030e5f783351575003600680c282bf00341af4041801a01020aec00d1f69056e00682ea82b300341bb4073801a01ca0a4c00d224104660068118828f00349ba4145801a4df209ec00d266104a60068730824b0034396411d801a1d8a063c00d018d0446006875a8217003441c4107801a42f2080c00d21f103f6006873281d7003485f40e9801a42c2060c00d203102fe2a380170a9102f6152861c8177108420e83a8816729040ec8a82816307140e38904815f1bc4425409d8dde2a2a04bc303009d02563328c2c811f00947b8408d8dc6218c3dd90f1157a36a45fe408b8cce2de2044c5231e09021e00681b1021a4dfc3f5876f0ee2432c3c9809d05c2077203fcda31bc618646f940798b5a16bc62040718c9e429a02fd1e7020a227a023c6c111f500e65338a970bbe299c334877313ed00de38d8655008d009e08e824c801f16143358310801b003401b8863035e00340138039001e249c01b88630d761b8c31c89550fba017c1ee83ab0e364c1c02388d31b56253a02fc63905be13f2007c03710c60034013808d00e21aec3ed86e305be18e400784fd00bd003e046802700e23fa43e887bd001a1f6c01b88630d761f149c180b3001e02f403c8dab1bb2461a03cc08d001a009c0388fe90fa2063401b88630d761b8c31c87db05be13f44df4071806e218c00686e7004a242c046808b19ee081c9de89370cca24aa01cc00d24de00de01b80250f9e009c045808d121a49ac1a58399124a242c1d59384806f1f3c0574027801a00dc013811100e22372013c027278e00340138241006e24dc35d8ddd007101c6319802680731b8c0064037804e218c01b80250f9e00e43e78665122a1c1c4a140398eba247201bc6ad10c620843c3808b011e022401b80390e5201445188025121a01c41cf8b9b12aa154c4a4839d270e2382038c8f30cd2250a01cc02510c61f3c3838080806f1f3c3dd808b011a009401b87072002242a01bc025121a03044934027804e01440758966804f0034013852b12ce0184012852b12ce003412288d30bd201c2013c03710c60094487800d128a009a01bc7cf004a01c2013c6e70bc224a2006c027001a00dc44a400d807201e4006407d8f9a441203cc1d9118d01c64878707127d017e0128924801b00344474027804e22b201bc8d7086a233c148818311ad00360068981001a00dc3328078806f00344da8037120e0094490805f134e025c045808f221a48a42a9899f131e00644e1405f8ae600340c48037120e01c44c086651bbe26ea01bc095001b009c03e8037001a0e24045808f0112396405f8f24806f003402f808b011e02241e78037010e255449383b100fd021e02f800d006e0f3c355808b011e0224043893d075a3ca472f8199033649da043c05f001a00dc1e7808b011e02241d7807f9e5202fc72f40378116023c49f896b12ca24a41da90e90fa61f54412887f0aa6413c63889630af642ac4b0400d811600dc2bd807f1bde003449f892921d2440c632400d804a37bc03f80370af6022c046800d121a021c485400d801a) (q (ReplayFast.packedGroup 6 0x1f844308ff110d2210443187cf0bc20d1435a804d00220624045809b163223f4586910500164dcc0da82c501ee12b404781110e8e1dec00981f102ea497a04dc02d035e0044381817b0cce025643187bb009a311c0128c0b16f20236878830d00e5022e045879f14ea302a045c79f005a06bc43687e110c23fc4434884110c61f3c3dd85e1068a1ad4008818901164414005937301ee06d416f82c5095a023c13f8aa7040e43c4046408b809a022a047c3af20aa0e643478315062605d43c0877f105a03ac063867100da187a045c095188d01360268a850cce27c4047802d048217840278a8b0136000c17a8011005a09041c283a119d20acc05e9246809b00b4008804f02f500b6646804d0f3e0b4a008c011007200b4028c115150900b63338011030600e2008c051018a00440d780ab0cce21b40168a4113ae27c4056829f07de2a2a039c86d0fc2218c3e79105258e4152028c02d00a22a12016c9d7016600460458073005a004204dc2070cca04aa046c0250f3e0272039c025141600440398039009e2a2c2f08a31016e3f7a045c08b011a01cc01c804f1516026c2c1879f19561994641409b811600440398039009e2a2c63385188117026c04680730072013c5458011004a022c0508b370a320eac93040a1802201cc01c81af10c61f3c0278a8b0bc2199c6058ae7061a356c7ef818b05320e6a045c08b15ed023604680730072035c8e882d8811b028400880730072013c54586b50bc2005c05b808c8143026c012809d83a22de204dc02f002101ce6f78011a78e00440628a8480234f1c0088cb7014200460128081002214ec29e812300e62ef45708c9d06160454706841f195501ce03989d714420c2c08a8329150a082c0c14073802214f4536401180e614e4008407394f2027454187030b6a15042c18123004a18d41c78a8708823e9428983030cb23b2a021c0731ed9005600a8345018a291200ac04301ae4b9400a863902e613f434e9222802b010c0498015068a035c0398207004a031486880b880e700a414182ad054e12040b0401581ae010c01280151bc2081c039860b068a031438d8557040a1264091812d23ce18fc01e90d104d22aac57c8b6d01361982021c0250086218c7f6404380860d140628b8315e21eec3e78b110386305a039c345018a010c0798af100e6039431c80d7023a000c81382a1054e3b2c92985e6823b010c0b880f380e618e402180e5012603cc00c8b5e81e7485c809933881cb4b9431c8345018a32f40b984fd0d3a0b7c32f827f0fb6304a039c22100e502de10380d680e70d140218025018a2e0c5558b7f1be2017e0cf84ec80871aec1d8805f00861b8c1e8887510c221b425681b50f861f841ee82c501ee01ca021c05f0c7202dc021822d068a031454a85e51dee485a05bc345018a017c01280b705be2aac5bf91590e4e07640e940b7816e3f2a039c0730ce102de91e87de80e71f64416811d027a01ac1a7405f80be3f2c3ef8865008243ea02fc02507620d1406281230c7e0f4443a866d0cd606d407b80d7040e43445b6891b02a1010e1d88ed30e7e43b2020c63f024500d60da80e8800700d400186f500821a041348271287a097468980010a5a01cc30c8d0a8083010400186f502821a12020c04300061bd43408035008202dca1e805f07c902de305803504d209c412e8073806a000c8b18ced19fa00040768cd880e3053c9bf40438d561abc02085250b9614fa01ac0350d561abc02085cb0a91010600186f50d0900d635786ad085a04dc03980350082133c00186f50d02010c091846d01ca06d435686ab02461abc2cb85c108da118403386b100e2348c16284ad02be020427480b680e3010c07984ad094a01c469340f3836a056407982c504b633ea079c1b501e20522072c1b501e2000c6818d05095a0524001943704b633ca020c041095a346a020cd1b036a000c67f80f30dea0b14340804104ce33ba039c123006a1ab4357807319d6049c0728d1e80e706c40018d0100e634a469582c501e6048c09d8d17008611840a48d1f094e01c4692413b8d5a1abc216407382461ab4357846d00e504de09b803502ae1ab43578123099e13242168d0908c211b46858d110a5a193c22c4137806a04dc0218d0f0006339467e81bf1a260b14256800319fa03cc0a441378d5a1abc09d40e588c201ce2168d16806b1aac357854500e6055c25d80030d5a1bd435586af07ca10dc2588123085a332c664828d01ca45d434083e500061bec34a86f50d5e1ac4133864f0fda035c98b80351ade381c83240e58bc206bc3fc847280e7334435586af19921514286852d199a12a40368003198e1ab43578123085a039466581b519a60fdc66a80732172112c12d813682af1bec37a86ab0d5e17542a441518cd203a20a0c6ab0d5e15242a285cb07c9049e35586af0a5a1512072c0e5066e3332072c45f08ce332a001c003287902de19a8a708007000c34a864f016e094c9e640b78006193c35686950d5e34449e6812304aa3324236813a8007000c05b814102061a5c37a82f11d1219fa05bc26f0281000e0a0826f0282040c07286fb0d5a1bf437a86ab0d5e1ac4135815102ae000c09380b682af133c37a85a107ca021401187ee82a31a5434d91aa82831aac01c80e50d560c0c0a082f105f21a5c0a881570bc2) (ReplayFast.packedGroup 6 0x394055402da7860014538805b01560014026801f005a4d6a02dc01f01de016a02ec1af10c61eec878886d0fc217840c0405b800a024c05581af10da1f8443187bb13e62a64519905121e20a74882404f800a28e2025c8630f760232020c0051886188c602401f800a00949918d510155004e0d78863104200142c4904d02da2d3a007c2a7074e035a002c6650009003656b800a800b013c02580051d06004c1d38579003604c474c801f03d625644ae8c3717ae30ac61990fb0bb2218c430883f10320a0c6178d790b06003c1dc83b71052016c020814b082a17ec76d800d01f2009482d811116a6136c26e820d041204a202dcc2f12b2002c02e800c8027031406b8207035e218c41080051d06005c027804b14760dbc005802500b62d3455d8bfb17e220d42c485690026413202dc00b018a06bc4318821000a3a0c00b80af16de2d9c1e68aa4809f012c0028e83004a013c5a9904b015e2f5a025c04b00b6001404c8e828097016c02580051d0628c48258dda80b7012c0308bfa809701841ec81eb000a17bc36f8e83003a13d4039830d015e062404f89831912016c35c816f193641ac43085d90a62012c39b820909b6044c0928765027102be06280d71d2e06ba04fce8320960012039c06100e600940028e8316de02661f7904b018901ce03080051d0600945b78a0b03b2412c552406183d6063c03080251405018687d830d00e63f7a004c0f701710016741800500c200540624005804a002404c80931d06199400a8005015e2dba002c1af10c6034c00282070bc220fc04c8665013e1f3c0578b4d062e02ec2fd40af835e218c332834113a1027e7418b53068200545624099835e218c002820701a61eec332809916a643c45eb4099800a081c0d788630cca024c3dd809916de43c45fd4099800a026400282070cca06bc43187bb02d211d40d788630f76178487880c2813306bc43182070cca1eec741816901ca06bc43687e1169a0b8c697910501aa002a004c005040e19940d788630f762d948788bee800b034c0d788631022024c36f81230132002c797809f000a00243328c8105c62fba002c0d3035e218c40881230132002c797809f0126009474180d7074e1f3c3dd80050cca2d9464080af17dd026674180d7074e026405f40e5a1e2063a069c7171d0502fe36f80be819306bc43687e11cfa4412063c565001502f6199800a81730b14074405990c220647f8886310423afc2c4805905a240d202cc4d90a36416c02c854e8123106c091407d80fa348202fc0b901a6032406381230d921c8c048929500be14ec06480d3018e048c05e809081a702e42d185a528b2034c16b94b880bf37b498a805e81a7031c82f40c98a7a045421640b9822a14ec06387230cb2220484580b90d0d031e2e58d3c817b194484540b9817209ac1379030817314f421680910245000e00183e6816f000c70140b380061cba056c0031ff5028600187a8813b000c114409b8006106204cc00315b5025e001873c812b000c1a4408f8006494a045c003024101d600186a8808313949f88a290972032201dc0110f3e004432a803b01324f1c008c00300220184062819d1d050056001819c802300445228a2500820044028801500ea412c4f940758d760094372886310da1f3c3f08081128a2abc0c74041804a022c03a8b830d7601044a28cc310c62184436804b0f9e1f0c3f08097182d01d60458025141a0104430886d1fe21f0c03a408b804a022c5e78b031696188c5c7408b802200940458015156a2d2c5e78b8f082e414a045c0030022014400d804110c23fc40458bcf1782023c0ce8bc8811f2c44879408b8246022c31f8025011e01040aa886110da2d3c7f88146811f305c09a86d08117014400d89c9074e15e401286e310c621844368ff10fc2022c1ee82df011e02545c1833d182d0256827857b0b12034c005408f96ea0cf4602408b80222c4203accc3128a012c18586bb06aa1f842d383b120e245bc0a38fcb205e12b416281b50c2a08c407b810702323942028c01101560136049804d00a20a44020886d0fc221843e18ff1144a232c5888a4511123b4c7e582c102b90146049804110c61eec43687e1144a2c444f98e21148901360498a988023004412094428083414ca34402d80063e62009c413021100460088123005a004c06b8207009e090402080d7040e090482988630f7601346a18dd717922ec45dc84bf06de3b44005404d81ae081c4a28ab4808325145e74013809e090454c802d0482004c546402d80063be4016403780063be2016c0030e560e7c0088241009e048c2b4870105de00140058207005a1ad401b8add1dba2b4a01bc0030e560e7c3808005040e15a400882411a8625145dc402d95e232a403a8c9880230e2c120844906061ca41c5804f04822e0c09187ad16fe41b44318811002200b4505855900160dbc5b98b6d08364c8c27f402d80060e7c3948f63001609042b48b6d223a2dca009c00307421ca417e8559269a002a008c00307421ca49d1934d16e6002c88e8b6c801729843328051002200b40058a8b006e058c82582d8801700b40088703002605ec04a90fb0016010465a400b805a004c026800b00221c0c0bd8bc718160c3c62383b1204e09fc4d983948027000c005802d0bde0044030819d05b1002e01681af10da)))) (q (q (ReplayFast.packedGroup 6 0x2d45234065816a2bf202fc0b51689016e05a8b9e80a31bcc002404f8bea02aa024c0fb0009002e00283892416156c00540278e42001200fc005016a009c027872300be14ec02c801f26324a547d1804900a237b402d80d9229e0c6c7c84051800a009c0248657085901260028027009e0164391801f26324a547d18f9b006e01247d8401f800a009c02780590a76014400f8f9a80b3001429d865100b1007e013801f1d5a009403d8fcf1f4501460028027022a0062027c0271ae5012632b8018804f001400f8ead011e14f401880831f46012400680a7004e458c72d8191009e506c0d080b10c11012600280b50062020c7d1853d011e01240c486d903822faa024c0491b8603c400f8ead007e13d40288f27021e1d9a028c08f003e13d40248dc301e23ab401f921101363bba027c0b50db207044ee4049800a012401880831f4601b429e808f003e3ab48b1826904de396c12e8f391efe01140c2800100ca4fd40f380ed0ea63bbc028810d01f90126002803101063e8c29e808f003e3ab4818805b004e458c02b80d91bfa396c0738ef31efe01140c88faf017a12a405492110382021c7774031839e0012013c09f0125007e002804900f240c47d8801f011e14f428490131f3600bc6e19163214a38247798a6914c6297c2c18fae803f001403c8049004a35bc00f86cb0de61c8c2a08521004e3e6c4cd8018804f0934228811f0061007e00280791f6201240129295214e013c22b80d10d9a42943798dc30dee00bc00f8f9b004e01d2041c005011e404c29e92952116020c7d74079800a00940458f9b0dd21bb402486570ca24a548538faf0e1e0064047853d0105013e22c8455011e35ba024c0251f4601b4069808b1f36029c8b180cd214a09a41378e5b04ba3bbc0738f3900f23dfc024800103620b04076804f092e2ae2045c24d01161142069c0251f6200dc3398f9a8117001437485fd0115033608d93f7011e2c2406690a4815f038406880e3096602ba064c005022a29c43338182818f14ec00240c587120012061cdef000902fe7e794151d52010c75640bb8cae001205cc005039e09247d3404b9aa6012c75540338066181c13e40b5a7820012057cdeb005102ae2f98918814b3f3ca0a80a51f1902a65478a9b0b0629fa052c0431f21027e04f90331525027e2c4858114f5027608a8004813704343b340998d7e1c2c2bd85890179025e3f8807d0af616240b580bc8127032c7d74029803600a202dc05b007601346e1405b80b6371a047c539000901d603a8faa80170224005401980321d02046ceb1011a3aa47e78eab007601346a991571d59023601c80371d5a5054755401f803e031a03cce5b1efe0a6c79c40759f5e153479340739ba200ec7e04063800a03fc03140298052031a031c0050c721c8429c81150022018c1a2805d004a455c932807314fa2a645888081148a2a34185858306a23cd49ae822d26ad01ce0048a7f00222a6c5478beb00220d148f88b0521e621e43dd8a0f1bb227d2031cdef022a28940048def144d01865128009144d017629e800480b7012c7d840598a8a1c8c02ac54509a21bca028c43b0245013e21f8122809b118c091404b88ca048a021c46b0245010623781228077119c091403988d2048a01bc45f024500be23681228017159c005402d8ae6002a014c5710015007e275800a803b177c03c40198bde13a200bd0a50a161502009c659000900463778004801f017c002c0050071002631e8122800b006406b800f004a001400c80171eda0022007c00f0022003c0028019004a054c0098025001e00149eb831d03f2018c0be93990db601d2009c00f00122b5c0d780050136007a007c655239600242ff803b0caa3f8410990fd234a318c04e9398800b005c00486df0032035c10e801d0a8e006406b80050012005c0128042800b002400b86df0032035c10e801d0a8e006406b821d001e00a4004801901ae08742b88017000a00ec2f0821b040e009434584310152036c2e685cb16b203245a7400f802e001400c80d7043a002401d81af10c61eec36f801d0436081c012800b005a15d4007813f025e0cac5558b7500262e0a016c009007606bc00b80050032035c10e800b10d620dc43187bb02461b7c00e8207004a01540b48ea3005a3262007c0090506003c32f4029800a2a6200dc4e500150066004803b003615e400c80290e3a02b404d4019a732002400d8019012d006e004803b035e00bc00d80f5003d00be00485792732023c9cc83a701ea05c4004803b048a048c1d386f9035e218440c88690fee178401b804100961104834800b09ca4bb41498381005e37dc20a8685097611c2017c6f9001213949768293070237dc0178684809700ec00b8025000a314402e8b7e8083005c012800516ea010459c4037801200ec1228123000a1be40d78861103221a43fb85e112a2301460990690016139414983811bee1a1425d8fe3082a00be56b85cb032e0b7200fc005002e007c027817100962c72016c03b035e048c0028059190d007e00280a4802f007c00b9472803f00bc01d40178076002400b80b4801300243cf802c8013007c0028a451196024c54c8a33075e00240028050803f4d6c0168037000a007c53840098bc21ad401682910bae146473f84ad036a0022016c03b035e218c3dd802d040e) (ReplayFast.packedGroup 6 0x8ec75d8d690e12081c16f8879045a1eec13b904722c604bc99181a102d6011c0c74005818602744ef40038192000600880c3003a1704043808f002600040028003117e455c0828085001a008c7fe806f013e3f247dd80371f81000e000800300c6023c1588509000a0094009801d0b82021c037818f0102002c00c8fc31d6a374c0458a1f1502027c0da803f115e01f40ad80468007001400080410026021c047806f0006005c00c4003803a1704047809f0006001a00cc0731f91005e01280448007009405780bd005200340cb800301990016047801d0b8251bc000c005011e0104009801d0b82021c00086a30d4e14042818089003601bc0169163008618bc04a80311cc6237c7e48ef51d6a03ec03840018026021c01380010a0a01bc00f802c800300d400b806f0c1600940208013003a021c015803d22c600cc0218001005e00c402b80b6802f0104009808f004a00742e08087202600a405080d100de005c06c8019013e3f1200cc5c1013e006200bc013011e005c01640358082023c01280350166115a01ac013003a021c01a806f005700e42e18fc900563f0201ccfbf1f8e00ec6e740358026009c00fc03d0d0d007600e805d01e9007604e80f9011e00d453f805d004a022c5188bbf195e282c5178cad0d8e012402992bd1aae007c43f829f003900d601a805d1462021c04780251526282c0098041001600e4097800d019603ec7dd8fc9006e3f04022c4b1014100e6a3d90f702d61ee47f880988017023c28282b100c63f0ca378fc901f6145c0058ef4806b01740e9805d14622a4c03c809705be004c3414009802600940618049013a00240108b4a80130124061809d004e0024335866d0c161c0c072867f0d02011416f82f1007a00e403f8f6b0e0a050c1ee928b01621f740d687bb00c2019c0788101021642043a183fd065603046c18ee08013012402580c3004a017c013809d01ce1a0402d8065006a00e4004820b1e6218647a1404b8c16009c022867e8093009c1a2860b0e060014009867f0d02011401c8f6b0e0a021c0a140458962429c206845480030124000400b80160002021c2590001010604d8000807b09ac000403984a6000201ac25f000100ce1328000806300c401c80371f7d00c67dc804d1f6d00be7af8e631e7603b47c0402d805a00bc01c80431ba500be6e7802f1f8d00b67dc8dcb00823ef2015c04d007637a2010c6650002031450d401f84660b14384401d8bb20074104820d01ee007c105830b0d820084035806d06aa1f2442085f50c3d008607b80350039007e0da830b0d8212b42c28d6910f221ec3dd87a50f8e411c8d081190f26157a00ec5d907620c2c3608f3511120d4481f88470412082c1068879046606c407b87bb208e0464a0f4001818600c404e8001004a004c077809327ea059c0b2803301be0be406e40199f9201046e84001813a0002007c02d01d1000600e80010a820094040808f003e0004009800f14fa28940418a8d0b060062007c013004a0204047801f0e0600c4000800f00c2002403a80a90031003e009808f003e00c4000800f151e29ec0e08020801f023c381802b011e3ecc00785830af203a4747402ba52a0f5c7d380b51f29007e008801f01de024c540401f803e14340e08a990012008601380130171007e00880311535007604980ee80330c2c1d88f3526ba10a41a8400f81563ecc003c0d501a500060108001018e003c003869908b2421c0528dbc800f01740128019000e031c2e0801d003e020403d8dc1007e1fcc09980c8803f001c00c805d018e009403d8eec803b01740128019000e0004063807b0032017400785c11dda458c03b8f8f1cae41dc02280fd032206c44e980910661001e012805d00320534063801301190006012805d00320534063800f003a023473b80011aa602fc012800f00ba006400e814d018e023473b80011aa63aac025801f0b963abc078851709520204313808b143e05140514001a2c6001c134826f04ba3a3474f81b9000100764f6943f076203ac04040198026014400c8021018e0074015808d0312003c2e0806f007901460078086807b36f43aa8ee88057009433940198042031c00e80a70056004c028869d0c0600f402e8018807b3e7c7cb803b1b7d00ae0539415252a4c6200ec02b003a031c010869900ba003c8ab80d9003e41dc7c7804d1f2a02ec216402b818e008434c91630aee01740078025003a0364067810303ea0e9c06d80b51eee3b5c147402180ba016200ec01d1bfa008c063805d014e09bc02a84570042098412a800f010e458c2bb802503ea02b4433803d01c23cdc7298f75052e27d200ec00f010e458c03b857700ba031c01280ff0b9604140fa8085256a0e9c0118ffd005603cc00e80d71dd63e7428b80fc8057031c774920d1f2600ac7c740ff814e001498c40fd9f2e03646e040fb8afa162454940d781ae06dc071400591ce001205ac0b5063503e607f800481eb02d442440f3816a0b9a077d057000903ae05a8a3c81d31fd400240e78a660012072c5cf0009038e05a8b1081c302d4582406f816a01ba06dc0b515f5035e05a82d481ab02d49f440d3816a4f92066cfd7000902c605a8116815740c400240a78e46001204dc6eb0009024e3668004811702d451f4087816a0f3a041c0b5148901e605a8a4280eb)) (q (ReplayFast.packedGroup 2 0x3c00a83bf151d00260018a9a8003000453940078002001c2168081029a00240648133036e004c0278ebc8013001c00180f91d49001e00180f91529001607c80750007000c0038005036e1764362809d28e602041858e0d10aa134c0078c02800f000404080050616004c008809d01862a6404180e30012) (q (ReplayFast.packedGroup 1 0x40088003152a00840048081000a000c0038f351cf208ec89881b5095a0b1407b80690b3a0402003c0810006082c4fa800500120ec40db80070006) (ReplayFast.packedGroup 0 0x9404e80f90006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32757 : (runProg 6 (evenMask 217) (s32757,get4 s32757 0) p32757).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h54 h64 h76 h84 h93 h100 h102 h108 h117 h119 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32757 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3668,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4787 u12 12) u76 76) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),(R Z5545 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,(R Z6891 u28 28),Z2602,Z2602⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z3895 u12 12) u76 76),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1025,(R (R Z4875 u12 12) u76 76),Z1025,Z1025⟩,⟨(R u117 Z1911 117),(R Z5716 u102 102),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R (R Z2926 u118 118) u119 119) 120),Z7054,(R u120 (R (R Z2926 u118 118) u119 119) 120),(R u120 (R (R Z2926 u118 118) u119 119) 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4230,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1225 84),(R Z5211 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2164 108),Z6522,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7275,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z647,(R Z4547 u102 102),Z647,Z647⟩,⟨(R u84 Z1422 84),Z5406,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2404,Z6772,Z2404,Z2404⟩,⟨Z3447,Z7703,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z905 84),(R (R Z4805 u12 12) u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1729,(R Z5590 u100 100),Z1729,Z1729⟩,⟨Z2642,Z6912,Z2642,Z2642⟩⟩,⟨⟨Z270,(R (R Z3992 u12 12) u76 76),Z270,Z270⟩,⟨Z1103,Z4931,Z1103,Z1103⟩,⟨(R u7 Z1987 7),Z5768,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),Z7120,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4307,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1282 u93 93),Z5246,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2217 108),Z6646,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7354 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R Z699 u80 80),Z4619,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u126 Z1542 126),Z5438,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2434,Z6815,Z2434,Z2434⟩,⟨Z3501,(R (R Z7747 u28 28) u119 119),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3789,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z948 84),(R (R Z4830 u12 12) u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1773,Z5616,Z1773,Z1773⟩,⟨Z2680,Z6964,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4019 u12 12) u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1135 7),(R Z4977 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2052,Z5958,Z2052,Z2052⟩,⟨(R u57 Z3031 57),Z7155,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z483,(R (R Z4374 u93 93) u100 100),Z483,Z483⟩,⟨Z1339,Z5301,Z1339,Z1339⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6726,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3341,Z7549,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z725 7),Z4702,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1585,Z5475,Z1585,Z1585⟩,⟨Z2454,(R Z6841 u28 28),Z2454,Z2454⟩,⟨Z3570,Z7779,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1008 84),(R (R (R Z4851 u12 12) u76 76) u102 102),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1822,(R (R Z5661 u100 100) u102 102),Z1822,Z1822⟩,⟨(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),Z7006,(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4067 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1184,Z5021,Z1184,Z1184⟩,⟨(R u57 Z2102 57),Z6138,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7225,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),Z4435,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1373,(R Z5354 u100 100),Z1373,Z1373⟩,⟨Z2336,Z6746,Z2336,Z2336⟩,⟨Z3388,Z7605,Z3388,Z3388⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4750 u12 12) u76 76),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1637,(R Z5515 u93 93),Z1637,Z1637⟩,⟨(R u121 Z2541 121),Z6866,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3619,(R Z7852 u119 119),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z873,(R (R Z4791 u12 12) u76 76),Z873,Z873⟩,⟨(R u65 Z1698 65),(R Z5559 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2612 u118 118),Z6895,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3947,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1053 117),(R (R Z4881 u12 12) u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1928,(R Z5724 u102 102),Z1928,Z1928⟩,⟨(R u57 Z2940 57),Z7061,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z386 u80 80),Z4248,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1235,(R (R Z5223 u93 93) u100 100),Z1235,Z1235⟩,⟨(R u108 Z2177 108),(R Z6538 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7290,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z652,Z4563,Z652,Z652⟩,⟨(R u84 Z1429 84),(R Z5421 u93 93),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2413,Z6795,Z2413,Z2413⟩,⟨Z3454,Z7710,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3750,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z910,(R (R Z4812 u12 12) u76 76),Z910,Z910⟩,⟨Z1746,(R Z5598 u102 102),Z1746,Z1746⟩,⟨Z2655,Z6919,Z2655,Z2655⟩⟩,⟨⟨Z294,(R (R Z3997 u12 12) u76 76),Z294,Z294⟩,⟨Z1108,Z4944,Z1108,Z1108⟩,⟨(R u7 Z1995 7),Z5778,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7129 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),Z4319,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5259 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2222 108),Z6702,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7364,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z703,Z4646,Z703,Z703⟩,⟨(R Z1547 u93 93),(R Z5454 u102 102),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2439,Z6821,Z2439,Z2439⟩,⟨Z3519,(R (R Z7753 u28 28) u119 119),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3821,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,(R (R Z4836 u12 12) u76 76),Z969,Z969⟩,⟨Z1790,Z5630,Z1790,Z1790⟩,⟨Z2694,Z6973,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4024 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),Z4989,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2064 120),(R Z5990 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z3045 121),Z7170,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4391 u93 93),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1358,Z5320,Z1358,Z1358⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6732,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3355,(R Z7578 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4736 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1597,Z5488,Z1597,Z1597⟩,⟨Z2482,(R (R Z6847 u28 28) u119 119),Z2482,Z2482⟩,⟨Z3577,Z7794,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3862,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1012 84),(R (R (R Z4858 u12 12) u76 76) u102 102),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1830,(R Z5674 u100 100),Z1830,Z1830⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7016,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4100,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5034,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2119 121),Z6206,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u108 Z3105 108),(R Z7248 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z545,Z4462,Z545,Z545⟩,⟨Z1379,(R Z5365 u102 102),Z1379,Z1379⟩,⟨(R Z2345 u125 125),Z6751,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3415,Z7613,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4771 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1653 u80 80),(R (R Z5523 u93 93) u100 100),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z2548 121),Z6875,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z892 84),(R (R Z4797 u12 12) u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1704 65),(R Z5571 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,(R Z6900 u119 119),Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z3976 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R (R Z4887 u12 12) u76 76),Z1076,Z1076⟩,⟨(R u54 Z1936 54),(R Z5733 u102 102),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u57 Z2947 57),Z7090,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4266 u100 100),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1250 57),(R Z5234 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2202,(R Z6562 u28 28),Z2202,Z2202⟩,⟨(R (R Z3259 u119 119) u125 125),(R Z7333 u28 28),(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩,⟨⟨(R u16 Z663 16),Z4586,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R Z1443 u76 76),(R Z5426 u93 93),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2425,Z6801,Z2425,Z2425⟩,⟨Z3470,(R Z7736 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z932,(R (R (R Z4819 u12 12) u76 76) u93 93),Z932,Z932⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5602 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2662 u119 119),Z6924,(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4002 u12 12) u76 76) u100 100),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1119,Z4953,Z1119,Z1119⟩,⟨(R u71 Z2010 71),Z5806,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7135 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z450,Z4334,Z450,Z450⟩,⟨Z1322,(R Z5267 u102 102),Z1322,Z1322⟩,⟨Z2226,Z6714,Z2226,Z2226⟩,⟨Z3319,Z7499,Z3319,Z3319⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4654,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1560,(R Z5458 u102 102),Z1560,Z1560⟩,⟨Z2444,(R Z6829 u28 28),Z2444,Z2444⟩,⟨Z3546,(R Z7761 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1000 84),(R (R (R Z4841 u12 12) u76 76) u100 100),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1808,Z5638,Z1808,Z1808⟩,⟨(R u84 Z2701 84),Z6984,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4030 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R Z5005 u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),Z6018,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3055 121),Z7207,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z491,(R Z4400 u93 93),Z491,Z491⟩,⟨(R Z1363 u28 28),(R Z5339 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6737,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3373,(R Z7590 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u16 Z761 16),(R (R (R Z4740 u12 12) u76 76) u102 102),(R u16 Z761 16),(R u16 Z761 16)⟩,⟨(R Z1602 u93 93),Z5502,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u108 Z2491 108),Z6853,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3593,Z7809,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1016 84),(R (R Z4862 u12 12) u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1839 u44 44),(R Z5686 u100 100),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z2848 u53 53) u56 56),Z7025,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4195,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5046,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u121 Z2126 121),Z6394,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u108 Z3117 108),(R Z7254 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z618,(R Z4486 u100 100),Z618,Z618⟩,⟨Z1386,Z5375,Z1386,Z1386⟩,⟨(R u126 Z2380 126),Z6756,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3425,Z7630,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4776 u12 12) u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1657 u80 80),(R (R Z5533 u93 93) u102 102),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u54 Z2567 54),(R Z6882 u119 119),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z901 84),(R (R (R Z4801 u12 12) u76 76) u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1714,(R Z5580 u93 93),Z1714,Z1714⟩,⟨Z2632,Z6908,Z2632,Z2632⟩⟩,⟨⟨Z247,(R (R Z3986 u12 12) u76 76),Z247,Z247⟩,⟨(R u54 Z1083 54),(R (R Z4893 u12 12) u76 76),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1977,(R Z5742 u102 102),Z1977,Z1977⟩,⟨(R u121 Z2952 121),Z7102,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4278,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1270 121),Z5239,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2209,Z6622,Z2209,Z2209⟩,⟨(R u126 Z3291 126),Z7340,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z686,Z4598,Z686,Z686⟩,⟨(R (R Z1471 u30 30) u61 61),Z5433,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2429,(R Z6808 u28 28),Z2429,Z2429⟩,⟨Z3489,(R Z7742 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z942 u20 20),(R (R (R Z4826 u12 12) u76 76) u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1767,Z5609,Z1767,Z1767⟩,⟨Z2666,Z6929,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4011 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1127 u118 118),(R Z4966 u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2021 71),Z5827,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3021 57),Z7147,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4363,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1331,Z5279,Z1331,Z1331⟩,⟨(R u108 Z2271 108),Z6720,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3326,(R Z7526 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z719 7),Z4686,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1569,Z5467,Z1569,Z1569⟩,⟨Z2450,Z6836,Z2450,Z2450⟩,⟨Z3563,Z7771,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3837,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1004 84),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1816 u100 100),Z5652,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u120 (R u84 Z2710 84) 120),(R Z6995 u28 28),(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4044 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R Z5011 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),(R Z6062 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),(R Z7217 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4425 u102 102),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1368,Z5346,Z1368,Z1368⟩,⟨Z2323,Z6741,Z2323,Z2323⟩,⟨Z3382,(R Z7595 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u16 Z774 16),(R (R Z4744 u12 12) u76 76),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1606,(R Z5511 u93 93),Z1606,Z1606⟩,⟨(R u57 Z2509 57),Z6860,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,Z7825,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3882,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1020 84),(R (R Z4868 u12 12) u76 76),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1893,(R Z5701 u100 100),Z1893,Z1893⟩,⟨(R u120 Z2921 120),Z7045,(R u120 Z2921 120),(R u120 Z2921 120)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4215,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5202,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6442,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3203 126),Z7267,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z629,(R Z4523 u102 102),Z629,Z629⟩,⟨Z1391,Z5391,Z1391,Z1391⟩,⟨(R u126 Z2393 126),Z6762,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3441,(R Z7688 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4783 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),(R (R Z5537 u93 93) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u54 Z2579 54),Z6887,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R (R (R Z4788 u12 12) u76 76) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),(R Z5550 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2607 u118 118),Z6892,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u84 Z179 84),Z3915,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1044,(R (R Z4876 u12 12) u76 76),Z1044,Z1044⟩,⟨(R u117 Z1914 117),(R Z5717 u102 102),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 (R (R Z2927 u118 118) u119 119) 120),(R Z7058 u28 28),(R u120 (R (R Z2927 u118 118) u119 119) 120),(R u120 (R (R Z2927 u118 118) u119 119) 120)⟩⟩,⟨⟨(R u71 Z366 71),Z4232,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5216,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u108 Z2166 108),Z6526,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3211,Z7276,Z3211,Z3211⟩⟩,⟨⟨(R Z649 u93 93),(R Z4549 u102 102),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1424,Z5407,Z1424,Z1424⟩,⟨Z2407,Z6774,Z2407,Z2407⟩,⟨Z3449,Z7705,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3737,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z906 84),(R (R Z4806 u12 12) u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1735,(R Z5592 u100 100),Z1735,Z1735⟩,⟨Z2643,Z6915,Z2643,Z2643⟩⟩,⟨⟨Z271,(R (R (R Z3994 u12 12) u76 76) u93 93),Z271,Z271⟩,⟨Z1104,(R Z4940 u100 100),Z1104,Z1104⟩,⟨(R u7 Z1990 7),Z5772,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z7121,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4308,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,(R (R Z5247 u100 100) u102 102),Z1288,Z1288⟩,⟨(R u108 Z2219 108),(R Z6650 u119 119),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u126 Z3302 126),(R Z7355 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z700 u80 80),Z4623,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u126 Z1544 126),Z5441,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2435,Z6816,Z2435,Z2435⟩,⟨Z3503,(R Z7749 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3795,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z950 84),(R (R Z4831 u12 12) u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1779,Z5619,Z1779,Z1779⟩,⟨(R (R Z2689 u20 20) u56 56),Z6965,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4020 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),(R Z4978 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2053 u56 56),Z5962,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3032 57),Z7156,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z484,(R (R Z4379 u93 93) u102 102),Z484,Z484⟩,⟨Z1340,(R Z5313 u93 93),Z1340,Z1340⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6728,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3351,Z7550,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z742 71),Z4731,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1586,Z5476,Z1586,Z1586⟩,⟨(R u16 Z2463 16),(R Z6843 u28 28),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3572,Z7780,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1009 84),(R (R (R Z4852 u12 12) u76 76) u102 102),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1824,(R Z5670 u100 100),Z1824,Z1824⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7007,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4074 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1203 u20 20),Z5023,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2112 121),Z6142,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7231,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z541 u76 76),Z4439,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1375,(R Z5362 u100 100),Z1375,Z1375⟩,⟨Z2339,(R Z6747 u119 119),Z2339,Z2339⟩,⟨Z3390,Z7607,Z3390,Z3390⟩⟩,⟨⟨(R u16 (R Z783 u12 12) 16),(R (R Z4768 u12 12) u76 76),(R u16 (R Z783 u12 12) 16),(R u16 (R Z783 u12 12) 16)⟩,⟨Z1639,(R Z5516 u93 93),Z1639,Z1639⟩,⟨(R u121 Z2542 121),Z6867,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3692,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z882,(R (R Z4792 u12 12) u76 76),Z882,Z882⟩,⟨(R u65 Z1700 65),(R Z5560 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z6896,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z3973 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1056 117),(R (R Z4882 u12 12) u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u54 Z1930 54),(R Z5726 u102 102),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u57 Z2941 57),Z7063,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z387,Z4255,Z387,Z387⟩,⟨(R u57 Z1239 57),(R (R Z5224 u93 93) u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2187,(R Z6542 u28 28),Z2187,Z2187⟩,⟨(R (R Z3234 u61 61) u64 64),Z7320,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z653 16),Z4567,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u84 Z1431 84),(R Z5422 u93 93),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2415,(R Z6796 u28 28),Z2415,Z2415⟩,⟨Z3456,Z7713,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3754,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z915,(R (R (R Z4813 u12 12) u76 76) u93 93),Z915,Z915⟩,⟨Z1758,(R Z5599 u102 102),Z1758,Z1758⟩,⟨Z2659,Z6920,Z2659,Z2659⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z3998 u12 12) u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1110,Z4946,Z1110,Z1110⟩,⟨(R u7 Z1996 7),Z5790,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7130 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4327 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5260 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2223 108),(R Z6706 u119 119),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u126 Z3306 126),(R Z7491 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z704 u80 80),Z4647,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1553,(R Z5455 u102 102),Z1553,Z1553⟩,⟨Z2440,Z6822,Z2440,Z2440⟩,⟨Z3521,(R Z7754 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3822,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z997 84),(R (R Z4837 u12 12) u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1791,Z5632,Z1791,Z1791⟩,⟨(R u84 Z2696 84),Z6976,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4025 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),Z4990,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2076 120),Z5998,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z3046 121),Z7175,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4393 u93 93),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1360,Z5321,Z1360,Z1360⟩,⟨Z2295,Z6734,Z2295,Z2295⟩,⟨Z3357,Z7581,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4737 u12 12) u76 76) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1598,Z5493,Z1598,Z1598⟩,⟨(R u108 Z2485 108),Z6848,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3579,Z7798,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3863,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1013 84),(R (R Z4859 u12 12) u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1831,(R Z5678 u100 100),Z1831,Z1831⟩,⟨Z2842,Z7019,Z2842,Z2842⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4114,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u84 Z1209 84),Z5036,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2121 121),Z6222,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u108 Z3107 108),(R Z7249 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z599,Z4467,Z599,Z599⟩,⟨Z1381,(R Z5366 u102 102),Z1381,Z1381⟩,⟨(R Z2346 u125 125),Z6752,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3417,Z7615,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4773 u12 12) u76 76) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1654,(R (R Z5526 u93 93) u100 100),Z1654,Z1654⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6876,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z894 84),(R (R Z4798 u12 12) u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1706,(R Z5572 u93 93),Z1706,Z1706⟩,⟨Z2625,Z6901,Z2625,Z2625⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z3982 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,(R (R Z4888 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1937,(R Z5736 u102 102),Z1937,Z1937⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7097 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4269 u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1253 57),(R Z5235 u100 100),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2204,(R (R Z6566 u28 28) u119 119),Z2204,Z2204⟩,⟨(R Z3260 u125 125),Z7336,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4587,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1461,(R Z5429 u93 93),Z1461,Z1461⟩,⟨Z2426,Z6804,Z2426,Z2426⟩,⟨Z3471,(R Z7738 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,(R (R (R Z4820 u12 12) u76 76) u93 93),Z935,Z935⟩,⟨(R Z1762 u100 100),(R Z5603 u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2663,Z6925,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4003 u12 12) u76 76) u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1124 u118 118),(R Z4955 u102 102),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2012 71),Z5817,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3018,Z7138,Z3018,Z3018⟩⟩,⟨⟨Z459,Z4338,Z459,Z459⟩,⟨Z1325,Z5270,Z1325,Z1325⟩,⟨Z2233,Z6715,Z2233,Z2233⟩,⟨Z3321,Z7514,Z3321,Z3321⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4666,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1562,(R Z5459 u102 102),Z1562,Z1562⟩,⟨Z2446,Z6831,Z2446,Z2446⟩,⟨Z3547,(R Z7766 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1001 84),(R (R (R Z4842 u12 12) u76 76) u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1813 u100 100),Z5641,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u120 Z2703 120),(R Z6992 u28 28),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4031 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R Z5006 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),Z6022,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3056 121),Z7208,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4415 u93 93),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1364 u28 28),(R Z5341 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6738 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3375,(R Z7591 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u16 Z768 16),(R (R Z4741 u12 12) u76 76),(R u16 Z768 16),(R u16 Z768 16)⟩,⟨(R Z1603 u93 93),Z5508,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u108 Z2497 108),Z6854,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3595,Z7810,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1017 84),(R (R Z4863 u12 12) u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1843 u44 44),(R Z5691 u100 100),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7026 u119 119),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4199 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 Z1217 120),Z5056,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2128 121),Z6406,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3119,Z7262,Z3119,Z3119⟩⟩,⟨⟨Z620,(R Z4510 u100 100),Z620,Z620⟩,⟨Z1388,Z5376,Z1388,Z1388⟩,⟨(R u126 Z2384 126),Z6757,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3427,(R Z7631 u119 119),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4778 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1658 u80 80),(R (R Z5534 u93 93) u102 102),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u54 Z2572 54),(R Z6883 u119 119),(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z902 84),(R (R (R Z4802 u12 12) u76 76) u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1723,(R Z5586 u93 93),Z1723,Z1723⟩,⟨Z2633,Z6909,Z2633,Z2633⟩⟩,⟨⟨Z267,(R (R Z3987 u12 12) u76 76),Z267,Z267⟩,⟨Z1088,(R (R Z4897 u12 12) u76 76),Z1088,Z1088⟩,⟨(R u7 Z1981 7),(R Z5746 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),(R Z7108 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4289,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),Z5240,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2210 u44 44),(R Z6626 u119 119),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7341,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z687,Z4602,Z687,Z687⟩,⟨(R (R Z1472 u30 30) u61 61),Z5434,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2430,Z6810,Z2430,Z2430⟩,⟨Z3491,(R Z7743 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3764,Z35,Z35⟩,⟨Z943,(R (R (R Z4827 u12 12) u76 76) u102 102),Z943,Z943⟩,⟨Z1768,Z5610,Z1768,Z1768⟩,⟨Z2668,Z6930,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4014 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1128 u118 118),(R (R Z4968 u93 93) u102 102),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2030,Z5842,Z2030,Z2030⟩,⟨(R u57 Z3022 57),Z7149,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z472,Z4366,Z472,Z472⟩,⟨Z1336,Z5286,Z1336,Z1336⟩,⟨(R u108 Z2274 108),(R Z6721 u28 28),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3333,Z7537,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z720 7),Z4687,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1574,Z5472,Z1574,Z1574⟩,⟨Z2451,Z6837,Z2451,Z2451⟩,⟨Z3564,Z7773,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3840,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1005 84),(R (R (R Z4848 u12 12) u76 76) u100 100),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1817,(R (R Z5653 u100 100) u102 102),Z1817,Z1817⟩,⟨(R u117 Z2764 117),(R Z6996 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4046 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),Z5014,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2097 57),Z6118,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3060 121),Z7220,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z519,(R Z4427 u102 102),Z519,Z519⟩,⟨Z1369,Z5350,Z1369,Z1369⟩,⟨Z2330,Z6742,Z2330,Z2330⟩,⟨Z3384,(R (R Z7596 u28 28) u119 119),Z3384,Z3384⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4745 u12 12) u76 76),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u16 Z1614 16),(R Z5512 u93 93),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u57 Z2522 57),Z6861,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3614,Z7830,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3883,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z1021 84),(R (R Z4869 u12 12) u76 76),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1894 u53 53),(R Z5710 u102 102),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u120 Z2923 120),Z7046,(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4218,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1222,(R Z5208 u93 93),Z1222,Z1222⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6446 u119 119),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3205 126),Z7269,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z632,(R Z4525 u102 102),Z632,Z632⟩,⟨Z1392,Z5397,Z1392,Z1392⟩,⟨Z2401,(R Z6763 u119 119),Z2401,Z2401⟩,⟨Z3443,(R Z7689 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4784 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),(R (R Z5541 u93 93) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2584 u58 58),Z6888,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,(R (R Z4789 u12 12) u76 76),Z859,Z859⟩,⟨(R u65 Z1694 65),(R Z5553 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2608 u118 118),Z6893,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3923,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1046 u53 53),(R (R Z4877 u12 12) u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1919 u102 102),(R Z5718 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 (R (R Z2928 u118 118) u119 119) 120),Z7059,(R u120 (R (R Z2928 u118 118) u119 119) 120),(R u120 (R (R Z2928 u118 118) u119 119) 120)⟩⟩,⟨⟨(R u71 Z367 71),Z4246,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5221,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u108 Z2173 108),(R Z6530 u119 119),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3231,Z7284,Z3231,Z3231⟩⟩,⟨⟨(R Z650 u93 93),(R Z4551 u102 102),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u84 Z1425 84),(R (R Z5419 u93 93) u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2409,Z6793,Z2409,Z2409⟩,⟨Z3451,Z7707,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3739,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z908,(R (R Z4807 u12 12) u76 76),Z908,Z908⟩,⟨Z1736,(R Z5596 u100 100),Z1736,Z1736⟩,⟨Z2647,(R Z6916 u119 119),Z2647,Z2647⟩⟩,⟨⟨Z287,(R (R (R Z3995 u12 12) u76 76) u93 93),Z287,Z287⟩,⟨Z1105,(R Z4941 u102 102),Z1105,Z1105⟩,⟨(R u7 Z1992 7),Z5773,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),Z7123,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4311,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5252 u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2220 108),Z6662,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u126 Z3303 126),(R Z7356 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z701 u80 80),Z4627,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u126 Z1545 126),(R (R Z5443 u100 100) u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2437,(R Z6817 u119 119),Z2437,Z2437⟩,⟨Z3505,(R Z7751 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3799,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z952 84),(R (R Z4832 u12 12) u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1787,Z5624,Z1787,Z1787⟩,⟨(R (R Z2691 u20 20) u56 56),Z6968,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4022 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R Z4980 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2054 u56 56),Z5978,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3033 57),Z7165,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z485,(R Z4383 u93 93),Z485,Z485⟩,⟨Z1341,Z5314,Z1341,Z1341⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6729,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3352,Z7558,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4734 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1588,Z5480,Z1588,Z1588⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6845 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3574,Z7788,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z3860,Z88,Z88⟩,⟨(R u84 Z1010 84),(R (R (R Z4853 u12 12) u76 76) u102 102),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1825,(R Z5672 u100 100),Z1825,Z1825⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7013,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4080 u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5029,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2115 121),(R Z6194 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7241,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z543 u76 76),Z4443,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1376,(R Z5363 u102 102),Z1376,Z1376⟩,⟨(R Z2342 u125 125),Z6748,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3412,Z7609,Z3412,Z3412⟩⟩,⟨⟨Z811,(R (R Z4769 u12 12) u76 76),Z811,Z811⟩,⟨Z1643,(R Z5519 u93 93),Z1643,Z1643⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6868 u119 119),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z884,(R (R Z4793 u12 12) u76 76),Z884,Z884⟩,⟨(R u65 Z1701 65),(R Z5566 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,Z6898,Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z3974 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1062 117),(R (R Z4883 u12 12) u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1931,(R Z5730 u102 102),Z1931,Z1931⟩,⟨(R u57 Z2945 57),(R Z7085 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4259 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R Z5227 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,(R Z6550 u28 28),Z2189,Z2189⟩,⟨Z3247,(R Z7322 u28 28),Z3247,Z3247⟩⟩,⟨⟨(R u16 Z654 16),Z4570,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u84 Z1435 84),(R Z5424 u93 93),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2417,Z6798,Z2417,Z2417⟩,⟨Z3458,(R Z7733 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R (R (R (R Z4815 u12 12) u76 76) u93 93) u102 102),Z917,Z917⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5600 u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2660 u119 119),(R Z6922 u28 28),(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z3999 u12 12) u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1113,Z4950,Z1113,Z1113⟩,⟨(R u7 Z1997 7),Z5796,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7132 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z436,Z4330,Z436,Z436⟩,⟨Z1317,(R Z5261 u102 102),Z1317,Z1317⟩,⟨(R u108 Z2224 108),(R Z6710 u119 119),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3317,Z7493,Z3317,Z3317⟩⟩,⟨⟨Z705,Z4650,Z705,Z705⟩,⟨Z1554,(R Z5456 u102 102),Z1554,Z1554⟩,⟨Z2441,Z6824,Z2441,Z2441⟩,⟨Z3524,(R (R Z7758 u28 28) u119 119),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z998 84),(R (R (R (R Z4838 u12 12) u76 76) u100 100) u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1803,Z5636,Z1803,Z1803⟩,⟨(R u120 Z2697 120),Z6979,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4026 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R Z4996 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6002,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u121 Z3047 121),(R Z7178 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4395 u93 93),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1361,(R (R Z5329 u93 93) u102 102),Z1361,Z1361⟩,⟨Z2310,Z6735,Z2310,Z2310⟩,⟨Z3359,(R Z7588 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4738 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1600 u93 93),Z5494,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u108 Z2486 108),Z6849,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3589,Z7800,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3864,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1014 84),(R (R Z4860 u12 12) u76 76),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1834,(R Z5679 u100 100),Z1834,Z1834⟩,⟨Z2843,(R Z7021 u119 119),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z337 7),Z4115,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1210,Z5042,Z1210,Z1210⟩,⟨(R u121 Z2123 121),(R Z6362 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u108 Z3114 108),(R Z7250 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z609,(R Z4477 u100 100),Z609,Z609⟩,⟨Z1384,(R Z5367 u102 102),Z1384,Z1384⟩,⟨(R Z2347 u125 125),Z6753,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3422,Z7616,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4774 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1655 u80 80),(R (R Z5531 u93 93) u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6877 u119 119),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3713,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,(R (R (R Z4799 u12 12) u76 76) u93 93),Z897,Z897⟩,⟨Z1712,(R Z5575 u93 93),Z1712,Z1712⟩,⟨Z2626,Z6905,Z2626,Z2626⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z3983 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R (R Z4889 u12 12) u76 76),Z1079,Z1079⟩,⟨(R u54 Z1940 54),(R Z5737 u102 102),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z2949 121),Z7099,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4271 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1254 57),(R Z5236 u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2206,Z6602,Z2206,Z2206⟩,⟨(R (R Z3261 u119 119) u125 125),Z7337,(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨Z683,Z4591,Z683,Z683⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5431 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2427,(R Z6805 u119 119),Z2427,Z2427⟩,⟨Z3472,(R Z7739 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z938 u20 20),(R (R (R Z4824 u12 12) u76 76) u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5606 u102 102),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R Z2664 u119 119),Z6926,(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4006 u12 12) u76 76) u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1125 u118 118),Z4960,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2016 71),Z5823,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3019 57),Z7143,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z460,Z4341,Z460,Z460⟩,⟨Z1326,Z5271,Z1326,Z1326⟩,⟨Z2241,Z6717,Z2241,Z2241⟩,⟨Z3322,Z7515,Z3322,Z3322⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4667,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1566,(R Z5462 u102 102),Z1566,Z1566⟩,⟨Z2448,Z6832,Z2448,Z2448⟩,⟨Z3548,(R (R Z7768 u28 28) u119 119),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1002 84),(R (R (R Z4843 u12 12) u76 76) u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1814 u100 100),Z5642,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u120 (R u84 Z2705 84) 120),(R Z6993 u28 28),(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4042 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R Z5007 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2091 57),(R Z6026 u119 119),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3057 121),Z7210,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4419 u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1365 u28 28),Z5342,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6739,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3378,(R Z7592 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u16 Z772 16),(R (R Z4742 u12 12) u76 76),(R u16 Z772 16),(R u16 Z772 16)⟩,⟨Z1604,(R (R Z5509 u93 93) u100 100),Z1604,Z1604⟩,⟨(R Z2504 u80 80),Z6856,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3596,Z7815,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3880,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1018 84),(R (R Z4866 u12 12) u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1844 u44 44),(R Z5692 u100 100),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2850 u56 56),(R Z7035 u119 119),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4212 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1219 84),(R Z5197 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2136,(R Z6410 u28 28),Z2136,Z2136⟩,⟨(R u126 Z3200 126),Z7263,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z621,(R Z4515 u102 102),Z621,Z621⟩,⟨Z1389,Z5384,Z1389,Z1389⟩,⟨(R u126 Z2386 126),Z6759,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3428,(R Z7643 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4779 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,(R (R Z5535 u93 93) u102 102),Z1659,Z1659⟩,⟨(R u54 Z2573 54),Z6884,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z903 84),(R (R Z4803 u12 12) u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1724,(R (R Z5587 u100 100) u102 102),Z1724,Z1724⟩,⟨Z2635,Z6910,Z2635,Z2635⟩⟩,⟨⟨Z268,(R (R Z3989 u12 12) u76 76),Z268,Z268⟩,⟨(R u54 Z1089 54),(R (R Z4903 u12 12) u76 76),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1984 7),Z5753,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),Z7111,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4291,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),Z5241,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2212 u44 44),Z6634,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3293 126),(R Z7342 u119 119),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z695,Z4614,Z695,Z695⟩,⟨(R u126 Z1539 126),Z5436,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2431,Z6811,Z2431,Z2431⟩,⟨Z3498,(R Z7745 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3775,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z945 84),(R (R Z4828 u12 12) u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1770,Z5611,Z1770,Z1770⟩,⟨Z2669,(R Z6931 u119 119),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4015 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1129,(R Z4971 u93 93),Z1129,Z1129⟩,⟨Z2035,Z5856,Z2035,Z2035⟩,⟨(R u57 Z3029 57),Z7150,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z473,Z4367,Z473,Z473⟩,⟨Z1337,Z5290,Z1337,Z1337⟩,⟨(R u108 Z2280 108),Z6723,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3337,Z7541,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z722 7),Z4688,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1579,Z5473,Z1579,Z1579⟩,⟨Z2452,(R Z6839 u28 28),Z2452,Z2452⟩,⟨Z3566,Z7774,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3841,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1006 84),(R (R (R Z4849 u12 12) u76 76) u102 102),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1819,(R (R Z5656 u100 100) u102 102),Z1819,Z1819⟩,⟨(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),Z7002,(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4047 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),Z5015,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2099 57),Z6126,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3069,Z7222,Z3069,Z3069⟩⟩,⟨⟨Z535,(R Z4428 u102 102),Z535,Z535⟩,⟨Z1370,(R (R Z5352 u100 100) u102 102),Z1370,Z1370⟩,⟨Z2332,Z6743,Z2332,Z2332⟩,⟨Z3385,Z7598,Z3385,Z3385⟩⟩,⟨⟨(R u16 (R Z779 u12 12) 16),(R (R Z4746 u12 12) u76 76),(R u16 (R Z779 u12 12) 16),(R u16 (R Z779 u12 12) 16)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5513 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R Z6862 u119 119),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3615,(R Z7831 u119 119),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3885,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1022 84),(R (R Z4870 u12 12) u76 76),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1897 u53 53),(R Z5711 u102 102),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 Z2924 120),Z7048,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z361 71),Z4221,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1223 120),Z5209,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6494 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3206 126),Z7270,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z638,(R Z4527 u102 102),Z638,Z638⟩,⟨Z1393,Z5401,Z1393,Z1393⟩,⟨Z2402,(R Z6769 u28 28),Z2402,Z2402⟩,⟨Z3445,(R Z7690 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4785 u12 12) u76 76) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1674 1),(R Z5543 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2589,Z6889,Z2589,Z2589⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R (R Z4790 u12 12) u76 76),Z864,Z864⟩,⟨(R u65 Z1695 65),(R Z5558 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2611 u118 118),Z6894,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z194,Z3939,Z194,Z194⟩,⟨(R Z1049 u53 53),(R (R Z4878 u12 12) u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1925,(R Z5719 u102 102),Z1925,Z1925⟩,⟨(R u120 (R Z2930 u118 118) 120),Z7060,(R u120 (R Z2930 u118 118) 120),(R u120 (R Z2930 u118 118) 120)⟩⟩,⟨⟨(R u71 Z370 71),Z4247,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u120 Z1228 120),(R Z5222 u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u108 Z2175 108),(R Z6534 u28 28),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7285,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z651 u93 93),Z4561,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1427,(R (R Z5420 u93 93) u102 102),Z1427,Z1427⟩,⟨Z2411,Z6794,Z2411,Z2411⟩,⟨Z3452,Z7709,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3741,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z909,(R (R Z4808 u12 12) u76 76),Z909,Z909⟩,⟨Z1738,(R Z5597 u100 100),Z1738,Z1738⟩,⟨Z2649,Z6918,Z2649,Z2649⟩⟩,⟨⟨Z290,(R (R (R Z3996 u12 12) u76 76) u93 93),Z290,Z290⟩,⟨Z1107,Z4942,Z1107,Z1107⟩,⟨(R u7 Z1993 7),Z5777,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),(R Z7128 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4315 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5258 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2221 108),(R Z6670 u119 119),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7357 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R Z702 u80 80),Z4643,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u126 Z1546 126),(R Z5453 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2438,Z6818,Z2438,Z2438⟩,⟨Z3506,(R Z7752 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z958,(R (R Z4833 u12 12) u76 76),Z958,Z958⟩,⟨Z1788,Z5626,Z1788,Z1788⟩,⟨(R u120 Z2693 120),(R Z6972 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4023 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),Z4983,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2055 u56 56),Z5986,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3034 57),(R Z7166 u119 119),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z486,(R Z4387 u93 93),Z486,Z486⟩,⟨Z1355,(R Z5316 u102 102),Z1355,Z1355⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6731,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3353,(R Z7568 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4735 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1589,Z5482,Z1589,Z1589⟩,⟨(R u108 Z2481 108),(R Z6846 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3575,Z7789,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3861,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1011 84),(R (R (R Z4857 u12 12) u76 76) u102 102),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1828,(R Z5673 u100 100),Z1828,Z1828⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7014,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z334,Z4086,Z334,Z334⟩,⟨(R Z1206 u56 56),Z5030,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2117 121),Z6202,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7243,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z544 u76 76),Z4447,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1378,(R Z5364 u102 102),Z1378,Z1378⟩,⟨(R Z2344 u125 125),Z6750,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3413,Z7610,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4770 u12 12) u76 76) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1650,(R (R (R Z5521 u93 93) u100 100) u102 102),Z1650,Z1650⟩,⟨(R u121 Z2547 121),Z6869,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3707,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z887 u20 20),(R (R Z4794 u12 12) u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1703 65),(R Z5567 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,Z6899,Z2620,Z2620⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z3975 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1070 u93 93),(R (R Z4884 u12 12) u76 76),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u54 Z1934 54),(R Z5732 u102 102),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z2946 57),Z7088,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4263,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R Z5229 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2200,(R Z6558 u28 28),Z2200,Z2200⟩,⟨(R (R Z3258 u119 119) u125 125),Z7325,(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩⟩,⟨⟨Z657,Z4583,Z657,Z657⟩,⟨(R u84 Z1438 84),(R Z5425 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2423,Z6799,Z2423,Z2423⟩,⟨Z3469,(R Z7734 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3757,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z928,(R (R (R Z4816 u12 12) u76 76) u93 93),Z928,Z928⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5601 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2661 u119 119),Z6923,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4000 u12 12) u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1114,(R Z4952 u93 93),Z1114,Z1114⟩,⟨(R u71 Z2007 71),Z5801,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7134 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z440,Z4331,Z440,Z440⟩,⟨Z1320,(R Z5266 u102 102),Z1320,Z1320⟩,⟨(R u108 Z2225 108),Z6713,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3318,Z7494,Z3318,Z3318⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4651,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1557,(R Z5457 u102 102),Z1557,Z1557⟩,⟨Z2443,Z6827,Z2443,Z2443⟩,⟨Z3545,(R Z7760 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3824,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z999 84),(R (R (R Z4839 u12 12) u76 76) u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1805,Z5637,Z1805,Z1805⟩,⟨(R u120 (R u84 Z2699 84) 120),(R Z6981 u119 119),(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4027 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R Z5000 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z6010,Z2083,Z2083⟩,⟨(R u121 Z3048 121),Z7181,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4399 u93 93),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1362 u28 28),(R Z5334 u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6736,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3372,(R Z7589 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z4739 u12 12) u76 76) u100 100),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1601 u93 93),Z5498,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2488,Z6851,Z2488,Z2488⟩,⟨Z3591,Z7801,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1015 84),(R (R Z4861 u12 12) u76 76),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1837,(R Z5680 u100 100),Z1837,Z1837⟩,⟨(R (R Z2847 u53 53) u56 56),Z7024,(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z338 7),Z4116,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u120 Z1212 120),Z5045,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2125 121),Z6370,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u108 Z3116 108),(R Z7252 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z615,(R Z4483 u100 100),Z615,Z615⟩,⟨Z1385,(R Z5372 u102 102),Z1385,Z1385⟩,⟨(R u126 Z2377 126),(R Z6754 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3424,Z7625,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4775 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1656 u80 80),(R (R Z5532 u93 93) u102 102),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2560,Z6881,Z2560,Z2560⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3715,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z899,(R (R Z4800 u12 12) u76 76),Z899,Z899⟩,⟨Z1713,(R Z5576 u93 93),Z1713,Z1713⟩,⟨Z2629,(R Z6907 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z3985 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R (R Z4892 u12 12) u76 76),Z1082,Z1082⟩,⟨(R u54 Z1943 54),(R Z5741 u102 102),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u121 Z2951 121),Z7100,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4272 u102 102),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1265 121),Z5237,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2207,Z6618,Z2207,Z2207⟩,⟨(R (R Z3263 u119 119) u125 125),Z7338,(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨Z684,Z4595,Z684,Z684⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5432 u102 102),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2428,Z6807,Z2428,Z2428⟩,⟨Z3475,(R Z7741 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z940 u20 20),(R (R (R Z4825 u12 12) u76 76) u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1765,(R Z5607 u102 102),Z1765,Z1765⟩,⟨(R Z2665 u119 119),Z6927,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4010 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1126 u118 118),Z4965,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2018 71),Z5826,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),Z7145,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4347,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1328,Z5277,Z1328,Z1328⟩,⟨(R u108 Z2269 108),Z6719,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3323,(R Z7522 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z716 7),Z4671,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1568,(R Z5463 u102 102),Z1568,Z1568⟩,⟨Z2449,Z6834,Z2449,Z2449⟩,⟨Z3550,Z7769,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1003 84),(R (R (R Z4844 u12 12) u76 76) u100 100),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1815 u100 100),Z5646,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u84 Z2707 84),(R Z6994 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4043 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R Z5010 u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2093 57),Z6030,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3058 121),Z7212,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4422 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1366 u28 28),Z5344,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2321 u61 61),Z6740,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3380,(R Z7594 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u16 Z773 16),(R (R Z4743 u12 12) u76 76),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨(R Z1605 u93 93),(R (R Z5510 u93 93) u102 102),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2507,Z6858,Z2507,Z2507⟩,⟨Z3609,Z7824,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨(R u84 Z1019 84),(R (R Z4867 u12 12) u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1871,(R Z5696 u100 100),Z1871,Z1871⟩,⟨(R Z2851 u53 53),(R Z7043 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4214,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u84 Z1220 84),Z5200,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6422,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3202 126),Z7265,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z625,(R Z4516 u102 102),Z625,Z625⟩,⟨Z1390,Z5390,Z1390,Z1390⟩,⟨(R u126 Z2390 126),Z6761,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3430,(R Z7645 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4782 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R (R Z5536 u93 93) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z6885,Z2576,Z2576⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z904 84),(R (R Z4804 u12 12) u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1726,(R Z5589 u100 100),Z1726,Z1726⟩,⟨Z2637,Z6911,Z2637,Z2637⟩⟩,⟨⟨Z269,(R (R Z3990 u12 12) u76 76),Z269,Z269⟩,⟨(R u54 Z1092 54),(R Z4926 u102 102),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u7 Z1986 7),Z5761,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),(R Z7118 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4306,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),Z5245,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2216 108),Z6642,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u126 Z3294 126),Z7346,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z696,Z4615,Z696,Z696⟩,⟨(R u126 Z1541 126),Z5437,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2433,Z6813,Z2433,Z2433⟩,⟨Z3500,(R Z7746 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3776,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z947 84),(R (R Z4829 u12 12) u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1771,Z5615,Z1771,Z1771⟩,⟨Z2674,(R Z6961 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4018 u12 12) u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1132 7),(R Z4973 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2041,Z5862,Z2041,Z2041⟩,⟨(R u57 Z3030 57),Z7153,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z476,(R Z4371 u93 93),Z476,Z476⟩,⟨Z1338,Z5292,Z1338,Z1338⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6724,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3339,Z7547,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z723 7),Z4691,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1584,Z5474,Z1584,Z1584⟩,⟨Z2453,(R Z6840 u28 28),Z2453,Z2453⟩,⟨Z3569,Z7777,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1007 84),(R (R (R Z4850 u12 12) u76 76) u102 102),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1821,(R (R Z5657 u100 100) u102 102),Z1821,Z1821⟩,⟨(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),Z7003,(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4048 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,Z5019,Z1182,Z1182⟩,⟨(R u57 Z2100 57),(R Z6130 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3071,Z7224,Z3071,Z3071⟩⟩,⟨⟨Z538,Z4431,Z538,Z538⟩,⟨Z1372,(R Z5353 u100 100),Z1372,Z1372⟩,⟨Z2334,Z6745,Z2334,Z2334⟩,⟨Z3386,Z7603,Z3386,Z3386⟩⟩,⟨⟨(R u16 (R Z780 u12 12) 16),(R (R Z4749 u12 12) u76 76),(R u16 (R Z780 u12 12) 16),(R u16 (R Z780 u12 12) 16)⟩,⟨Z1633,(R Z5514 u93 93),Z1633,Z1633⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6864,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3616,Z7846,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3886,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1023,(R (R Z4871 u12 12) u76 76),Z1023,Z1023⟩,⟨(R u117 Z1909 117),(R Z5715 u102 102),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R (R Z2925 u118 118) u119 119) 120),Z7051,(R u120 (R (R Z2925 u118 118) u119 119) 120),(R u120 (R (R Z2925 u118 118) u119 119) 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4227,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1224 120),(R Z5210 u100 100),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6502,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3209 126),Z7273,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4532 u102 102),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1421,Z5403,Z1421,Z1421⟩,⟨Z2403,Z6771,Z2403,Z2403⟩,⟨Z3446,(R Z7692 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4786 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1675 1),(R Z5544 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2596,Z6890,Z2596,Z2596⟩,Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32757 ok32757)
