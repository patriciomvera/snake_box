import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s26847 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963853888912834584) (lf 90117) (lf 90117)) (node (lf 4228243499) (lf 900819989488533558) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882121) (lf 134703462531080) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195163) (lf 7453151215494289850380) (lf 3195163) (lf 3195163))) (node (node (lf 95118293082253) (lf 12080873524) (lf 95118293082253) (lf 95118293082253)) (node (lf 2039961) (lf 14630764602) (lf 2039961) (lf 2039961)) (node (lf 15504007367) (lf 134700241453078) (lf 15504007367) (lf 15504007367)) (node (lf 3490133) (lf 855765298966937620) (lf 3490133) (lf 3490133))) (node (node (lf 810733705035423890) (lf 7379517379178834346028) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1026930679425286276) (lf 125357748158536) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1076488969238724782) (lf 1130512369530224682) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 1116976279532273688) (lf 891820483057057830) (lf 1116976279532273688) (lf 1116976279532273688))) (node (node (lf 15100747921) (lf 8412535051706494795828) (lf 15100747921) (lf 15100747921)) (node (lf 14966989007) (lf 8855464093750886432854) (lf 14966989007) (lf 14966989007)) (node (lf 2056429) (lf 1103512765488545886) (lf 2056429) (lf 2056429)) (lf 15435874315))) (node (node (node (lf 1204359) (lf 9150449835259330035736) (lf 1204359) (lf 1204359)) (node (lf 11216124826914795126800) (lf 1080983769551077430) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1826911) (lf 1130488178260787212) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 693631314334793740) (lf 3195179) (lf 3195179))) (node (node (lf 647215) (lf 100066028142646) (lf 647215) (lf 647215)) (node (lf 35738356244535) (lf 131949851967546) (lf 35738356244535) (lf 35738356244535)) (node (lf 2040037) (lf 137999044771866) (lf 2040037) (lf 2040037)) (node (lf 3457383) (lf 82469278056470) (lf 3457383) (lf 3457383))) (node (node (lf 118209782161559) (lf 7379562415175108132908) (lf 118209782161559) (lf 118209782161559)) (node (lf 127008023109831) (lf 1080987069293920328) (lf 127008023109831) (lf 127008023109831)) (node (lf 679987) (lf 134704133701680) (lf 679987) (lf 679987)) (node (lf 963864887317676076) (lf 891817184522125360) (lf 963864887317676076) (lf 963864887317676076))) (node (node (lf 55528894341157) (lf 8855301945472603127860) (lf 55528894341157) (lf 55528894341157)) (node (lf 132506252353737) (lf 128657491214442) (lf 132506252353737) (lf 132506252353737)) (node (lf 17249018049) (lf 855766396733407240) (lf 17249018049) (lf 17249018049)) (lf 125359359058020))) (node (node (node (lf 2483134469) (lf 10201579544) (lf 2483134469) (lf 2483134469)) (node (lf 819754100241744018) (lf 1080963974583681078) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 17248821471) (lf 1130525561656688652) (lf 17248821471) (lf 17248821471)) (node (lf 3424567) (lf 7453376395475658784780) (lf 3424567) (lf 3424567))) (node (node (lf 5435957257) (lf 1080969474155085888) (lf 5435957257) (lf 5435957257)) (node (lf 21475369022) (lf 8412679173491640680512) (lf 21475369022) (lf 21475369022)) (node (lf 9224444023324234498250) (lf 134703730999332) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3252619) (lf 765696604954247194) (lf 3252619) (lf 3252619))) (node (node (lf 10268893333) (lf 126455380754476) (lf 10268893333) (lf 10268893333)) (node (lf 48933703852041) (lf 1835226) (lf 48933703852041) (lf 48933703852041)) (node (lf 1728691) (lf 1103503967247908926) (lf 1728691) (lf 1728691)) (node (lf 1035927978913873974) (lf 130849266401328) (lf 1035927978913873974) (lf 1035927978913873974))) (node (node (lf 90067113590792198824411146) (lf 8855464075059188760628) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569875) (lf 8855491123045232099428) (lf 14698569875) (lf 14698569875)) (node (lf 3416479) (lf 111055640854536) (lf 3416479) (lf 3416479)) (lf 864776900563173400))) (node (node (node (lf 9739988966106397196292) (lf 9150611964845915668504) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282388631) (lf 109959619084346) (lf 12282388631) (lf 12282388631)) (node (lf 1876069) (lf 1103496267847827476) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 7453178241490100633620) (lf 3162439) (lf 3162439))) (node (node (lf 12013707411) (lf 136354072854648) (lf 12013707411) (lf 12013707411)) (node (lf 13624729795) (lf 8634103152771341254720) (lf 13624729795) (lf 13624729795)) (node (lf 69826572574799) (lf 138001863180326) (lf 69826572574799) (lf 69826572574799)) (node (lf 3539327) (lf 104459510726692) (lf 3539327) (lf 3539327))) (node (node (lf 12684861595) (lf 9150611975841031946284) (lf 12684861595) (lf 12684861595)) (node (lf 1053962173398212746) (lf 15301853284) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16712130775) (lf 1103503967784779846) (lf 16712130775) (lf 16712130775)) (node (lf 13422878792) (lf 936856480538820676) (lf 13422878792) (lf 13422878792))) (node (node (lf 1351106279510458380) (lf 1116992771199549494) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 103367511432038939215151174) (lf 137998104625160) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326221) (lf 999907975236206600) (lf 3326221) (lf 3326221)) (lf 9150359763266782461976)))) (node (node (node (node (lf 155659) (lf 1080947480969297944) (lf 155659) (lf 155659)) (node (lf 7449600047) (lf 125356540198966) (lf 7449600047) (lf 7449600047)) (node (lf 5973286937) (lf 134704133701640) (lf 5973286937) (lf 5973286937)) (node (lf 3326235) (lf 8781316788803793485836) (lf 3326235) (lf 3326235))) (node (node (lf 774698310208405636) (lf 1035926880811532340) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 32439015923739) (lf 15033417786) (lf 32439015923739) (lf 32439015923739)) (node (lf 135805726941383) (lf 1130534358420930582) (lf 135805726941383) (lf 135805726941383)) (node (lf 3318163) (lf 891794095985967124) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 9150404810258172526636) (lf 1237015) (lf 1237015)) (node (lf 56629748359235) (lf 136352864600136) (lf 56629748359235) (lf 56629748359235)) (node (lf 202317723713584) (lf 1103503965905731626) (lf 202317723713584) (lf 202317723713584)) (node (lf 100066028216374) (lf 999907975236206630) (lf 100066028216374) (lf 100066028216374))) (node (node (lf 123158188458128) (lf 900818886352912436) (lf 123158188458128) (lf 123158188458128)) (node (lf 16040714443) (lf 8855491115348650704982) (lf 16040714443) (lf 16040714443)) (node (lf 2105533) (lf 76971719622664) (lf 2105533) (lf 2105533)) (lf 1106046))) (node (node (node (lf 1335435) (lf 1008916277894905880) (lf 1335435) (lf 1335435)) (node (lf 1466419) (lf 1080987068085960758) (lf 1466419) (lf 1466419)) (node (lf 12913288357382309134366) (lf 137998104838156) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3457325) (lf 909804095509151756) (lf 3457325) (lf 3457325))) (node (node (lf 1695889) (lf 14631010362) (lf 1695889) (lf 1695889)) (node (lf 69823350956063) (lf 1008916280579260480) (lf 69823350956063) (lf 69823350956063)) (node (lf 2040009) (lf 16441983012) (lf 2040009) (lf 2040009)) (node (lf 3244399) (lf 882787996242837526) (lf 3244399) (lf 3244399))) (node (node (lf 7896026202252887867526) (lf 8633941012189639344172) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8486466157489772093574) (lf 8855473093253559795784) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2007267) (lf 134705073340464) (lf 2007267) (lf 2007267)) (node (lf 12080701492) (lf 891820483057057840) (lf 12080701492) (lf 12080701492))) (node (node (lf 10773348923200854310916) (lf 900818889976905780) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1008921229322158224) (lf 1053967672163516516) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1157561459784024256) (lf 82469277843464) (lf 1157561459784024256) (lf 1157561459784024256)) (lf 1053968765702455398))) (node (node (node (lf 10000375941) (lf 8634040080386325397528) (lf 10000375941) (lf 10000375941)) (node (lf 169328347856916) (lf 963875879145439290) (lf 169328347856916) (lf 169328347856916)) (node (lf 6913040483) (lf 1130488178797658132) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 909804096448970764) (lf 3440955) (lf 3440955))) (node (node (lf 1712273) (lf 1117002669220626504) (lf 1712273) (lf 1712273)) (node (lf 1581245) (lf 9150548936441364922432) (lf 1581245) (lf 1581245)) (node (lf 9224444022773874507946) (lf 16442392612) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3449251) (lf 855768597501820954) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 963864886713696300) (lf 1269787) (lf 1269787)) (node (lf 13490512069) (lf 16107913328) (lf 13490512069) (lf 13490512069)) (node (lf 2007221) (lf 1103496271069052996) (lf 2007221) (lf 2007221)) (node (lf 475147) (lf 8781532989073698357310) (lf 475147) (lf 475147))) (node (node (lf 129204361732267) (lf 9150666023434607001652) (lf 129204361732267) (lf 129204361732267)) (node (lf 679957) (lf 1080989263351119972) (lf 679957) (lf 679957)) (node (lf 3547567) (lf 909831583300042760) (lf 3547567) (lf 3547567)) (lf 1116978479696379928))) (node (node (node (lf 9740205143287027277830) (lf 1035911485635477528) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1499317) (lf 15301640250) (lf 1499317) (lf 1499317)) (node (lf 15906676933) (lf 1130534358286712852) (lf 15906676933) (lf 15906676933)) (node (lf 3293511) (lf 891794094777729044) (lf 3293511) (lf 3293511))) (node (node (lf 14161207443) (lf 136354475507832) (lf 14161207443) (lf 14161207443)) (node (lf 15235375299) (lf 8634112159970596012096) (lf 15235375299) (lf 15235375299)) (node (lf 69826438324303) (lf 134704133701670) (lf 69826438324303) (lf 69826438324303)) (node (lf 85772108652568) (lf 108857557303332) (lf 85772108652568) (lf 85772108652568))) (node (node (lf 12684861581) (lf 9150620983040286703660) (lf 12684861581) (lf 12684861581)) (node (lf 5436465227) (lf 15436071014) (lf 5436465227) (lf 5436465227)) (node (lf 16577650871) (lf 1130517869235929162) (lf 16577650871) (lf 16577650871)) (node (lf 1035937874518523976) (lf 8191291226307494019142) (lf 1035937874518523976) (lf 1035937874518523976))) (node (node (lf 103365704237196) (lf 7896071254737473241142) (lf 103365704237196) (lf 103365704237196)) (node (lf 122609976533143) (lf 137999044263944) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260687) (lf 999913472794427400) (lf 3260687) (lf 3260687)) (lf 7896017195049270280216)))) (node (node (node (node (lf 548883) (lf 105563317338136) (lf 548883) (lf 548883)) (node (lf 130854635823274) (lf 136351656640566) (lf 130854635823274) (lf 130854635823274)) (node (lf 122610245066907) (lf 134705073340424) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309861) (lf 7453160222693544607756) (lf 3309861) (lf 3309861))) (node (node (lf 385041) (lf 900819991501799478) (lf 385041) (lf 385041)) (node (lf 1414162721943142426) (lf 125352782102586) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504023753) (lf 137999044362266) (lf 15504023753) (lf 15504023753)) (node (lf 3391845) (lf 7453178242589612261398) (lf 3391845) (lf 3391845))) (node (node (lf 47830836387863) (lf 11543199788) (lf 47830836387863) (lf 47830836387863)) (node (lf 56630687948871) (lf 8855401035659521736776) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175194321) (lf 134702925594672) (lf 16175194321) (lf 16175194321)) (node (lf 125354795655268) (lf 909820588183650346) (lf 125354795655268) (lf 125354795655268))) (node (node (lf 3422855203) (lf 98964502691892) (lf 3422855203) (lf 3422855203)) (node (lf 8781650092566125297862) (lf 128657894621290) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153058959936815292) (lf 855765297221763080) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 1035945568885194763))) (node (node (node (lf 1597603) (lf 900803496814116888) (lf 1597603) (lf 1597603)) (node (lf 3959873587) (lf 1026920779055136822) (lf 3959873587) (lf 3959873587)) (node (lf 123710025162959) (lf 1103486371706159116) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309873) (lf 7453250294686092181516) (lf 3309873) (lf 3309873))) (node (node (lf 1695879) (lf 131951865233466) (lf 1695879) (lf 1695879)) (node (lf 96111964126363120197550110) (lf 14631305280) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 58830516477995) (lf 16442064932) (lf 58830516477995) (lf 58830516477995)) (node (lf 3375473) (lf 7674755344256643710998) (lf 3375473) (lf 3375473))) (node (node (lf 13745439023113) (lf 109962706092076) (lf 13745439023113) (lf 13745439023113)) (node (lf 48933166964805) (lf 1053952272424058952) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023651) (lf 1103489673596534846) (lf 2023651) (lf 2023651)) (node (lf 864791188308672519) (lf 936857579513495600) (lf 864791188308672519) (lf 864791188308672519))) (node (node (lf 10846928735012479320070) (lf 128654940913716) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1080987069898621072) (lf 126458870612070) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3219847) (lf 111055640756232) (lf 3219847) (lf 3219847)) (lf 126452897923174))) (node (node (node (lf 1105927) (lf 119856969007128) (lf 1105927) (lf 1105927)) (node (lf 1098981675319574676) (lf 1035933474257109050) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 7181492323) (lf 1130496974890811412) (lf 7181492323) (lf 7181492323)) (node (lf 3277119) (lf 1071933684510818316) (lf 3277119) (lf 3277119))) (node (node (lf 5570207763) (lf 15302099044) (lf 5570207763) (lf 5570207763)) (node (lf 5033730115) (lf 1080983770222166080) (lf 5033730115) (lf 5033730115)) (node (lf 16175177957) (lf 138004682096676) (lf 16175177957) (lf 16175177957)) (node (lf 3187075) (lf 909811793030365210) (lf 3187075) (lf 3187075))) (node (node (lf 10404224882845061103626) (lf 1080983768879988780) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1663051) (lf 15436873830) (lf 1663051) (lf 1663051)) (node (lf 8121147447) (lf 1130525565414785092) (lf 8121147447) (lf 8121147447)) (node (lf 128651921014842) (lf 8781541996272953114686) (lf 128651921014842) (lf 128651921014842))) (node (node (lf 1053937981860438154) (lf 12214288438) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 565269) (lf 9150666050922397696102) (lf 565269) (lf 565269)) (node (lf 3227913) (lf 1071961172301299720) (lf 3227913) (lf 3227913)) (lf 7379472332187444281368))) (node (node (node (lf 614411) (lf 9150666008041444212760) (lf 614411) (lf 614411)) (node (lf 1499289) (lf 16643981370) (lf 1499289) (lf 1499289)) (node (lf 61029808365607) (lf 1130496975025029142) (lf 61029808365607) (lf 61029808365607)) (node (lf 3195211) (lf 909808493555662868) (lf 3195211) (lf 3195211))) (node (node (lf 1220629) (lf 131951865348208) (lf 1220629) (lf 1220629)) (node (lf 6778560579) (lf 8855491103254022799424) (lf 6778560579) (lf 6778560579)) (node (lf 110621361574202983892762670) (lf 134705073340454) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 900803497418096664) (lf 909820588183601190) (lf 900803497418096664) (lf 900803497418096664))) (node (node (lf 6375596059) (lf 1053936879261270060) (lf 6375596059) (lf 6375596059)) (node (lf 5302214727) (lf 16107159664) (lf 5302214727) (lf 5302214727)) (node (lf 25233924214) (lf 1130534361910591562) (lf 25233924214) (lf 25233924214)) (node (lf 109960223506504) (lf 999913472794493008) (lf 109960223506504) (lf 109960223506504))) (node (node (lf 1062952877763674252) (lf 8486367065097252634678) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 999917328870719638) (lf 16844636168) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3162391) (lf 5682263784414951669772) (lf 3162391) (lf 3162391)) (lf 100065759117336)))) (node (node (node (node (lf 1138821) (lf 8412580072309605793816) (lf 1138821) (lf 1138821)) (node (lf 62125695672337) (lf 8855401025763917086774) (lf 62125695672337) (lf 62125695672337)) (node (lf 1126021967331868826) (lf 1103463281961631756) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3260711) (lf 6272586616372495335436) (lf 3260711) (lf 3260711))) (node (node (lf 647179) (lf 1026920781068402742) (lf 647179) (lf 647179)) (node (lf 12685058205) (lf 126452293746746) (lf 12685058205) (lf 12685058205)) (node (lf 1974503) (lf 1130511268944838682) (lf 1974503) (lf 1974503)) (node (lf 3539301) (lf 82469277974550) (lf 3539301) (lf 3539301))) (node (node (lf 84023517438318590189256710) (lf 1053936877918699564) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 98531217821735768226848774) (lf 1117012567778066504) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 974947) (lf 134703462531120) (lf 974947) (lf 974947)) (node (lf 136349911933048) (lf 882798991359115306) (lf 136349911933048) (lf 136349911933048))) (node (node (lf 3422904355) (lf 981890283963154484) (lf 3422904355) (lf 3422904355)) (node (lf 12396716465226540187664) (lf 1080990369036763238) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1720444884563509310) (lf 936830091722391560) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 117656200593419))) (node (node (node (lf 1409359877) (lf 126454038577176) (lf 1409359877) (lf 1409359877)) (node (lf 12148170915) (lf 8855491097756464660534) (lf 12148170915) (lf 12148170915)) (node (lf 123160269340878) (lf 1130514566540247052) (lf 123160269340878) (lf 123160269340878)) (node (lf 3473717) (lf 936825693676109836) (lf 3473717) (lf 3473717))) (node (node (lf 1140957193) (lf 119859653607488) (lf 1140957193) (lf 1140957193)) (node (lf 105565935550638) (lf 128655746220096) (lf 105565935550638) (lf 105565935550638)) (node (lf 1630361895557480490) (lf 134703328296996) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3482023) (lf 909811792090529818) (lf 3482023) (lf 3482023))) (node (node (lf 1261056275853262868) (lf 8855337969871575646252) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 48933166964745) (lf 126458199326806) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056403) (lf 1130514569895690302) (lf 2056403) (lf 2056403)) (node (lf 12214919222) (lf 111056580591664) (lf 12214919222) (lf 12214919222))) (node (node (lf 88859811120685952352403462) (lf 1008923976355463220) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698602707) (lf 1117024664016584816) (lf 14698602707) (lf 14698602707)) (node (lf 3293443) (lf 5905891336) (lf 3293443) (lf 3293443)) (lf 128652189614186))) (node (node (node (lf 581639) (lf 123155503890456) (lf 581639) (lf 581639)) (node (lf 65424633159703) (lf 105561572507706) (lf 65424633159703) (lf 65424633159703)) (node (lf 15369789603) (lf 1130507970007253012) (lf 15369789603) (lf 15369789603)) (node (lf 3440961) (lf 7010438369321756573716) (lf 3440961) (lf 3440961))) (node (node (lf 3422773267) (lf 16644276344) (lf 3422773267) (lf 3422773267)) (node (lf 13356277955) (lf 1053965470992777280) (lf 13356277955) (lf 13356277955)) (node (lf 1957999) (lf 16844718118) (lf 1957999) (lf 1957999)) (node (lf 3383707) (lf 93464394285092) (lf 3383707) (lf 3383707))) (node (node (lf 981870491076804746) (lf 1117015864433901612) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 129207314800843) (lf 1835134) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986798679) (lf 1130514570432561222) (lf 7986798679) (lf 7986798679)) (node (lf 1053947873035026443) (lf 1071961172301512766) (lf 1053947873035026443) (lf 1053947873035026443))) (node (node (lf 26941055131685) (lf 1026920777309962294) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232775720983) (lf 1080992561886003306) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178765) (lf 107758045659144) (lf 3178765) (lf 3178765)) (lf 1008900884731887640))) (node (node (node (lf 1663115) (lf 11544002604) (lf 1663115) (lf 1663115)) (node (lf 1482905) (lf 15034171450) (lf 1482905) (lf 1482905)) (node (lf 65427854647335) (lf 1103490770423824406) (lf 65427854647335) (lf 65427854647335)) (node (lf 3244369) (lf 909808493555744788) (lf 3244369) (lf 3244369))) (node (node (lf 99516339658901) (lf 8633886968994110799916) (lf 99516339658901) (lf 99516339658901)) (node (lf 125907571875973) (lf 1080969472141819968) (lf 125907571875973) (lf 125907571875973)) (node (lf 1080995317913796782) (lf 138000118186026) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 1026904284635267083) (lf 882809985133166630) (lf 1026904284635267083) (lf 1026904284635267083))) (node (node (lf 12953297049) (lf 819754092120686644) (lf 12953297049) (lf 12953297049)) (node (lf 7449731143) (lf 1053965472469172310) (lf 7449731143) (lf 7449731143)) (node (lf 2105593) (lf 134705073340504) (lf 2105593) (lf 2105593)) (lf 1835015)) (node (node (lf 3288719399) (lf 864791192469504054) (lf 3288719399) (lf 3288719399)) (node (lf 9076798001593970114710) (lf 16844718088) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293463) (lf 666609713886167052) (lf 3293463) (lf 3293463)) (lf 9150404799263056248856))))) (node (node (node (node (node (lf 155653) (lf 119856968450072) (lf 155653) (lf 155653)) (node (lf 7449468971) (lf 117659958689846) (lf 7449468971) (lf 7449468971)) (node (lf 48934106505241) (lf 138001997414408) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244315) (lf 7674512144379207122956) (lf 3244315) (lf 3244315))) (node (node (lf 95118293049477) (lf 119858848301108) (lf 95118293049477) (lf 95118293049477)) (node (lf 1116998272919437464) (lf 125359358771258) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 16040911047) (lf 137998776336406) (lf 16040911047) (lf 16040911047)) (node (lf 3359063) (lf 7305793440084505690132) (lf 3359063) (lf 3359063))) (node (node (lf 810731505810817156) (lf 100067101294636) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 125357547602052) (lf 126457259802696) (lf 125357547602052) (lf 125357547602052)) (node (lf 1974385) (lf 1130514568553513002) (lf 1974385) (lf 1974385)) (node (lf 83571944439832) (lf 107758045659174) (lf 83571944439832) (lf 83571944439832))) (node (node (lf 15101075609) (lf 8633895980591412068404) (lf 15101075609) (lf 15101075609)) (node (lf 16040730831) (lf 8634112172065223917654) (lf 16040730831) (lf 16040730831)) (node (lf 2056381) (lf 1130534363252768862) (lf 2056381) (lf 2056381)) (lf 16107233392))) (node (node (node (lf 1335431) (lf 864774699795087384) (lf 1335431) (lf 1335431)) (node (lf 91882494649641645491191824) (lf 119858982273078) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 69825364418591) (lf 134699569938444) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244331) (lf 8781343810401557757964) (lf 3244331) (lf 3244331))) (node (node (lf 81605370723245044590002182) (lf 105563585773626) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35738356244511) (lf 136347898544186) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876169) (lf 1103503964831989786) (lf 1876169) (lf 1876169)) (node (lf 3391851) (lf 7453340372176197894166) (lf 3391851) (lf 3391851))) (node (node (lf 118209782145171) (lf 105564659515436) (lf 118209782145171) (lf 118209782145171)) (node (lf 7896134315035445444742) (lf 1117015866312949832) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1666396739890462770) (lf 138002668585008) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1035922481355735084) (lf 909831583300042800) (lf 1035922481355735084) (lf 1035922481355735084))) (node (node (lf 55528894275589) (lf 864790092957876276) (lf 55528894275589) (lf 55528894275589)) (node (lf 123709085524113) (lf 1117024663613931632) (lf 123709085524113) (lf 123709085524113)) (node (lf 17248952545) (lf 882787994900283400) (lf 17248952545) (lf 17248952545)) (lf 126458870685798))) (node (node (node (lf 4630618117) (lf 1008923974476415000) (lf 4630618117) (lf 4630618117)) (node (lf 1482805) (lf 1116992771602710582) (lf 1482805) (lf 1482805)) (node (lf 17248821457) (lf 1130534357749841932) (lf 17248821457) (lf 17248821457)) (node (lf 3522871) (lf 891789697939456012) (lf 3522871) (lf 3522871))) (node (node (lf 5436219409) (lf 1116998271174115392) (lf 5436219409) (lf 5436219409)) (node (lf 175926223028272) (lf 8486466149786613104704) (lf 175926223028272) (lf 175926223028272)) (node (lf 9224444023324234498218) (lf 138002265882660) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3375481) (lf 909811792090628122) (lf 3375481) (lf 3375481))) (node (node (lf 10268893333) (lf 128654404042796) (lf 10268893333) (lf 10268893333)) (node (lf 12101460473106039095364) (lf 15302606948) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 9224480056518695862450) (lf 1130525565012131902) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1053942375476805643) (lf 7305793463174249873470) (lf 1053942375476805643) (lf 1053942375476805643))) (node (node (lf 90068884478223274941366282) (lf 1026919679543509044) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 729171) (lf 9150639028225121796196) (lf 729171) (lf 729171)) (node (lf 3449251) (lf 5905973256) (lf 3449251) (lf 3449251)) (lf 119857237655576))) (node (node (node (lf 79791760533807327459983364) (lf 1026904286380720152) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819292311) (lf 14362001466) (lf 12819292311) (lf 12819292311)) (node (lf 195719848542276) (lf 1130517865612050452) (lf 195719848542276) (lf 195719848542276)) (node (lf 3211591) (lf 693635712381304852) (lf 3211591) (lf 3211591))) (node (node (lf 14161191059) (lf 14631010430) (lf 14161191059) (lf 14161191059)) (node (lf 14161600707) (lf 8855464081656258527296) (lf 14161600707) (lf 14161600707)) (node (lf 69826438324327) (lf 134703462531110) (lf 69826438324327) (lf 69826438324327)) (node (lf 109960223064075) (lf 1071961172301299748) (lf 109960223064075) (lf 109960223064075))) (node (node (lf 86322065875085) (lf 1026915281496997932) (lf 86322065875085) (lf 86322065875085)) (node (lf 1053962173196812426) (lf 128658296356966) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712130743) (lf 1130525565549002822) (lf 16712130743) (lf 16712130743)) (node (lf 963880280480464968) (lf 999906875724726340) (lf 963880280480464968) (lf 963880280480464968))) (node (node (lf 1351104630041640972) (lf 100064014319670) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 103367511405016791359471638) (lf 134700106678280) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162383) (lf 936859778536783880) (lf 3162383) (lf 3162383)) (lf 774702707247513624)))) (node (node (node (node (lf 286731) (lf 1116976278525132824) (lf 286731) (lf 286731)) (node (lf 12819226795) (lf 126456051843126) (lf 12819226795) (lf 12819226795)) (node (lf 8120901657) (lf 138002668584968) (lf 8120901657) (lf 8120901657)) (node (lf 3178789) (lf 675616912469835788) (lf 3178789) (lf 3178789))) (node (node (lf 774704907479523466) (lf 1116991674104348724) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1414164371814629418) (lf 1035953265466703930) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1108016365720846534) (lf 134700509462554) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342687) (lf 909808494495481876) (lf 3342687) (lf 3342687))) (node (node (lf 30238247673875) (lf 819749698637578284) (lf 30238247673875) (lf 30238247673875)) (node (lf 56630687899719) (lf 13422805064) (lf 56630687899719) (lf 56630687899719)) (node (lf 202317723467824) (lf 1130525563669954602) (lf 202317723467824) (lf 202317723467824)) (node (lf 10469457931) (lf 111056580591654) (lf 10469457931) (lf 10469457931))) (node (node (lf 1335331) (lf 12080070708) (lf 1335331) (lf 1335331)) (node (lf 14966972615) (lf 9150639020528540401750) (lf 14966972615) (lf 14966972615)) (node (lf 2007277) (lf 675621309442588680) (lf 2007277) (lf 2007277)) (lf 123159664713814))) (node (node (node (lf 1597579) (lf 8633977029991542095896) (lf 1597579) (lf 1597579)) (node (lf 3691421747) (lf 8486529194683838267446) (lf 3691421747) (lf 3691421747)) (node (lf 12913288357382309134366) (lf 1130496974353940492) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3178801) (lf 76971719835660) (lf 3178801) (lf 3178801))) (node (node (lf 1433739) (lf 15033663546) (lf 1433739) (lf 1433739)) (node (lf 34638576148511) (lf 8855337980866691924032) (lf 34638576148511) (lf 34638576148511)) (node (lf 1117024664420122824) (lf 16844636196) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3285391) (lf 7674737329858134196246) (lf 3285391) (lf 3285391))) (node (node (lf 963870386017198214) (lf 8855301941074556616748) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8486466157489704943750) (lf 1035937873914544200) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2007251) (lf 138003608223792) (lf 2007251) (lf 2007251)) (node (lf 12080021515) (lf 909834881834975280) (lf 12080021515) (lf 12080021515))) (node (node (lf 10773348927599370608644) (lf 117659824472116) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1080978823360086160) (lf 125359358984292) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3162371) (lf 999881586956746760) (lf 3162371) (lf 3162371)) (lf 1053968763756265483))) (node (node (node (lf 13221601413) (lf 8855401009271242670104) (lf 13221601413) (lf 13221601413)) (node (lf 169328347742228) (lf 119859652853818) (lf 169328347742228) (lf 169328347742228)) (node (lf 7181475939) (lf 134700106809364) (lf 7181475939) (lf 7181475939)) (node (lf 3473723) (lf 8191264172823892541452) (lf 3473723) (lf 3473723))) (node (node (lf 1204243) (lf 109961632792648) (lf 1204243) (lf 1204243)) (node (lf 2105537) (lf 963875881829974080) (lf 2105537) (lf 2105537)) (node (lf 16175177963) (lf 134705073340452) (lf 16175177963) (lf 16175177963)) (node (lf 3473785) (lf 7305793443383040573466) (lf 3473785) (lf 3473785))) (node (node (lf 10404224882845061103626) (lf 123159933452332) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 14027399367) (lf 16644784248) (lf 14027399367) (lf 14027399367)) (node (lf 8523817079) (lf 134703328460868) (lf 8523817079) (lf 8523817079)) (node (lf 117653516009483) (lf 7674737351848366751806) (lf 117653516009483) (lf 117653516009483))) (node (node (lf 129204227498147) (lf 1080962875072053300) (lf 129204227498147) (lf 129204227498147)) (node (lf 729157) (lf 1117018060370149476) (lf 729157) (lf 729157)) (node (lf 3383707) (lf 936853181466918920) (lf 3383707) (lf 3383707)) (lf 85772108546072))) (node (node (node (lf 106507) (lf 8855491081263790243864) (lf 106507) (lf 106507)) (node (lf 12282405017) (lf 15435874362) (lf 12282405017) (lf 12282405017)) (node (lf 1099008066820260036) (lf 1130488178931875862) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3342663) (lf 909808493555646484) (lf 3342663) (lf 3342663))) (node (node (lf 12013756563) (lf 125354795581540) (lf 12013756563) (lf 12013756563)) (node (lf 8338874188302428700867) (lf 8855473088855513284672) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69826438291535) (lf 138002668584998) (lf 69826438291535) (lf 69826438291535)) (node (lf 774702701744422923) (lf 111056580591652) (lf 774702701744422923) (lf 774702701744422923))) (node (node (lf 846763051944411276) (lf 1035922480751755308) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5436465223) (lf 131957099724906) (lf 5436465223) (lf 5436465223)) (node (lf 1117028512710705334) (lf 138002265997386) (lf 1117028512710705334) (lf 1117028512710705334)) (node (lf 1053952273028038728) (lf 999907975236354118) (lf 1053952273028038728) (lf 1053952273028038728))) (node (node (lf 129754989961386) (lf 981890284097372214) (lf 129754989961386) (lf 129754989961386)) (node (lf 135804653068439) (lf 16441966600) (lf 135804653068439) (lf 135804653068439)) (node (lf 3293455) (lf 122052099637256) (lf 3293455) (lf 3293455)) (lf 8486313005409049673752)))) (node (node (node (node (lf 548899) (lf 7896071238244798824472) (lf 548899) (lf 548899)) (node (lf 62126769446959) (lf 12214845494) (lf 62126769446959) (lf 62126769446959)) (node (lf 122610245001371) (lf 138003608223752) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162407) (lf 675616915825278988) (lf 3162407) (lf 3162407))) (node (node (lf 647185) (lf 12215091254) (lf 647185) (lf 647185)) (node (lf 12953559213) (lf 1053968763756265530) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 1130496975293464602) (lf 1892581) (lf 1892581)) (node (lf 3424613) (lf 693636811892932630) (lf 3424613) (lf 3424613))) (node (node (lf 47832447000599) (lf 119858310627372) (lf 47832447000599) (lf 47832447000599)) (node (lf 98530627489893313900199942) (lf 9150548940839411433544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175177937) (lf 138001460478000) (lf 16175177937) (lf 16175177937)) (node (lf 126454307283046) (lf 93464394334250) (lf 126454307283046) (lf 126454307283046))) (node (node (lf 2886000675) (lf 7379562419573154644020) (lf 2886000675) (lf 2886000675)) (node (lf 1712209) (lf 1053967671760863332) (lf 1712209) (lf 1712209)) (node (lf 69826438225983) (lf 882786895388639240) (lf 69826438225983) (lf 69826438225983)) (lf 1053959967663112203))) (node (node (node (lf 7158066364012550996100) (lf 117657945423896) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3691405347) (lf 8855473083357955145782) (lf 3691405347) (lf 3691405347)) (node (lf 122610245099727) (lf 1130507969470382092) (lf 122610245099727) (lf 122610245099727)) (node (lf 3375413) (lf 765688908372852748) (lf 3375413) (lf 3375413))) (node (node (lf 1695919) (lf 10470015034) (lf 1695919) (lf 1695919)) (node (lf 105565935550638) (lf 15033958464) (lf 105565935550638) (lf 105565935550638)) (node (lf 1630363545429098570) (lf 16844718116) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3408241) (lf 909809594007109654) (lf 3408241) (lf 3408241))) (node (node (lf 48929945346069) (lf 7896107278036934131756) (lf 48929945346069) (lf 48929945346069)) (node (lf 40136939708425) (lf 1080973870188331080) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023635) (lf 1130511271360757822) (lf 2023635) (lf 2023635)) (node (lf 864791188308672523) (lf 108857557303344) (lf 864791188308672523) (lf 864791188308672523))) (node (node (lf 10847144907794593103878) (lf 131953475846196) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728595) (lf 1080992568462671978) (lf 1728595) (lf 1728595)) (node (lf 3227907) (lf 5905874952) (lf 3227907) (lf 3227907)) (lf 126452293746699))) (node (node (node (lf 73735) (lf 1053965468308422680) (lf 73735) (lf 73735)) (node (lf 1499191) (lf 1053947873035026490) (lf 1499191) (lf 1499191)) (node (lf 6913024067) (lf 134700106907668) (lf 6913024067) (lf 6913024067)) (node (lf 3350935) (lf 8781650055176219508748) (lf 3350935) (lf 3350935))) (node (node (lf 1812127763) (lf 15436316774) (lf 1812127763) (lf 1812127763)) (node (lf 5570601027) (lf 1117012567241195584) (lf 5570601027) (lf 5570601027)) (node (lf 16175177901) (lf 134701583253542) (lf 16175177901) (lf 16175177901)) (node (lf 3219847) (lf 8191264180520473935898) (lf 3219847) (lf 3219847))) (node (node (lf 120407060603027) (lf 1117012565899018284) (lf 120407060603027) (lf 120407060603027)) (node (lf 1486230763019452426) (lf 15705309290) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 8523800679) (lf 1103512763743715396) (lf 8523800679) (lf 8523800679)) (node (lf 8456192011) (lf 909831584239665214) (lf 8456192011) (lf 8456192011))) (node (node (lf 1053936882281627786) (lf 963870381587251254) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1531272257321074708) (lf 1080990362862747750) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3260681) (lf 891820483057057800) (lf 3260681) (lf 3260681)) (lf 94568200896536))) (node (node (node (lf 1155211) (lf 1080947481909264408) (lf 1155211) (lf 1155211)) (node (lf 2039991) (lf 1032250) (lf 2039991) (lf 2039991)) (node (lf 56631493189671) (lf 137998776008726) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244363) (lf 81369766346772) (lf 3244363) (lf 3244363))) (node (node (lf 3556974613) (lf 7084360466799689891884) (lf 3556974613) (lf 3556974613)) (node (lf 6778593349) (lf 9150639008433912496192) (lf 6778593349) (lf 6778593349)) (node (lf 132507192090855) (lf 138003608223782) (lf 132507192090855) (lf 132507192090855)) (node (lf 10200743943) (lf 104457765781542) (lf 10200743943) (lf 10200743943))) (node (node (lf 4228112407) (lf 9150666019036560490540) (lf 4228112407) (lf 4228112407)) (node (lf 6375989323) (lf 16644030584) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161176) (lf 134704133767248) (lf 206716307161176) (lf 206716307161176)) (node (lf 14362402902) (lf 1071971067906162768) (lf 14362402902) (lf 14362402902))) (node (node (lf 129754989961356) (lf 8633941017687197483062) (lf 129754989961356) (lf 129754989961356)) (node (lf 1108007568553951382) (lf 134701583253512) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211543) (lf 666609713080860684) (lf 3211543) (lf 3211543)) (lf 7896026202248525037592)))) (node (node (node (node (lf 1204357) (lf 8486367048604578218008) (lf 1204357) (lf 1204357)) (node (lf 62126769446929) (lf 963870384271835190) (lf 62126769446929) (lf 62126769446929)) (node (lf 1126021967331803290) (lf 1130484879725854732) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3309863) (lf 7231817308207136849932) (lf 3309863) (lf 3309863))) (node (node (lf 253959) (lf 1053942378832674870) (lf 253959) (lf 253959)) (node (lf 12684992669) (lf 1080992560946430010) (lf 12684992669) (lf 12684992669)) (node (lf 2040039) (lf 1130512368456482842) (lf 2040039) (lf 2040039)) (node (lf 3359079) (lf 7453250300183650320406) (lf 3359079) (lf 3359079))) (node (node (lf 84023517546404981246148614) (lf 1080958476085575724) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 98531217821735768159698950) (lf 119860190232648) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974899) (lf 138001997414448) (lf 974899) (lf 974899)) (node (lf 136349911965816) (lf 909820589123387434) (lf 136349911965816) (lf 136349911965816))) (node (node (lf 12013887651) (lf 1008911881727377460) (lf 12013887651) (lf 12013887651)) (node (lf 12396716465226540187664) (lf 126458467958886) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1720444884026638398) (lf 81369766199304) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 128657491050503))) (node (node (node (lf 2483101701) (lf 128653061865496) (lf 2483101701) (lf 2483101701)) (node (lf 12148170899) (lf 9150639002936354357302) (lf 12148170899) (lf 12148170899)) (node (lf 122610177982670) (lf 1103496267310956556) (lf 122610177982670) (lf 122610177982670)) (node (lf 3522869) (lf 76971719917580) (lf 3522869) (lf 3522869))) (node (node (lf 3288473613) (lf 123158188490816) (lf 3288473613) (lf 3288473613)) (node (lf 12819284142) (lf 131954281152576) (lf 12819284142) (lf 12819284142)) (node (lf 131407411962059) (lf 138001863180324) (lf 131407411962059) (lf 131407411962059)) (node (lf 3539313) (lf 909811792090546202) (lf 3539313) (lf 3539313))) (node (node (lf 10330573011789929414664) (lf 900814491930394668) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 48933703852101) (lf 128657222615126) (lf 48933703852101) (lf 48933703852101)) (node (lf 2056371) (lf 1130517868430622782) (lf 2056371) (lf 2056371)) (node (lf 12214255627) (lf 1071967769371164720) (lf 12214255627) (lf 12214255627))) (node (node (lf 1400875) (lf 1053962171652587572) (lf 1400875) (lf 1400875)) (node (lf 14430134467) (lf 131956428750960) (lf 14430134467) (lf 14430134467)) (node (lf 3318163) (lf 122052099227656) (lf 3318163) (lf 3318163)) (lf 131949851967499))) (node (node (node (lf 1237127) (lf 8486529178191163850776) (lf 1237127) (lf 1237127)) (node (lf 11437512784544503578662) (lf 13422362682) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15772475619) (lf 1103489670777962516) (lf 15772475619) (lf 15772475619)) (node (lf 3473729) (lf 7305586274501646270484) (lf 3473729) (lf 3473729))) (node (node (lf 5570256915) (lf 1278078) (lf 5570256915) (lf 5570256915)) (node (lf 13624713411) (lf 1080987068757049408) (lf 13624713411) (lf 13624713411)) (node (lf 62129856929895) (lf 134702925594662) (lf 62129856929895) (lf 62129856929895)) (node (lf 3408255) (lf 5905973284) (lf 3408255) (lf 3408255))) (node (node (lf 119857170497674) (lf 123156846067756) (lf 119857170497674) (lf 119857170497674)) (node (lf 129207314768067) (lf 126459138850916) (lf 129207314768067) (lf 129207314768067)) (node (lf 7986798647) (lf 1103496271203270726) (lf 7986798647) (lf 7986798647)) (node (lf 1053947875249963072) (lf 7674737355146901635140) (lf 1053947875249963072) (lf 1053947875249963072))) (node (node (lf 26941055131661) (lf 1035927976698921014) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106488855) (lf 1117021358905032810) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195149) (lf 909835981346619400) (lf 3195149) (lf 3195149)) (lf 8412490000317058220056))) (node (node (node (lf 9887652990688889487364) (lf 119858311430188) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 2039989) (lf 126458467762234) (lf 2039989) (lf 2039989)) (node (lf 13208400242012121219142) (lf 1130512368188047382) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3293521) (lf 81369766428692) (lf 3293521) (lf 3293521))) (node (node (lf 99516339626117) (lf 8855247897879028072492) (lf 99516339626117) (lf 99516339626117)) (node (lf 125357748953282) (lf 1116998269160849472) (lf 125357748953282) (lf 125357748953282)) (node (lf 8855513644349823500462) (lf 1130507971483648042) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 1035911486239457304) (lf 909831583300042790) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 15100780697) (lf 7084369478396991160372) (lf 15100780697) (lf 15100780697)) (node (lf 7449862223) (lf 1080987070233444438) (lf 7449862223) (lf 7449862223)) (node (lf 2056427) (lf 138003608223832) (lf 2056427) (lf 2056427)) (lf 1835019)) (node (node (lf 4228259887) (lf 109963377180726) (lf 4228259887) (lf 4228259887)) (node (lf 5973401673) (lf 134702925594632) (lf 5973401673) (lf 5973401673)) (node (lf 3326231) (lf 7010429357724455305228) (lf 3326231) (lf 3326231)) (lf 819738703521300504))))) (node (node (node (node (node (lf 286725) (lf 1026904284635545624) (lf 286725) (lf 286725)) (node (lf 4228243495) (lf 14631223350) (lf 4228243495) (lf 4228243495)) (node (lf 66526426882073) (lf 134703730999304) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277083) (lf 666609716570521612) (lf 3277083) (lf 3277083))) (node (node (lf 6346382602072256233604) (lf 123157383184436) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34638576115755) (lf 128657893703738) (lf 34638576115755) (lf 34638576115755)) (node (lf 16577781959) (lf 1103503964563554326) (lf 16577781959) (lf 16577781959)) (node (lf 3211615) (lf 882786896731209748) (lf 3211615) (lf 3211615))) (node (node (lf 810733704834072708) (lf 8486322023603420708908) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 125357748953220) (lf 128656283091016) (lf 125357748953220) (lf 125357748953220)) (node (lf 62129856716849) (lf 1130517867088445482) (lf 62129856716849) (lf 62129856716849)) (node (lf 98966516588596) (lf 936857579513495590) (lf 98966516588596) (lf 98966516588596))) (node (node (lf 105563586494608) (lf 819754096684089396) (lf 105563586494608) (lf 105563586494608)) (node (lf 13893198023) (lf 9150621006130030886998) (lf 13893198023) (lf 13893198023)) (node (lf 2105589) (lf 666609712007053320) (lf 2105589) (lf 2105589)) (lf 16644104312))) (node (node (node (lf 1597575) (lf 109961363914776) (lf 1597575) (lf 1597575)) (node (lf 11216124835161333678096) (lf 1026943872557416502) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1576312102153994270) (lf 137998104821772) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3260715) (lf 909804095509135372) (lf 3260715) (lf 3260715))) (node (node (lf 1187975) (lf 109961632350266) (lf 1187975) (lf 1187975)) (node (lf 69823350956091) (lf 109964048269376) (lf 69823350956091) (lf 69823350956091)) (node (lf 2040049) (lf 1130525562596212762) (lf 2040049) (lf 2040049)) (node (lf 3441003) (lf 855766398478565398) (lf 3441003) (lf 3441003))) (node (node (lf 819738705199775878) (lf 8412580083304722071596) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8486430125394151096454) (lf 123158725115976) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2023669) (lf 16442392624) (lf 2023669) (lf 2023669)) (node (lf 1053936880133685292) (lf 104459510726704) (lf 1053936880133685292) (lf 1053936880133685292))) (node (node (lf 10773132750418740527108) (lf 109963242962996) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 132506252353681) (lf 131956026097776) (lf 132506252353681) (lf 132506252353681)) (node (lf 17248952513) (lf 891795194289242120) (lf 17248952513) (lf 17248952513)) (lf 136354475335800))) (node (node (node (lf 2483200005) (lf 8412679151501408124952) (lf 2483200005) (lf 2483200005)) (node (lf 29140480991253) (lf 900825483422728250) (lf 29140480991253) (lf 29140480991253)) (node (lf 140752589668560) (lf 1103464382010146836) (lf 140752589668560) (lf 140752589668560)) (node (lf 3359035) (lf 8191246158425383026700) (lf 3359035) (lf 3359035))) (node (node (lf 1187981) (lf 105563586281536) (lf 1187981) (lf 1187981)) (node (lf 21475369008) (lf 8634040102376557953088) (lf 21475369008) (lf 21475369008)) (node (lf 9224444023324234301610) (lf 134704133701668) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408249) (lf 84668301312026) (lf 3408249) (lf 3408249))) (node (node (lf 1253527) (lf 11543756844) (lf 1253527) (lf 1253527)) (node (lf 12101460473106039095304) (lf 15436824678) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2040053) (lf 1130534361105285182) (lf 2040053) (lf 2040053)) (node (lf 109960223064122) (lf 7674728344649111994430) (lf 109960223064122) (lf 109960223064122))) (node (node (lf 90068884532267570048622602) (lf 8855473082258443518004) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5973368901) (lf 1053967665586847844) (lf 5973368901) (lf 5973368901)) (node (lf 3482023) (lf 882809985133166600) (lf 3482023) (lf 3482023)) (lf 1026906487148806168))) (node (node (node (lf 9740205138888510980100) (lf 8634112137980363456536) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 135802505322647) (lf 1785914) (lf 135802505322647) (lf 135802505322647)) (node (lf 195719848542244) (lf 1130525562193559572) (lf 195719848542244) (lf 195719848542244)) (node (lf 3227975) (lf 81366410887188) (lf 3227975) (lf 3227975))) (node (node (lf 10403111059) (lf 126458870857830) (lf 10403111059) (lf 10403111059)) (node (lf 15235342531) (lf 9150611986836148224064) (lf 15235342531) (lf 15235342531)) (node (lf 61030076833871) (lf 138001997414438) (lf 61030076833871) (lf 61030076833871)) (node (lf 117656804573195) (lf 107758045659172) (lf 117656804573195) (lf 117656804573195))) (node (node (lf 10537312397) (lf 8634112148975479734316) (lf 10537312397) (lf 10537312397)) (node (lf 8634058124478159274122) (lf 131956831289446) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781975) (lf 1103512763877933126) (lf 16577781975) (lf 16577781975)) (node (lf 123158725189704) (lf 1071964470836396100) (lf 123158725189704) (lf 123158725189704))) (node (node (lf 103915460059277) (lf 7379562420672666271798) (lf 103915460059277) (lf 103915460059277)) (node (lf 122609976631495) (lf 137998641561608) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211535) (lf 111056580591624) (lf 3211535) (lf 3211535)) (lf 7084360455804573614104)))) (node (node (node (node (lf 548875) (lf 83571339903000) (lf 548875) (lf 548875)) (node (lf 16040452267) (lf 128655075131446) (lf 16040452267) (lf 16040452267)) (node (lf 66526426767385) (lf 16442392584) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195173) (lf 6272568601973985820684) (lf 3195173) (lf 3195173))) (node (node (lf 139275) (lf 100066027585590) (lf 139275) (lf 139275)) (node (lf 1414164371814629402) (lf 1053967664244621370) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16175128805) (lf 137999044345882) (lf 16175128805) (lf 16175128805)) (node (lf 3514795) (lf 936830092259754004) (lf 3514795) (lf 3514795))) (node (node (lf 47830433718291) (lf 864785690750566444) (lf 47830433718291) (lf 47830433718291)) (node (lf 56630151012419) (lf 1008923977697640520) (lf 56630151012419) (lf 56630151012419)) (node (lf 16175194349) (lf 1103512761998884906) (lf 16175194349) (lf 16175194349)) (node (lf 105563585773579) (lf 114355115524134) (lf 105563585773579) (lf 105563585773579))) (node (node (lf 2617548835) (lf 1035926877187293236) (lf 2617548835) (lf 2617548835)) (node (lf 16040714439) (lf 9150666042126304673878) (lf 16040714439) (lf 16040714439)) (node (lf 2007229) (lf 81366276538376) (lf 2007229) (lf 2007229)) (lf 1026938369496236043))) (node (node (node (lf 1335443) (lf 8855337958876459368472) (lf 1335443) (lf 1335443)) (node (lf 3959857203) (lf 8855464076158700388406) (lf 3959857203) (lf 3959857203)) (node (lf 123710025195735) (lf 134699570036748) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211569) (lf 999876089398738956) (lf 3211569) (lf 3211569))) (node (node (lf 1695883) (lf 125354795368506) (lf 1695883) (lf 1695883)) (node (lf 69823216705591) (lf 900825487046672448) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925227) (lf 134701583253540) (lf 1925227) (lf 1925227)) (node (lf 3309935) (lf 891795195497594902) (lf 3309935) (lf 3309935))) (node (node (lf 963870385950048390) (lf 9150449846254446313516) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1646665) (lf 8855491107652069310536) (lf 1646665) (lf 1646665)) (node (lf 2007219) (lf 134706147213360) (lf 2007219) (lf 2007219)) (node (lf 963869285364187188) (lf 107758045659184) (lf 963869285364187188) (lf 963869285364187188))) (node (node (lf 56628540137507) (lf 15033860148) (lf 56628540137507) (lf 56628540137507)) (node (lf 1080987069898670224) (lf 1053968771675144294) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3187075) (lf 909811792090447880) (lf 3187075) (lf 3187075)) (lf 1080990363466727526))) (node (node (node (lf 13221666949) (lf 9150548914451132366872) (lf 13221666949) (lf 13221666949)) (node (lf 12148170901) (lf 123158187737146) (lf 12148170901) (lf 12148170901)) (node (lf 6778806339) (lf 134700106825748) (lf 6778806339) (lf 6778806339)) (node (lf 3522875) (lf 8781559983183671934988) (lf 3522875) (lf 3522875))) (node (node (lf 1543675923) (lf 1786012) (lf 1543675923) (lf 1543675923)) (node (lf 1597507) (lf 1035947773948379200) (lf 1597507) (lf 1597507)) (node (lf 15906726117) (lf 138003608223780) (lf 15906726117) (lf 15906726117)) (node (lf 3506553) (lf 7453376403172240179226) (lf 3506553) (lf 3506553))) (node (node (lf 1270031589404983306) (lf 1035947772606201900) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 14027399365) (lf 1785982) (lf 14027399365) (lf 14027399365)) (node (lf 8121147495) (lf 138001863344196) (lf 8121147495) (lf 8121147495)) (node (lf 14630838330) (lf 891817185730150462) (lf 14630838330) (lf 14630838330))) (node (node (lf 129204361715875) (lf 864791188308705334) (lf 129204361715875) (lf 129204361715875)) (node (lf 729109) (lf 8855491124144743727206) (lf 729109) (lf 729109)) (node (lf 3178761) (lf 104459510726664) (lf 3178761) (lf 3178761)) (lf 774702702684110872))) (node (node (node (lf 221195) (lf 9150638986443679940632) (lf 221195) (lf 221195)) (node (lf 1581239) (lf 15704342586) (lf 1581239) (lf 1581239)) (node (lf 1892455) (lf 137998775910422) (lf 1892455) (lf 1892455)) (node (lf 3408201) (lf 81369766330388) (lf 3408201) (lf 3408201))) (node (node (lf 14161240211) (lf 1080992563899269226) (lf 14161240211) (lf 14161240211)) (node (lf 1613893) (lf 9150620994035402981440) (lf 1613893) (lf 1613893)) (node (lf 69826438291503) (lf 16442392614) (lf 69826438291503) (lf 69826438291503)) (node (lf 83566776221707) (lf 114355115524132) (lf 83566776221707) (lf 83566776221707))) (node (node (lf 2080595991) (lf 8855491092258906521644) (lf 2080595991) (lf 2080595991)) (node (lf 6376005711) (lf 15704506474) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 1103503968053215306) (lf 2039929) (lf 2039929)) (node (lf 1080973870792310856) (lf 999910174259609674) (lf 1080973870792310856) (lf 1080973870792310856))) (node (node (lf 129753983303820) (lf 1008911881861595190) (lf 129753983303820) (lf 129753983303820)) (node (lf 135804116066455) (lf 16844619784) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326223) (lf 130849266401288) (lf 3326223) (lf 3326223)) (lf 819738698957897752)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981890282084106264) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35737416605713) (lf 8412679167994082541622) (lf 35737416605713) (lf 35737416605713)) (node (lf 120410684874907) (lf 134706147213320) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211559) (lf 8781325796003048243212) (lf 3211559) (lf 3211559))) (node (node (lf 253963) (lf 119858982518838) (lf 253963) (lf 253963)) (node (lf 12953559197) (lf 1080990361923141690) (lf 12953559197) (lf 12953559197)) (node (lf 16712081639) (lf 137999044444186) (lf 16712081639) (lf 16712081639)) (node (lf 3457381) (lf 82469277958166) (lf 3457381) (lf 3457381))) (node (node (lf 47832447049751) (lf 123156845510700) (lf 47832447049751) (lf 47832447049751)) (node (lf 98531217785703672605851654) (lf 963880279876485192) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17248952529) (lf 134703328297008) (lf 17248952529) (lf 17248952529)) (node (lf 131951865421936) (lf 7453340383171314171946) (lf 131951865421936) (lf 131951865421936))) (node (node (lf 3422871587) (lf 105565196386356) (lf 3422871587) (lf 3422871587)) (node (lf 62127843434569) (lf 1080989269525135460) (lf 62127843434569) (lf 62127843434569)) (node (lf 1720444884563640414) (lf 891794094777597960) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1080981565829988363))) (node (node (node (lf 1089541) (lf 15033630744) (lf 1089541) (lf 1089541)) (node (lf 3691405331) (lf 9150620988537844842550) (lf 3691405331) (lf 3691405331)) (node (lf 123160269373654) (lf 1103489670241091596) (lf 123160269373654) (lf 123160269373654)) (node (lf 3391797) (lf 8191120057635816423436) (lf 3391797) (lf 3391797))) (node (node (lf 927837190414745734) (lf 12886179904) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12886466742) (lf 125357211287616) (lf 12886466742) (lf 12886466742)) (node (lf 1630363545429098538) (lf 134702925594660) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3441009) (lf 936831191771381782) (lf 3441009) (lf 3441009))) (node (node (lf 48929945346057) (lf 1008916279237083180) (lf 48929945346057) (lf 48929945346057)) (node (lf 48933703852103) (lf 15034138710) (lf 48933703852103) (lf 48933703852103)) (node (lf 2023603) (lf 1103490773108179006) (lf 2023603) (lf 2023603)) (node (lf 900819990092513334) (lf 999907975236206640) (lf 900819990092513334) (lf 900819990092513334))) (node (node (lf 10847144912192639614982) (lf 136351522422836) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 712787) (lf 1117021365481701482) (lf 712787) (lf 712787)) (node (lf 3252619) (lf 108856349081608) (lf 3252619) (lf 3252619)) (lf 128651921178730))) (node (node (node (lf 188423) (lf 1080987066072694808) (lf 188423) (lf 188423)) (node (lf 30239992635415) (lf 1080969471201902650) (lf 30239992635415) (lf 30239992635415)) (node (lf 15772459235) (lf 137998641790996) (lf 15772459235) (lf 15772459235)) (node (lf 3375425) (lf 675621310382129172) (lf 3375425) (lf 3375425))) (node (node (lf 3422740499) (lf 15704752234) (lf 3422740499) (lf 3422740499)) (node (lf 5033746499) (lf 119859653361728) (lf 5033746499) (lf 5033746499)) (node (lf 15906676909) (lf 138000118136870) (lf 15906676909) (lf 15906676909)) (node (lf 3416479) (lf 111055640772644) (lf 3416479) (lf 3416479))) (node (node (lf 85772310036618) (lf 119858311184428) (lf 85772310036618) (lf 85772310036618)) (node (lf 12175328513094792527882) (lf 16107962480) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8523800663) (lf 1130534361507938372) (lf 8523800663) (lf 8523800663)) (node (lf 12886007872) (lf 936853182003937342) (lf 12886007872) (lf 12886007872))) (node (node (lf 1053937981793255562) (lf 119858981716022) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1761367) (lf 1117019159881777254) (lf 1761367) (lf 1761367)) (node (lf 3293449) (lf 909834881834975240) (lf 3293449) (lf 3293449)) (lf 7895981166252251250712))) (node (node (node (lf 1269899) (lf 1116976278928293912) (lf 1269899) (lf 1269899)) (node (lf 16711606425) (lf 1080981565829988410) (lf 16711606425) (lf 16711606425)) (node (lf 65428391780391) (lf 1130507970141470742) (lf 65428391780391) (lf 65428391780391)) (node (lf 3342667) (lf 7453250299084138692628) (lf 3342667) (lf 3342667))) (node (node (lf 10182836929063844724740) (lf 98967589650476) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 6778560517) (lf 1053947874377547840) (lf 6778560517) (lf 6778560517)) (node (lf 131407411994831) (lf 134706147213350) (lf 131407411994831) (lf 131407411994831)) (node (lf 963853892201398296) (lf 111055640854566) (lf 963853892201398296) (lf 963853892201398296))) (node (node (lf 6375596055) (lf 1080958477025542188) (lf 6375596055) (lf 6375596055)) (node (lf 7449731147) (lf 1117012568717590614) (lf 7449731147) (lf 7449731147)) (node (lf 25233924184) (lf 1130525566220091472) (lf 25233924184) (lf 25233924184)) (lf 14362001419)) (node (node (lf 1433647) (lf 8855301946572114755638) (lf 1433647) (lf 1433647)) (node (lf 1108003719927611542) (lf 138000118136840) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227927) (lf 666609713215078412) (lf 3227927) (lf 3227927)) (lf 8412535036313332006936)))) (node (node (node (node (lf 1335429) (lf 8633941001194523066392) (lf 1335429) (lf 1335429)) (node (lf 11215908654132681342992) (lf 123159933534262) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1126020317460381850) (lf 1103464381473275916) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326247) (lf 7305604284502109274124) (lf 3326247) (lf 3326247))) (node (node (lf 385055) (lf 1080963976596946998) (lf 385055) (lf 385055)) (node (lf 864795044384964764) (lf 128651317035066) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1892553) (lf 1130514567479771162) (lf 1892553) (lf 1892553)) (node (lf 3408231) (lf 765694405930991638) (lf 3408231) (lf 3408231))) (node (node (lf 84023517546408279848181766) (lf 1116987273641410604) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 127008023060679) (lf 1026943873765376072) (lf 127008023060679) (lf 127008023060679)) (node (lf 811091) (lf 134703730999344) (lf 811091) (lf 811091)) (node (lf 10470014987) (lf 999892582073565226) (lf 10470014987) (lf 10470014987))) (node (node (lf 15235113123) (lf 8412580087702768582708) (lf 15235113123) (lf 15235113123)) (node (lf 1513271052884049936) (lf 1080992568060018794) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 17249018097) (lf 1071938082556772360) (lf 17249018097) (lf 17249018097)) (lf 14630764551))) (node (node (node (lf 4630585349) (lf 131951596797976) (lf 4630585349) (lf 4630585349)) (node (lf 12282388643) (lf 1053942376819408950) (lf 12282388643) (lf 12282388643)) (node (lf 141302345490641) (lf 1130517865075179532) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359031) (lf 7231979437793722482700) (lf 3359031) (lf 3359031))) (node (node (lf 5435957261) (lf 1026926278626541632) (lf 5435957261) (lf 5435957261)) (node (lf 1581121) (lf 136352327729216) (lf 1581121) (lf 1581121)) (node (lf 131407411962027) (lf 134703462531108) (lf 131407411962027) (lf 131407411962027)) (node (lf 3359091) (lf 7305676349792728727578) (lf 3359091) (lf 3359091))) (node (node (lf 1261056275853262856) (lf 117659287601196) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 44535120437257) (lf 131955757547606) (lf 44535120437257) (lf 44535120437257)) (node (lf 1859795) (lf 134702925807678) (lf 1859795) (lf 1859795)) (node (lf 963870384875814966) (lf 114355115524144) (lf 963870384875814966) (lf 963870384875814966))) (node (node (lf 32438747504683) (lf 1117012566435889204) (lf 32438747504683) (lf 32438747504683)) (node (lf 14430134419) (lf 136354475262072) (lf 14430134419) (lf 14430134419)) (node (lf 3326211) (lf 909820588183601160) (lf 3326211) (lf 3326211)) (lf 774704908015599640))) (node (node (node (lf 1630343) (lf 8634103130781108699160) (lf 1630343) (lf 1630343)) (node (lf 11437512784544503578646) (lf 123158724673594) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504007363) (lf 1130512368053829652) (lf 15504007363) (lf 15504007363)) (node (lf 3522881) (lf 7453160227091591118868) (lf 3522881) (lf 3522881))) (node (node (lf 10134659219) (lf 1026938373254447190) (lf 10134659219) (lf 10134659219)) (node (lf 14161584323) (lf 1117015865776078912) (lf 14161584323) (lf 14161584323)) (node (lf 69826572574827) (lf 138001460477990) (lf 69826572574827) (lf 69826572574827)) (node (lf 3441023) (lf 882809985133166628) (lf 3441023) (lf 3441023))) (node (node (lf 10537361557) (lf 8486529189186280128556) (lf 10537361557) (lf 10537361557)) (node (lf 981897982089117834) (lf 131956697071716) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986667575) (lf 1130517868967493702) (lf 7986667575) (lf 7986667575)) (node (lf 1080969471201902599) (lf 891820484265033796) (lf 1080969471201902599) (lf 1080969471201902599))) (node (node (lf 24741897609229) (lf 1053942375476838454) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641470487) (lf 1117024657439916144) (lf 52232641470487) (lf 52232641470487)) (node (lf 3244301) (lf 936857579513495560) (lf 3244301) (lf 3244301)) (lf 8486276976612030644248))) (node (node (node (lf 1206973497100812292) (lf 1080958479038808108) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1581209) (lf 128657491050554) (lf 1581209) (lf 1581209)) (node (lf 13208400242012121219110) (lf 1130514567211335702) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342673) (lf 7231979442191768993812) (lf 3342673) (lf 3342673))) (node (node (lf 6641530511650192507012) (lf 819749694074175532) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 109964384813188) (lf 14631370824) (lf 109964384813188) (lf 109964384813188)) (node (lf 1080995317913600174) (lf 1130511270018580522) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 1080947482513244184) (lf 104459510726694) (lf 1080947482513244184) (lf 1080947482513244184))) (node (node (lf 15100780689) (lf 7379517383576880857140) (lf 15100780689) (lf 15100780689)) (node (lf 14027448523) (lf 1117015867252473942) (lf 14027448523) (lf 14027448523)) (node (lf 2056411) (lf 134706147213400) (lf 2056411) (lf 2056411)) (lf 15301927012)) (node (node (lf 7449485359) (lf 8486403093894271664182) (lf 7449485359) (lf 7449485359)) (node (lf 8120901719) (lf 138001460477960) (lf 8120901719) (lf 8120901719)) (node (lf 3490073) (lf 7231790286609372577804) (lf 3490073) (lf 3490073)) (lf 864774695634288664))))) (node (node (node (node (node (lf 548869) (lf 1053925882802421784) (lf 548869) (lf 548869)) (node (lf 7449468967) (lf 15033876534) (lf 7449468967) (lf 7449468967)) (node (lf 8120901705) (lf 138002265882632) (lf 8120901705) (lf 8120901705)) (node (lf 3293467) (lf 8191020978444014092300) (lf 3293467) (lf 3293467))) (node (node (lf 702640716170477700) (lf 1026919681556774964) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 34638576050203) (lf 131956428636218) (lf 34638576050203) (lf 34638576050203)) (node (lf 131407143526599) (lf 1130525562327777302) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277151) (lf 7674737328758622568468) (lf 3277151) (lf 3277151))) (node (node (lf 810733705035423876) (lf 8633895976193365557292) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1630279) (lf 131954818023496) (lf 1630279) (lf 1630279)) (node (lf 202317723713616) (lf 138000118513706) (lf 202317723713616) (lf 202317723713616)) (node (lf 98966516621364) (lf 108857557303334) (lf 98966516621364) (lf 98966516621364))) (node (node (lf 123155772539024) (lf 864790088797077556) (lf 123155772539024) (lf 123155772539024)) (node (lf 14966972619) (lf 1035945570495938646) (lf 14966972619) (lf 14966972619)) (node (lf 2105581) (lf 909804095508938760) (lf 2105581) (lf 2105581)) (lf 16643981323))) (node (node (node (lf 1204363) (lf 7896107267041817853976) (lf 1204363) (lf 1204363)) (node (lf 11216124835161333661712) (lf 1053965470321688630) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1576329145188204574) (lf 134699569954828) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3309867) (lf 76971719819276) (lf 3309867) (lf 3309867))) (node (node (lf 1433745) (lf 1278010) (lf 1433745) (lf 1433745)) (node (lf 69823350956087) (lf 7896107289032050409536) (lf 69823350956087) (lf 69823350956087)) (node (lf 1974473) (lf 1130534358689366042) (lf 1974473) (lf 1974473)) (node (lf 3457387) (lf 7305793441184017317910) (lf 3457387) (lf 3457387))) (node (node (lf 963853893275631750) (lf 8486367059599694495788) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8486466154191170060422) (lf 8634112164368642523208) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056437) (lf 16845045808) (lf 2056437) (lf 2056437)) (node (lf 900818890580885556) (lf 1071961172301299760) (lf 900818890580885556) (lf 900818890580885556))) (node (node (lf 10773348927599370608674) (lf 1008916279773954100) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1080987069898670280) (lf 136354072608888) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17248821441) (lf 909809593067159560) (lf 17248821441) (lf 17248821441)) (lf 1035953267681312868))) (node (node (node (lf 4630814725) (lf 8486466127796380549144) (lf 4630814725) (lf 4630814725)) (node (lf 169328347856932) (lf 12885426234) (lf 169328347856932) (lf 169328347856932)) (node (lf 1859683) (lf 1130485979774369812) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 7674755338759085572108) (lf 3391803) (lf 3391803))) (node (node (lf 14026940557) (lf 13423050824) (lf 14026940557) (lf 14026940557)) (node (lf 1581247) (lf 8855401031261475225664) (lf 1581247) (lf 1581247)) (node (lf 9224435015574619766954) (lf 138002668584996) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3424633) (lf 7453340374375221149722) (lf 3424633) (lf 3424633))) (node (node (lf 1253525) (lf 9150548925446248644652) (lf 1253525) (lf 1253525)) (node (lf 114912455614661) (lf 15705260138) (lf 114912455614661) (lf 114912455614661)) (node (lf 2007269) (lf 1103490773510832196) (lf 2007269) (lf 2007269)) (node (lf 475143) (lf 882809986475393086) (lf 475143) (lf 475143))) (node (node (lf 90068884532267569981440010) (lf 1053941277307781172) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 680005) (lf 9150666049822886068324) (lf 680005) (lf 680005)) (node (lf 3514795) (lf 891817184522125320) (lf 3514795) (lf 3514795)) (lf 1035913686403563544))) (node (node (node (lf 9740205143286557491204) (lf 9150620972045170425880) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1107989974220161174) (lf 1835066) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 195719848296484) (lf 1103512760522489876) (lf 195719848296484) (lf 195719848296484)) (node (lf 3260743) (lf 81367081975828) (lf 3260743) (lf 3260743))) (node (node (lf 12013723795) (lf 131956428996720) (lf 12013723795) (lf 12013723795)) (node (lf 14161633475) (lf 1026926276613275712) (lf 14161633475) (lf 14161633475)) (node (lf 61030076833839) (lf 138002265882662) (lf 61030076833839) (lf 61030076833839)) (node (lf 85772108619800) (lf 936857579513495588) (lf 85772108619800) (lf 85772108619800))) (node (node (lf 12684861589) (lf 8855473077860397006892) (lf 12684861589) (lf 12684861589)) (node (lf 1695823) (lf 136354877866086) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 1130534361642156102) (lf 16577781943) (lf 16577781943)) (node (lf 1026930675263766600) (lf 936857580050448454) (lf 1026930675263766600) (lf 1026930675263766600))) (node (node (lf 130303739125901) (lf 105565330604086) (lf 130303739125901) (lf 130303739125901)) (node (lf 118211661586583) (lf 137998775795720) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244303) (lf 114355115524104) (lf 3244303) (lf 3244303)) (lf 98966247473176)))) (node (node (node (node (lf 286739) (lf 7379562404179991855128) (lf 286739) (lf 286739)) (node (lf 16040583343) (lf 131953610063926) (lf 16040583343) (lf 16040583343)) (node (lf 122610245066955) (lf 16845045768) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227941) (lf 7305586270103599759372) (lf 3227941) (lf 3227941))) (node (node (lf 253969) (lf 864791194482769974) (lf 253969) (lf 253969)) (node (lf 1414164371814563866) (lf 1080989262411497530) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 16711999717) (lf 134700509478938) (lf 16711999717) (lf 16711999717)) (node (lf 3375461) (lf 6272586621870053474326) (lf 3375461) (lf 3375461))) (node (node (lf 30238650343447) (lf 900814488306401324) (lf 30238650343447) (lf 30238650343447)) (node (lf 56630687883331) (lf 8634040106774604464200) (lf 56630687883331) (lf 56630687883331)) (node (lf 17248952559) (lf 1130534359763107882) (lf 17248952559) (lf 17248952559)) (node (lf 117658214260822) (lf 122052099637286) (lf 117658214260822) (lf 117658214260822))) (node (node (lf 2885984291) (lf 1080962874132086836) (lf 2885984291) (lf 2885984291)) (node (lf 16040845519) (lf 1080981566769725526) (lf 16040845519) (lf 16040845519)) (node (lf 1941693) (lf 81366410756104) (lf 1941693) (lf 1941693)) (lf 1035945571099918422))) (node (node (node (lf 1597587) (lf 9150485864056349065240) (lf 1597587) (lf 1597587)) (node (lf 3557187603) (lf 9150611981338590085174) (lf 3557187603) (lf 3557187603)) (node (lf 123710025195727) (lf 137998104920076) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244337) (lf 7305676342096147333132) (lf 3244337) (lf 3244337))) (node (node (lf 1433735) (lf 128653330300986) (lf 1433735) (lf 1433735)) (node (lf 69823216705567) (lf 117660629778496) (lf 69823216705567) (lf 69823216705567)) (node (lf 61030076604459) (lf 138000118136868) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342703) (lf 8191246163922941165590) (lf 3342703) (lf 3342703))) (node (node (lf 1253401) (lf 864785694911365164) (lf 1253401) (lf 1253401)) (node (lf 44535120453701) (lf 9150639012831959007304) (lf 44535120453701) (lf 44535120453701)) (node (lf 2056439) (lf 138004682096688) (lf 2056439) (lf 2056439)) (node (lf 98964502642699) (lf 909835981346619440) (lf 98964502642699) (lf 98964502642699))) (node (node (lf 56628540203047) (lf 126455917625396) (lf 56628540203047) (lf 56628540203047)) (node (lf 8855446076609906933904) (lf 1080990369439416422) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3195139) (lf 84668301131784) (lf 3195139) (lf 3195139)) (lf 1117019160485757030))) (node (node (node (lf 107762072780933) (lf 963853891597418520) (lf 107762072780933) (lf 107762072780933)) (node (lf 12685058197) (lf 1026926274868150330) (lf 12685058197) (lf 12685058197)) (node (lf 6778806307) (lf 137998641709076) (lf 6778806307) (lf 6778806307)) (node (lf 3211583) (lf 936825694213242892) (lf 3211583) (lf 3211583))) (node (node (lf 1812111379) (lf 1835164) (lf 1812111379) (lf 1812111379)) (node (lf 4765294659) (lf 1053962172457893952) (lf 4765294659) (lf 4765294659)) (node (lf 15906726061) (lf 134706147213348) (lf 15906726061) (lf 15906726061)) (node (lf 3539321) (lf 891797394520850458) (lf 3539321) (lf 3539321))) (node (node (lf 1270046982769172490) (lf 1053962171115716652) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 114362699792580) (lf 15302656100) (lf 114362699792580) (lf 114362699792580)) (node (lf 8121147479) (lf 1103503967650562116) (lf 8121147479) (lf 8121147479)) (node (lf 126452897726522) (lf 8191246185913173721150) (lf 126452897726522) (lf 126452897726522))) (node (node (lf 783720904639398026) (lf 900819985864540214) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5973254165) (lf 9150639029324633423974) (lf 5973254165) (lf 5973254165)) (node (lf 3211529) (lf 999903577189629960) (lf 3211529) (lf 3211529)) (lf 7084324427007554584600))) (node (node (node (lf 352267) (lf 1053925884144992280) (lf 352267) (lf 352267)) (node (lf 16711688375) (lf 16107044922) (lf 16711688375) (lf 16711688375)) (node (lf 61029808365639) (lf 137998775926806) (lf 61029808365639) (lf 61029808365639)) (node (lf 3457353) (lf 891794094777745428) (lf 3457353) (lf 3457353))) (node (node (lf 7748434236364146507923) (lf 128653330464874) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 55530236715075) (lf 1035933475868033088) (lf 55530236715075) (lf 55530236715075)) (node (lf 110620845065368920025317422) (lf 16845045798) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 864774695634010123) (lf 122052099637284) (lf 864774695634010123) (lf 864774695634010123))) (node (node (lf 4228112411) (lf 9150638997438796218412) (lf 4228112411) (lf 4228112411)) (node (lf 7449747535) (lf 136355548954736) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161176) (lf 1130525565817438282) (lf 206716307161176) (lf 206716307161176)) (node (lf 1117002667811340360) (lf 1071967769371279434) (lf 1117002667811340360) (lf 1117002667811340360))) (node (node (lf 1062952877763674252) (lf 8412580088802280210486) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1108007568553951430) (lf 16441982984) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195157) (lf 5534689831825006821388) (lf 3195157) (lf 3195157)) (lf 7084369463003828371480)))) (node (node (node (node (lf 1106053) (lf 1008911879848329240) (lf 1106053) (lf 1106053)) (node (lf 62126769446957) (lf 8486466144289054965814) (lf 62126769446957) (lf 62126769446957)) (node (lf 1126021967331868874) (lf 138004682096648) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227943) (lf 693631310979350540) (lf 3227943) (lf 3227943))) (node (node (lf 385035) (lf 123157517402166) (lf 385035) (lf 385035)) (node (lf 12685058221) (lf 1117019159478976570) (lf 12685058221) (lf 12685058221)) (node (lf 16175128777) (lf 1130507970409906202) (lf 16175128777) (lf 16175128777)) (node (lf 3506533) (lf 909809593067290646) (lf 3506533) (lf 3506533))) (node (node (lf 84022336846697872777953286) (lf 1035922479140782124) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 98531217821732469624815622) (lf 1053962172994764872) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1153054011731837136) (lf 138001863180336) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 131951865233419) (lf 855777393594843178) (lf 131951865233419) (lf 131951865233419))) (node (node (lf 6644097059) (lf 7896071253637961613364) (lf 6644097059) (lf 6644097059)) (node (lf 1513254010252492816) (lf 1053968771272491110) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1720444884563640382) (lf 909808493555515400) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1117010364392734806))) (node (node (node (lf 872488965) (lf 125354526933016) (lf 872488965) (lf 872488965)) (node (lf 12282405043) (lf 1035927978309894198) (lf 12282405043) (lf 12282405043)) (node (lf 123160269373646) (lf 1130512367516958732) (lf 123160269373646) (lf 123160269373646)) (node (lf 3424565) (lf 909804095509233676) (lf 3424565) (lf 3424565))) (node (node (lf 1187857) (lf 963875883843240000) (lf 1187857) (lf 1187857)) (node (lf 12886466734) (lf 126456722931776) (lf 12886466734) (lf 12886466734)) (node (lf 1630363545428901930) (lf 138001460477988) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3457393) (lf 999881586957287446) (lf 3457393) (lf 3457393))) (node (node (lf 48929945329673) (lf 8486403088396713525292) (lf 48929945329673) (lf 48929945329673)) (node (lf 44535120453641) (lf 125358687682646) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056419) (lf 1130512370872401982) (lf 2056419) (lf 2056419)) (node (lf 12214255623) (lf 936859778536783920) (lf 12214255623) (lf 12214255623))) (node (node (lf 10847144912193109417990) (lf 12080627764) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 680003) (lf 128657893867626) (lf 680003) (lf 680003)) (node (lf 3285391) (lf 111055640772616) (lf 3285391) (lf 3285391)) (lf 128651317035019))) (node (node (node (lf 319495) (lf 1117015863091724312) (lf 319495) (lf 319495)) (node (lf 34638307581975) (lf 1116998268757737530) (lf 34638307581975) (lf 34638307581975)) (node (lf 15369789635) (lf 1103486372243030036) (lf 15369789635) (lf 15369789635)) (node (lf 3408193) (lf 675621310516346900) (lf 3408193) (lf 3408193))) (node (node (lf 5570224147) (lf 16107405424) (lf 5570224147) (lf 5570224147)) (node (lf 5570650179) (lf 1026943873228505152) (lf 5570650179) (lf 5570650179)) (node (lf 1080994218402152620) (lf 16442064934) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3359103) (lf 909820588183601188) (lf 3359103) (lf 3359103))) (node (node (lf 119857237680266) (lf 1080987067414872108) (lf 119857237680266) (lf 119857237680266)) (node (lf 12175328513094792527882) (lf 16644833400) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8523800631) (lf 1103492972668338246) (lf 8523800631) (lf 8523800631)) (node (lf 963875879145439243) (lf 999903577189843006) (lf 963875879145439243) (lf 963875879145439243))) (node (node (lf 1417261) (lf 123157516599350) (lf 1417261) (lf 1417261)) (node (lf 52232775721031) (lf 9150666053121420951658) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326217) (lf 936856480001851400) (lf 3326217) (lf 3326217)) (lf 981879286967664664))) (node (node (node (lf 1400971) (lf 810742501396086828) (lf 1400971) (lf 1400971)) (node (lf 1581237) (lf 117656200593466) (lf 1581237) (lf 1581237)) (node (lf 61029808136231) (lf 1130511268676403222) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178833) (lf 891794094777827348) (lf 3178833) (lf 3178833))) (node (node (lf 99516339626131) (lf 8486313016404165951532) (lf 99516339626131) (lf 99516339626131)) (node (lf 125907571876035) (lf 9150666030031676768320) (lf 125907571876035) (lf 125907571876035)) (node (lf 1080995317913796814) (lf 138004682096678) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 123155503964184) (lf 5905973286) (lf 123155503964184) (lf 123155503964184))) (node (node (lf 6375858207) (lf 1116987274044571692) (lf 6375858207) (lf 6375858207)) (node (lf 6375989319) (lf 1026943874704900182) (lf 6375989319) (lf 6375989319)) (node (lf 2040055) (lf 1130534362313244752) (lf 2040055) (lf 2040055)) (lf 1785995)) (node (node (lf 3288719403) (lf 9150449851752004452406) (lf 3288719403) (lf 3288719403)) (node (lf 1108007568553853078) (lf 16442064904) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3277079) (lf 6272559594774731063308) (lf 3277079) (lf 3277079)) (lf 8633895965198249279512)))) (node (node (node (node (lf 1597573) (lf 8855301930079440338968) (lf 1597573) (lf 1597573)) (node (lf 11216124835161333678124) (lf 1053962171786805302) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 9224371956382669815962) (lf 1130485979237498892) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162411) (lf 7453178237092054122508) (lf 3162411) (lf 3162411))) (node (node (lf 647199) (lf 1116992773615976502) (lf 647199) (lf 647199)) (node (lf 1564735) (lf 1117024657037197370) (lf 1564735) (lf 1564735)) (node (lf 1974501) (lf 1130517866014703642) (lf 1974501) (lf 1974501)) (node (lf 3424615) (lf 909809593067372566) (lf 3424615) (lf 3424615))) (node (node (lf 84023517546408279781031942) (lf 94566456180780) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 127008023044291) (lf 1053965471529648200) (lf 127008023044291) (lf 127008023044291)) (node (lf 811059) (lf 138002265882672) (lf 811059) (lf 811059)) (node (lf 94561892663303) (lf 882809985133166640) (lf 94561892663303) (lf 94561892663303))) (node (node (lf 55528894275619) (lf 8633941016587685855284) (lf 55528894275619) (lf 55528894275619)) (node (lf 123709085573321) (lf 1117021365079048298) (lf 123709085573321) (lf 123709085573321)) (node (lf 17249018081) (lf 82465922400264) (lf 17249018081) (lf 17249018081)) (lf 14630871166))) (node (node (node (lf 1409392645) (lf 136349643374616) (lf 1409392645) (lf 1409392645)) (node (lf 12282388627) (lf 9150666024534118629430) (lf 12282388627) (lf 12282388627)) (node (lf 15101321425) (lf 134699570364428) (lf 15101321425) (lf 15101321425)) (node (lf 3408183) (lf 7453340366678639755276) (lf 3408183) (lf 3408183))) (node (node (lf 3288473609) (lf 1053947876390813760) (lf 3288473609) (lf 3288473609)) (node (lf 175926223028272) (lf 12885934144) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407411765419) (lf 138001997414436) (lf 131407411765419) (lf 131407411765419)) (node (lf 3391859) (lf 7453250302382673575962) (lf 3391859) (lf 3391859))) (node (node (lf 1261056275853246472) (lf 15033794604) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 48933166948361) (lf 14362329174) (lf 48933166948361) (lf 48933166948361)) (node (lf 1859763) (lf 138001460691006) (lf 1859763) (lf 1859763)) (node (lf 123157517230134) (lf 122052099637296) (lf 123157517230134) (lf 123157517230134))) (node (node (lf 58827831877675) (lf 119858848055348) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569923) (lf 8855473108646722584676) (lf 14698569923) (lf 14698569923)) (node (lf 3350935) (lf 104457765781512) (lf 3350935) (lf 3350935)) (lf 810733705034629144))) (node (node (node (lf 40133852209157) (lf 8855464059666025971736) (lf 40133852209157) (lf 40133852209157)) (node (lf 11437512780695877238806) (lf 1053952271081603130) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15504007331) (lf 1130514567077117972) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 675621313871790100) (lf 3547567) (lf 3547567))) (node (node (lf 10403094675) (lf 15034171548) (lf 10403094675) (lf 10403094675)) (node (lf 15235326147) (lf 8486529200181396406336) (lf 15235326147) (lf 15235326147)) (node (lf 69826572574823) (lf 134703328296998) (lf 69826572574823) (lf 69826572574823)) (node (lf 3473791) (lf 909831583300042788) (lf 3473791) (lf 3473791))) (node (node (lf 10537361549) (lf 8855464070661142249516) (lf 10537361549) (lf 10537361549)) (node (lf 1053955576127045770) (lf 136354743648356) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712130791) (lf 134703462678598) (lf 16712130791) (lf 16712130791)) (node (lf 1080969471201902603) (lf 8191246189211708604484) (lf 1080969471201902603) (lf 1080969471201902603))) (node (node (lf 26941055082509) (lf 1080963973643714614) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232641372183) (lf 134699569741832) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293453) (lf 108857557303304) (lf 3293453) (lf 3293453)) (lf 8633850929201975492632))) (node (node (node (lf 9887652990688889487364) (lf 1116987276057837612) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 2040001) (lf 131956025983034) (lf 2040001) (lf 2040001)) (node (lf 13208400238163494748198) (lf 1130517865746268182) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391829) (lf 7453340371076686266388) (lf 3391829) (lf 3391829))) (node (node (lf 702645114753925252) (lf 7084369473998944649260) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1026930679425286276) (lf 15034024008) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080995317645164718) (lf 1103490771766001706) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 1080947480969019403) (lf 1071961172301299750) (lf 1080947480969019403) (lf 1080947480969019403))) (node (node (lf 15101075613) (lf 100067638165556) (lf 15101075613) (lf 15101075613)) (node (lf 14027448519) (lf 8486529212276024311894) (lf 14027448519) (lf 14027448519)) (node (lf 2105595) (lf 138004682096728) (lf 2105595) (lf 2105595)) (lf 15436144742)) (node (node (lf 3154468903) (lf 8855337975369133785142) (lf 3154468903) (lf 3154468903)) (node (lf 5973401625) (lf 134703328296968) (lf 5973401625) (lf 5973401625)) (node (lf 3162395) (lf 7305577262904345001996) (lf 3162395) (lf 3162395)) (lf 10201022488))))))
set_option maxRecDepth 524288 in
private def p26847 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x186c2d685bb0b9a19a481a5073a0e201cc834852f0a6e122c04d843503fa33546808bf506f202fc83980c720f202cc2db8d0305aa0c5433086690b5a16ec2e6861b00ca00140d950799fe6324c819805b057602d41298381036e342c83bc61702e216d483ac5e7014541ce2c0857f0a2e419a838c20b04c60aea833c57d20ce3412837c0a30bc6179c2d685b50b9a199481ad03500c941b63608664a0d7186c3448668a0d3015c02c8ce4a0cf14145cc50658366418e0c581d4a0bb064c0d944359fbe10d282cc3d71a4d414e19f8d26a0a3070c4b6c1d7011116de039857d0af60d8221ac96d016e023c21a809b19b2081c02b8c73204233e40c98bf9202e415464a81b101a618642db85f7022e04bc0988c55058e05940c2502d837e2a524b6c43500e6336404d905d204233e480480af016625b4816905892db064c828820700ae15f42bd896d036611b423b8d1b1f5e414c68f80a3095e17942d8867117420d5c26f82cd173a41862538324a0bf15f4826496d9fe63254828820700ae15f430b861b0b6a16ec2f38669014605c46958f8f12da348a82ec57b00da01bc64a8cf91fc6082c82dc02d03a94166828820700ae028c2f385b50c2e415482bc0570af606c443d818b19f2082c0ea505584a63f72816d0172059414e2be8ff3192a05c4695904d87d210ea21acfdd013641346918cd91ffa3fdc67c8193040e015c12981b10c3216dc2fb86170b6a179c617806b20a210d405180b917f141462be857b06ea0de4827cd1f1f5e346a21ac57d086a3fcc64a81711f1e34aa826ccd91ffa3fdc67c8193040e015c12981b10c3216dc2fb86170b6a179c617806b017a0dbc05184351fe632540b8904d1a553fce03a8ff2a09b01ac1b7861b0b7619a430a85b10ce225b41c3838b1a3e346c1aac4af05aa0d524b6c36f00ae15f421d83d507d2349c68d833508ee0c6221ac25319b2015c639902d02ea3f8c8058d2b0196037c21a8c5507aa046c0998d2692cf15ec4b3896d09c625d2825cfaf1ac5412606580d31fc6324a823cc9b1f5e3272822c0610006045a111c0c306de088a821c07b043a176c820c6d30c5940fe03c837d016940f636085f4a07717d481cc6c10bcd40de7d381168447028c28285eb044618c62dd8630a06b001c18a503380da01bc6495031818602fc605502f80e60222814d02920560764816cc9502da31ca815cc9302da31c2814cc6d02da3232042c07302ca0212813c6d10be13fae03080a31fd61732812c6ab0c0932ee65d8bed066632fa1a3c34705fd026e04d90238b0616040f590218416402280fc1f900ae028c7f885e7057a16d415a861704a606c280ec87b057a094c15a501b80e6021a3ebc7d70c2540660b68116a02f057c8055015843a3eb40d850138da2184a808c6d30c013ff62c1858103e510d62be843b1ffa10d2807c6d10cc1403636985e4a01715f40abc07502ad402616382b6a00f0374092409b9fee343c04d8d2f03b23342802c5f70d5618627f2c11700c2254e2f887d78da217322f7c6d30bdd026e16382b504c615f44aa82c7056a026c7fb8d0f053e32247f2827304e215544a987d70b2e3dfc7bd50038db21af27fbc57b00ee3fda7f2d0030196034c7f2500380aa0ad415b825303ea047c67b90018bf2064c0d88fff8b76186a7fec0b302fe0ada7fdc6db0d471b543514ff98c36028c2dd85ea9fe715f47f94ff7841607427facf8f1b05026e04d8ca702da3f7c644409b812a023c2be807502ae05740af8c69188600fc03d85db0b6218b404e808f01360adc15e821d1a5d21ee0c981b08137027404d857d015602cc1058ff519ee343c6c18193087610dc1ea887b056a094c0d886190b6e17dc7fb8ca702b6032c07280df191231a408d81331afd3fde0b68263191121ee2be817f10f53fd62be817502e232246538ff381ca056a7f8c21d1fdf028c7f6c62b1fd71b442f14085809202127f4c57d0af60ddc1b986b79ace3ebc6b845c58b8a1ada7f3c54b1f9a165a7f2cca71fc715f47f0c07502b53e062a58f809fbf098c7eec2c70569190e10782b68b9317243214fc19f8219122e3c5c70d993f6e7e38fcd9f9a1b5a7ecc54d0add3f5e2a585989f773eec3224fd5845a3f4e2b98fd184923f3e36286358daa18d22e1c6c70b86196415f4fcd8b961b0c2b94fcb8a9615ca7e4c5cb0ca93f1e2ab85989f8b172c32a82c09f87195431ec6d90c793f0636c86329f7f08ac1244fbd822609722fec5c70bf93eee36c86c29f73170c320825c8d071b6434146378d9218da7dbc20b039d3ed610d82c487631b5c36c86b0874f0e9c05483b09f67155c153825a9f63006c01782fc81df0fa41f280ee8a670b842994faf80f20e1417083649f5b184c7d5c6d10c553ea614985909f4f1aac2fb4fa580ba0e147d1c3251f43120424285429f3f02b4058803287e315941f8805d070a0c927cec05d070a0c8a7cdc38f01693e661c083ae9f2f15ec54e4f95872e3e4e33086d10ced14ce03c838506b90fde1fb853307e1110e22185909f1b01e416d8f8c9f230dfc02e834705b20c927c7c43f070210da7c6c37d06b93e2e14a85909f1315c42328f878d8a3e1636a86909f070e7c1d180b49f0315c42cb8f7f8d863df636c86d69ef7153c202857296f70ff45bd4f798aa215ca7bbc2170a153dd611882a10515) (q (ReplayFast.packedGroup 6 0x6dc81586170b6a179c35480a3043613ba670cc7104160ada657d0211a0523e62be857b12cd08561638ce111f232bc0c9809b095e015c1ba8071086a07f42bd82b504a609cc43d86150c2e16c42da86210d52070c0ec821504322bcc57a8af109de152c24f84711f122b82670c09b195e12bc67088f906ea01c421a81fd08ea05b47fe81d903b6323480b8c249ffb064c02b81c30c3e18842d685b10c56185480e821c88eb064c02b81fd0af6407c05181d90bc6179c2d685b50c56185c82e887b08ea094c12a82b5057a09fc13b822509be271c5ed82471fa33f3c2b84caf813610d410f807106ea23e467090231ffa3f447fb904900ae07f481690171856077c657502d80e240ac6499003814617942d8860102993ff67fb90929fa33fdc7fe8fd120553ff680f818d195d3f467fb8fe301be314402b81fd0af60b1c80b82b51856094c01f807b0bb2176c2d685b10c2618b40db822109b6137c4b84ce191f2026c10f843519c240846384ce180e207f42c185810af606ec257819317ce31b40f580bf03b242340e1897109be1884820822092df00e403048f9813610d410f902119aa12bc63785830b0215ec16382b504e209cc1348bf103d632ac0ec897112de24643ef88f90a9604c4116879b9fa215c210fd071043d0d1667384771ab1087e3cd809b0b0215fc2be857b211e0d1410f8ce700f2253c26d84e319c241ec28b4fef8da6176a670c57d17492f367f78220929f10d404d8bcd129d30de06180bb19d616dc614494f8af615f421a85810afe30dc4a78b9d1ffa16dc28b4c3783b232aa5e6c57b0a0a137c67585b71ffa30a40ed8970843f026c7f9879b068a423c81984350afa15ec10f8faf179a2c5e0ec8cc2843f026c23b819300ae10d40fe8d59162e33840e1861f0c4216b42d8862b0c2a21ec12982b5057a087c10e8505017635742db8c3699c3026c2be84db09c633842db8ffd12a933862c0857f0afa145c5d24b17813611dc21a85810afe076c61b85b70a2e3574282902d09c606fc550469184a621ea2e0c57d0af6324464e84771f5e326a1a2d08f1fe640cc21a809b095e0d1464885c103b232322e0cff30326015c0fe81c30c3e18842d685b10c56185443d8253056a0af410e846f817e2fa21a2c09b211e1e6c21a829f068a3fcc81984af0b8233cc61e8ce508de12bc2c185810afa15ec34881d9207117061ba846d0b0215fc2be857b02e22e8426f8b9d0a2e127c2538b93162e17046728f9105e633822e0c57d0af62c5c16a830b06ae19c42d8868508490d1604d908f095e3fcc819879b086a0a7c23883450b820764348c57d0af62e8426f8b9d094a127c5cf8b9308ca3f5c336cf7d0d1d172e6ae8c3d1ae917060c98057095e07f42be857b0386187c31085ad0b6218ac30a887b04a60ad415e821f09be2e821e1c52320061a3a1a2c79b013611dc2388475211e12bc1ba8ff3206610d42c185810afe15f42bd8171174229f426f8289173a145c252849f094e0e4c5cf8b93162e424405f903903b2119434786910b96170435e866d0a460f0c1a250918326407c0ec8f88a11f3fcc819879b013610d40fe857d0af63354649805708ee34047d78c3d2126340c685837502e2028c2f185e50bce16b42d885b50c56180430b908f0362094c15a82bd044a253626f84db17411e6e7f9809b086a07f42be857b129a3ebc61e879b20e233546858c931a060dec61e8d0b02e201c402b90910146424e05f8bf4a12301c402b85e50bce16c42da86010c2e06cc847c00f02994236037805703264174845c1c32103185482fc6d30c411e6e04d8435129a1e6c5e684af0376160c2c0857d0af640e60f5894e979b01bc61e857b0afa3ebc7f98c9d19ce35bc0b8819306f6407c05f8c068f3701bc61e857b0afa3ebc7f981fd03b22f3410c879b193a339c6b7817100ae41741bd8ff8999b40e430b479b8afa15ec257879b06ea3334037905f0b6a185c82e8caaa0bf179c051817119192f365e684af20bd41ce02b905ca0bf15f42bd902d09322e5a816c57d0af62e725e6c1db03ae01bc61e857b0afa3ebc7f981fd187232746738d6f00ae41741bd81710c2a185c2d885b50c02179c35480a309de030c0df8bcd1ad130f61c5905e979b15ec2be8faf1fe63274063837f20be35bc0b8814b019e021462f494d813610d42c0857f0a6e14bc2459073129a30f40ec902d179a145c2db9081095e330a840c57d0af62e5a816c57d0af6420c0df8b96979b15ec8168bcc987b41cc8408c3ca10b13745cd50818b06160483bc1bb03d530f62978537091642124b3c07906c1253621a809b0afa41e44a6836f06f60de46ae8f8f1ac525367fe90730a5e14dc2458435013616042bf894d0a2e259c0ed8c3d0a0a42024b3c57b12ca25ac26e8966929b41a47f981fd0afa3e3c83b81db129941de0378c291842310483b905ca10b15f44a65073a0d2026c21a81fd20e233546808bf506f202fc8398c2b210a41fa844c0a300fa421e2f186d10bb141ce843907117ea34040399073066e0ccc6828cfd018e012c0445087a0e22fd46808ffd20e6421619c8d06a10715ec54c84dd152542062be8b98a0ff00dc2dd80650366173400985ad0cc20c5283ec07920f70df41b05079817e02ec5f045b786fa16da81ac37506f235622dfc66b014616fc2f645bb8c26) (ReplayFast.packedGroup 6 0x75405981f5041a0d941108d451a7214141ba8d3b01463e3c0ba8d428e8730cc0358d1319f607dc0e1819319b911be7f985830b02423c237901703e5088e670857b192e1d6411182bd20aa41c47cb42238112338464b875908de160c2c0822303d50a8e30f8fab0439088e6708c970eb21d4413e8277054602bc64a80890af608346488ca700ae418c11189c710de28f412b8c6b024a03740798c48844707ec2be857b055a0abc2c98743194a088c3dacf8f193d1d462bd87508eb30a8c64a8ce1192e07ec04482531922015c136826904e21ed40dd820d194e32540fd857d0af6418c3dc8af5055e164c6528f8f193e1d641115063994e32542be857f0b0215ec7cb8593194a3e3c64f85170a0a2a6a3dcc57b054a271c437822d0522191436c86330f6f03cc12447b580ae324c819875b8326422c43d42a3854632423a8d05514a511be2bd907f12310a8e0448725054609b413e846e8e4b160c2c0857b00ee01cc0f7872488df15f42bd8a1f0ea2338464b80890b0616042bd82ad04ae25c43da846e8ea3338464b80890b0616042bd89190ea2277412b846f98d6049401681d503d50a8e2be857b14fa3384848805b1922325464b808908de4154129805703f615ec3ad82a505461ee4831861b0c261a2436885eb0c56088428190930f6e028a849c57b06ce02d427e80c9194e0dbc64f506380ae15ec831475b80ae15ec3ad821d0c5e1b0430b906390f606c48318c92a123324464b853b0a5e15ec635826704ae41544ee507f92e20ab448350558af6415415082ad15e941562bd8a3d054a27ca7e4c2bf1f921912044c08920a941c615389dca0ab15ec2be8a7c933f3f3c1234983844a140c27b41bd8a0613e2044cce10112344c4c18089192e075c8248cfb037a267c32286d90c66076482a8a3b845a091a4c1c0891476094c4c181d7209233ec65b81dd202e30ca824c0750af6412251dc2530112325c4c1d039057502260eb857b1306022412982ad05421ee43da8af51476324c0e9802d1922095c13e812518d528ee2bd87b903ae3fcc51d904983a600b47f14a3b98e2095c66a4089933e191436c86c301120a9451d408993060a7c83f8ff3011140de0c581d2947715ec51d826d04e62bd46108af2947715ec51e89f304fe28ec610c54b0ae1267e838829f13060a44118822d01123fcc83f82a50af641242bd899f04d227ca044c1d70af6324c03b81d303a200740538c8d192a077c0448c209307260c64681d91929260e4c182ad0afa15ec5d049839fe60a1414f907f054a15ec4c1826904ee27ca4c1cff320fe15ec847898313e609fc13e8a3b0fee152c84881d903ba40da848c2470c76197c367840b0ae5423e29d852f04cd41fe29d852f0af6099c51e5071851a0a3c118822d037a415682a8ce117f941562be9055192e01d47f98c7502b6405c06f8c3318b202e4098816300a601842e686d10c2621ec66e415980ea15f40ac416380ea15f401b8039186631640acc0df02c6056282ad039056e15ec824c26d04ee260a81cc20f032d40de80b8c2ea05b08c4156828c810b0314042502b8af6083c1c190298a2213f236bc6d90dae3f5a811c6450db21b0c2b85021992612bc64e501f8906140280ec57b19753ff61c180b49f8307dc0fc8cd49ad70cdc1cd443586ee0dcc21a4ce1832e083c8044cbb8a02126427e4caf80b6098c0924475845a11d2275d03700ae17a430c80a309d606e263bc0a3201a1882636c6d10c3d30de2be857b1a063ebc6804c2580ee082c2bd81d103aa075c0c5901e97db015c43d81b708ee340258bcccd10f525be360861692cb31c46288bf50f5704c408b46a98d8217422dac05712dd16c62578ce6886b339c7d78ce4843f0154051903b023d08562be85b0832f026c2be857b086a07f410f8215032e339c6378c3700f23ebc02a8ce506f2408466a806f058e0ad4129900901660d940178fe3192205b406980a30bce16d42fa811f0b630f541ef843b19e516b606180a288eb091c7e0828c832f015c23a8215043e026c21a81fd0afa15ec0cb8faf18fa330c603818d017e00ec2d886a90442136c0d986130b5a173403081351ad51aa602b862b0b5a184c82a81b08b63075c0ec8ff71a05065e02b8215043e026c21a81fd0b0215fc29b852f091616c43d58cc3197e2fb4354837908ee259428b8cc70a0a0cdc59485bb094612a40d981b7177e2f440cb82591f1125965f68cbf00ae15f42db8f8d184a32ec83f47ab813610d410a805703fa06343d58c07068a40d46ac80bf036616ec4a7c3391ad51eae03c857d0af6402405983608d5302fc05d90310b6e2f822d8c05703fa15f463e8c6d17ce31ec0c680bf06f211dc0d985bb066e0ccc63f8f8d18ed11d610a821f013610d40fe857d0af60b1c354847518de31f47d78c7b18da11dc0ec908c88eb10d410f8215058e1aa40dd852f056a094c04d85830b0215f42bd853700aa1eac7d7848b08ea07ac65581d9129e259223ac57b0afa026c21a8215058e0ad4129821f0d5201543d58faf037601bc0fe819310f618542d88621038607640ed8c25197e2fb480b8379017e40a423a47ab80de07f4673819310f618542d88621162e070a354cce1195e015415a8253013607f42be857b0a6e14bc03c8faf09160adc059820b06ca3354680802f06f211dc7f18ae90f56))) (q (q (ReplayFast.packedGroup 6 0x5c46a1512d8bc6330c368846d0cee44ae27c85030735330e2f386c10cca1794369860121c2438c6618d38a25300140304ccd999a028a893c1ff10f544968898d42a24715f41b3857b12ce40d2861d0c306a5198e33191218da619c218cc053066e0c6288fc57d0af60db41b4904aa23b0a1c0a7511b80a6028c2f186d10b9a01940028ff8a233164c213442b8b2610aa18cc30706260c6416682d522220d146b84cc382de01b400882d502a20a1c66151178afa3e3a85cc0a320760462855c0530af6083c15b82bb09fa140415e82530a0611b424190b921563392889c57d222544562bd81f509fa144467581f91a4543fe05185e30bce1b4436085cd0cca43fc18951139f1e34ea677c33706d6014c67781f5041e083467d8cdd03263e4c18982cd05aa444469c4f938af6198433486d10d1219dc30d839b0366140c23684f699df0dac2bd84fd0a02140c2368f92929f0de4183857d08760f540298cef059a0b548888345129e0c62888c57d0af6443e03c836499df0de42be843b07aa014c189831b067211dc6774f9386323e4c1cd510d8bce1b0433285e30da219dc19b90e108ee3364282839aa217420c54a50f5a21201b402990f51a3e14145e6510983fa081c66c506799f2335423b9066a20f29b453984e314d544161c0838b1ab9440e2be8f8f1a45353619c83331a9944062e58c7ea1a7014c86950ff800e019285dc345217543f61c0838f1aed0d8603c8360a1f701e42be857b06c30e1c1b050f980a615f46728c3d071631bc21d80d307aa046409a8cee823b014c84a8d2718e604d408e4cbf80ee179c36086170bc61b4431585cd0412014c2bd8d1b21f2075c0e9802d031606c465f825304ae427463d812f024943e6104857d044214147c78d5ca1eb01b402980a321ea43de2f186d10b9a014c655803b00ca0ce467750f585aa01dc02980a30bce1b04332857d0af611dc18d83d5087602cc0ea818b1ff141be104806d02de014c05185e70d8219942be8d0319aa43d46808c3d071641bc63850f580a615f416a8477063643841ea8d05070210ea837c43b01a6095c1ea821e99a3334419c8d7e99a3014c032803b19a1341e1c7816f20f641bc8778c3d203e33546838c7121e704d4878c2571fc943be8768d591a020da48688d5ca1db0dc41b58d0321a235a283dc1fb040a3362837c38f02de01b4029857b0146179c36086650c2e41ec8378d0120ca083484d506f8afa0e3c21d83d502de01b461e901f19aa41bc638501f8af6083480f506580a615ec6728d0100ee0834832507b8afa0e3c21d83d500a615ec66182d506360c4c23683390a0208346834cc39a064344661506f81a6354612b821e8b6f16dc036816f050e35422dbc0b9018216da6a8cd83040635442bd857d1f5e358c1bc80791a5641bc876907b1ae943b62bf85810af60e4c28285171542138c54d4d518af615f47d78d6306660cdc6a88f8d1ae943a603c857d0af643a487150eb84a60aea874c2cd06c5351604d8d44a18b014c6b390c51aa901fe01b807ea1cf014c43d50e58d52188a870c36900a60b5487050e380a6438619b8314a1bf21ec30985bb21b31b44236862b21b213e2617c0bf017230ba86ec6770731435e2bd807703aa008c2c185810af601dc0e890d70169436e1ea812f024d43662818224a10f421c03d50d7818e07ca86ac0770af608340ea80310afa0e241b250d388da3fe2661c0531ad2030466150d1870640a62bd820d2051330e19b8ce7040a330c865c0a30076432a620cd8307be32222dbcc410b6e35d2867cc891a8a034c14381508bdb17b405146b78afa15ec35b50cd8146432e2f186d10b9a0192864c131023140860449021194d431e2578356a133080484c50c5807a0ccc03250c3850e00440a8506f80a641ba81ad0351ace0dc46b850c18bc6028a85fcc2903f633ea85ecfed014542ee0c98ff8a08f15f42bd837306ee411a7f6cfed044942e62418d1aa16f15f42bd837306ee34e47d78d36a16b42d4103820919b942d667b82051a89412e8258d6ea16715f467d8593173542c623b905ca15f12bc53e50ad87e60caa7fccff9036542ae0db8fad044942a636a86bf8d7e148a84bc57d212e0a841538a80a14f15f44f58ad5055a292a84ec0532139429614382b0a1471aa43174d3f867e34fa850c05300d1427e0248086a13b00ec030509b88da1402614c20103ee344a0acc037007230a40ac8c4e886b15f42bd8434a13308246874fe580a64114344861b0362003c0028fe4a08b014c2ea85f920893fa61bd8fe8999b33340db50978afa288c15289d48ca31aac32850959a26095c639500d802a028c80685aea1271a243135091994e0a1c6874caf81ba32ba335c6530cd5423e3448606a10f421c051508b8bca028a83fccf9050e344a838c7430589418e02980b900f6018c35485dca0ab034c08b4fc5850e07027d5c06f03813e5e09b8135188d271e15282be8f731b6c323c6d50c8d1d6635586248bc319f432985e08ea3070c03d86270d12177a3a1c6c70cb1171e2e386808e4b0d2c1d546459f8a1912363c6c90d8d19fe2f580a28bb3325c7f98c7488df1b5433f4223845a0922044c08919c2088c392846f1fe631d402a8d130afa15ec0ad9017005a00bc06f8c3318b201ac05d803f00f6176c2ec86d30da21794316861f0e86) (ReplayFast.packedGroup 6 0xe4c2bf85810a2e15f436a8505174a29fc58bc2a504491b5604d90b500da014c05185e30da2173435f8065068235fa35fc06d00a6028c2f286d30c02000c0a644b18afa15ec6a28d3719f614147d79058892f03641c9857f0b02026c28b806906320e2c6a1857b0afa01a404d83930afe160428b80d906323ebc85a80b3015a01b402984971a8a34e42828b9d179a12bc0eb81d119f5125e034809b072615fc2c0851706320e2c05980ad0af612c40ea81d10316075c34e8cf7092e33ca34ec06d00a6028c2f386c10c2e3fc40d88253212d12c603680530146179436986710c020e4c2bf85810136145c03485b7092e1adc8618d0e892f15f4282859317490c6629b852f1ace122c66840d9872615fc2c0809b0a2e01a403680531a26346c6978cab02de08240518cd90bce1b042fa80d9023a0c64695411d8afa10ec1f483d502390c660b7806d00a6082405185e90d561a1c88c40d980ee3364104816f00da014c2be857b01660e2c0ea8d2b0316164c7fc8ba109b62e9204dc0690136036418c90ab1f8207e480f8ce48633083c15d825300da014c1c7838d19ca358c0fc8171184a028c58b8d0081b3346c1c6901f215632cc67c409b80d2026c2be831901b205bc0b68d431a6e036e8268c7481b301a404d831900da014c2bd80d91a6e337480f81f919f6064c86984f70a062f340ec8cb681b301a404d84d900da014c2be857b03f6028c2f286d30c02125c1438a7d1502054400780db01b212c453d84510aa611ec854869c8963120c8698ce4892f01b40298069013607ec05185e70d82185c18c84971a02424402e8483065a0cf419282d919f9125e2bd820d203e14042369064863301b4029857b015a02cc1c7838d1a86339469b82050146178c2f386d10d8218ac30b831908da13e42818bcd044a075c84b81d104a621ec680431999ca014c82e90648137136403680530afa15ec6898d1b02de3ebc1c6901f1a3e33e483f8cd920f6064c53e8a8121a6028c2588a7b0bca154c369847b0c021a740a886d501b6036435f4069872615f429b852f0afe16042bd8307092e145c034809b0916334482b8cd908ee02768428b9680d30e4c2bf8581092e145c04e830700da014c29b852f216a122c03480a302de35146688d1280d30c1c2978537091642d41c9857f0b02145c19b857d0bc6179c36886c10b9a199430b831907aa10ec6618cd11882016c0344cd18a0a415a034c3d500a633dc620806500d2001409781b104a604aa661c3070a5e14dc245857d1a2633646978d2b1633164c23b8b9a892f027419b857d0af61364661829f041e13f42808497092a2c6c7c08b18998702742be8cc302de350c21d83d519dd330e04e833700da014c2bd8cc31852028c2f185e50bce1b4436986c10b9a1804332861719a20a1c66e911b10f60194034846d04a6001c0978501062602bc1ea8113025631d2008c06d00a630a405185e70d8219942f286d30c02178c36885cd037615f483f874d02a2032c008800301a60c4c03190db18e5330e8338cc320f607e466e4cc3a0ce027419b806d00a615ec051909121aa083484d8cc2a12301b402980a30bce1b0430b85e50da618042f186d10c5617342bd8cd519f6446c032846d0006001427b81510362140c1508224a0cf344c67c90d5041a44b282ccd39095e2e72668c06d00a644ba655c57d0af641fc6978a7d1502137453f42279a560f7c639409d866e0c1c1c985370a5e15fc2c0809d0a2e122c655822702de351482b850519a2344a82bc57d0af62e945ce84e3173133460298cd920ae11dc2dd4227813a065c04e8cab044e06ec036805301460c1c297853709160e4c2bf85810a2e0cdc82c8cd119e6337467b8387050e44341a2910aa0b306ec6558cd119ba44e467b4cd180da014c05185e50da618042f186d10b9a052488d806508ee000c6a2909102a132ae85a91090135089e2bd80b3015a0e4c04e822703a207540eb8031060e01b402980a30bc61b442e68cab072243d46684cab8afa15ec1b14227860e14bc29b848b0afe160428b90671a1d0276059833700a615ec1c78227013a05c46a18cf31a560adc15d82bd04a632ac86f8d0a995702cc056857b03aa07440c581d72029089e1c780b300da014c86582bb04a6089c6798d2b03f2028c58b9132844f089c0dd8cab1f8232ce0ff8cd89957089c05990cb0576094c1c4806d00a6028c2f386c10c2e32ac8738ce6995701b4330c0530146179c36086650bc61b4433b83370af64384236912a844f02cc86582b7057a0e24056833700da014c2bd90d903a2075c8998cb303f2339c655803b00ca17342e886d10d82198431790e1044e06f623681bc9967014c68f8cb305aa00ec03285cd0da2198482c8312a26715ec05980ad066e0adc15e90d903a2075c02980a30bce1b0430b8ff120af02cc15d8253015a415c66c50d980a615ec67c8cd503f2028c88d90d90bc5432e1c480b3066e01b4029912d19ba344c65b81f9219544b619b806d00a615ec83d912d014544168829133226a44dc89d91390b6d44ee69d837f1a6d44e62be82870b262a0289bd1331aee0dfc6b351359a0a0dfc680513387060e346ae5131871e0e0c6ba50af87ea10ea2dbc57d0af6358c6858d831f5e0a1c8578d6e86ab01b46c18d0b0b6e0d546b7512f82a2000c0324d4382de)) (q (ReplayFast.packedGroup 6 0x18ae09880608bd70c4c2dfd00f0b9916de008857d0af63274681905b02b50b0e0b98177190e3fcc652414f80e2198208ec0a308da178c27c86d10a06437204ec05300e216fc870401199c20042048c2c30cba197c35d8f768023004405f80c10122348c2be91031a2634bc69585931986346c04e8f911a2e0d2c8298b1a813b004405f80910182440c6918cc31a360dfc05b834b09320eaa048c011018202fc2be811d0706027468982870e9a336404881d313aa425413e8803024a0374693813718a9024608e83830022030405f809d1a260a1c66c808f0122053a08ec01100d3030405f8d22802301a40cb801100d215ec1b3820f197501a60088069023a42dc892411d8b6e15f47c7862b0afa0474143874d002233cc2f589d503a6095c643827d1006049406e8d7b026e31922f5c2870bd633ca315c11d050e15f40088a79086a17ac0e9817f115117ae04f80a1029f01b4029825310f6186c3448607029d172e0ed89128b6f047400880690afa14ec297857b1a760a1c67585b71aba3ebc6b483732202172c12b826713a916de008806906e20ddc6b490fb1ae9074e84b90a6823b00442be811d1fd2074c18c837906ea3e3c2be857b20950c662be8ff483a70044034857d0af635dc1ba91231f5e35a208ec01101b633ec08e8c3706a20dcc6838d0a823b0ddc87690fb1a15036e1b390d5203e43ba04ecd23205233e2008c09d032e15ec04e820f00d2004406d81f7023a33ac1c184fd0a060adc15e806d00a6445c67981712179047600880db03ee027410782bb04a60adc15e806900da014c2bd887b0c36184c34486d10bd618ac051822502e2140c89884fc81b70274107801100d240ac15d8253056e0af4029857b1a0a01dc7fb81d519d6075c0c581f9202902760348319002201b4029857d0af6047485a80a30bc617942f386d10da61b042e6862b0c0219c430b809d01b6074c69d8d3719ba35147d78d3920ba431c23682d11f2234ca0e9c0690376441485a857d0af60a1c53e88f903a616c62d88cf683a701a418c806d050e054400180cb0afa1d34540805310f6417403082530f3e04bc09290ce81b70274034831900da014c08e90b50146178c36885cd0022036c69d8d372276337467d90d7014e074c7c88d33007a34fc03241d380ee15ec2368ff90696062c0e981d7179a084628183aa81b70274034831900da014c08e90b5014617a435586870bce1b042fa80db19ee43e488c8cf281b70274034831900da014c08e90b50146178c368862b002215f42bd86b7042201dc06d869d015e02cc23685b70d7e1e7c5d084db174a2f3425381d7064a00c40e9479f8afa15ec27184df162e29f235fc5e90d561a1c65f91191ac516de03680530146178c36885cd1ace1afc7c880651aaa0cfc6bf4211813a0474034857d0422343c61b8d01220a0d4402e906f0b6e164c3cf80c901691ade2be857f0b0215ec68285171aee1a74236894d20ad1a7603b80a30bc61b44315857b199a3fe4129818b212e074c0eb821c81b701dc008857b01b50276034831900da014c08e90b50146179c36086170bca1b4c300809d0d3a0a1c66e90b11a891a76036814e813b14bc08e8537060e122c85a80690632004403680530afa15ec04e8cdd19f6351403b8477172e3fe45cd818b09ba0d560e981d717990276034811d063201b402990b5014643dc034811d0d3a14bc29b830709160c640368053216a028c2f386c10c2e178c368862b002215ec1aa86b700ee435c053809d0a062f3411281d7212e074c129818b036102762978537060e122c2be857b129e11dc04e9056929f01a434e830700da014c05185e30da2173486286d5869a0eaa35bc3070afa343c5f6847714f60ab45cd435580d2047434e852f0a6e0c1c245831900da014c85a80a30bca1b4c33880110af602b4059838106aa036e0ea80db03a10d56687835508ee42ca34ec52f0a6e0c1c245857d0afe16042bd8ceb0a2e35dc23b809d173112c602980a30bce1b0430b85e30da218ac2bd887b21a60a9c4c1411d80d2047418cc16f2226350a08ec11d063230a403680530146179436986010962447466e44b18bce1b0430b838300a615ec82e846d092f144427b4319985200440348ceb1a76064c0b7869d03b2331a08ec01100d215ec08e838321a2445467d816f21220cb428884fd014e0eaa08ec01100d215ec6758d051a76081403b820d03aa07440b780db8316075c34e40118022065c00880692056348a008c0691a4601b40298d1302de004469782090146179c2f486c10d5617d434380db1a360dfc6898d2f02de336408e91191a55036e689816f00da014c0088d2f0412028c2f386c10cca01a46978d2319860e044a7401180d2348c1c18d1302de01b4029907b0146179436986010022346c80f907f029d0046689816f00d2348c8688cf900220ce469340698afa14ec297857b00d20d9c050836b06de0da488f86b721560c647d78c3d1a72339c06d8d0686330dac1b4911f21f6356206dc26718fa0366143825713a9026e2be857b209d01a604d8197092e03641c9857f0b02026c28b80690afa0c64258816f02da036c6a144b1813642d406c83930afe160428b806900da014c2bd86d51a8a3374258850519a201dc2368bcd1ff2075c81b46d5813642d403680530146178c368862b01b2) (ReplayFast.packedGroup 6 0x1d40ad80df029e3fcc4898069216a02740448ff30a7614bc133811d02b20dcc1ba8369063235da0acd04900e215f403a815b01be032c0a78ff300a6028c2f386c10bea0564038805303ae425c7f8415980a631cc62a86bf19b104762be807502b6037c0658ff30f6616c2044c011194e1e7c64a8c9d193632440388375011205cc1618c3d18d5022605f807700220224029857b0146178c2f385e90da21b0435585cd0c2e1a1c08e8c6b04ae33340d884db03160d5208ec0bf002230f46528593023a037462485b5026e328208ec011023a4274646411d802230f4652805d025e049c1ea8428813b0c1c0348011216a02747f9811d058613ac1c886b6823b01a485a809d0afa01d40ad80df019600b42978ff3029e0c1c29c8159215e01a485a809d00ea3fcc0a7857d02b600b406580df02b20c1c81a8053068a028c2f386c10bea085403490b5013a3fcc1a2857d00ea056c065853b0a5e099c0a78307206a0474113904903ae0aba1a2c5390a5e0c1c1fc8537091601c46b88c7d1ade0d141ef8790855f0c1c29785370916014c3d58ff1179a11dc84182a11999089e68f909518e6089c038821e823b027403a8ff3029e15f40ad802d0196037c0ac8307206a014c08e86710d7601bc85d41598af602cc0ea85b6813b0c1c2978537091640d4008857d0afe16046538c95193a324423b809d05863e3c28b8c9f221614141578bd2813b11dc0388011192a02fc0298ff9031a3232034c09d00d200442be84b100ea3fcc0ad814f01be253c1068159012a05cc0bb82c318e6311c6388039202e3e3c6418c1f22023e5c0ed834120c50566034809d096201d47f9814f0afa056c06f894f041a032c83d805302b210ec1ea880319aa31bc6278ce700de04c408c85f10bee1b4435585cd0bd210d4051480380d215f404e84b100ea3fcc0a7815b0042037c017907b0af6200c27b90610f69200e034857d02b210ec1ea809d096201d47f9814f02b6037c4a7820d019641ec029846d129a417403781930c36434c34485d50bf210d463e8257023d10d62be83691f1e200a0acc069013a12c403a8ff3029e15f40ad80df129e083483d805311f233540ac8c6f189e33cc0378131086a3faa47cc069013a12c403a8ff3029e15f40ad802101be253c106802f20f625343da898312ca23e24c1c52f0a7242b24b2c19300de014c23690d320ba0dcc30d8c8718ca1a2412b81312089253e83d857b0a02120c67284eb0f6b31ec3da8c5c929b31443da8c70896341ec008857d192a327464d8c91017e12c421d83e918d632840b990f28963004464d901f1926064c0448071192a02fc029857d0af60b0c652904721a612c427b8503179a06fc540409d80d20c1c04e8ff309d6053c2be807502b6037c83d901d041a0474489cce711f331f462f87b584ae04c47f244eb802215f42978539215e0b0a0a7d017185d047616a837100e241ec2be807502b6037c0658ff300a6028c2f185e50bce1b4436986c10b9a16bc2fa8617023a053c10acc6f189e0854864414f8afa01d40ad80df01963fcc0298193002a00e4623825710f504762be807502b6037c7f98c5118e2053c66a409d80d2004464e82d506e2004464a81fb017e324480e820d1926064c04e8ca10afa10ec1ea801100a60ce41898f930f6902760088c91203a0834649819306e201c40fd80bf00a615ec16180a31ff2178c23686d109ee19dc28185111ad6327a034c01100a615f42bd80ad01660d9c1c1838f071a01a4161809d1fe6056c01680df03aa13ac08e8d5918f63174038803902623faa275cc29217e33e208ec0b30af602b42be809d02b600b40ea80df01963fcc008838f05860e0c034836700a641ec275806f0146178c36885cd100604746738c7d029e317a401c06919d631fc631814f826216d208ec36720f600441c782c3070601a4059814e813b00441c782c3070601a41c683670166014c2bd8c95193a327c64d81fb00e2027419b811c8b63014c6448d0f19ee05cc12b90010b611ece2be807502b6037c0658ff300220224029807106ea12bc66a8c5118e204c412b81170bee1aac2f480a30172405c61546bb80220b0c2be807502b6037c0658ff300a6343c6c185b100de3fa42fb86ab0bd21aec05147ab8afa01d40ad80cb1fe600441618c89188233dc12b821f0d7702e435d479f802240823a6c06f043d1ade05980ad002202242be857b070243f41c38c9f1ad2056c257802d03aa3412338c52f0a6e0c1c2458d0b0d6e19c22dbc3670022022402984eb00de028c2f386c10bea16c42578ce718fa1afc62f45b180a6322463486bf19ed13ae1b380b3015a014c2db8cd518e201c412b80a3207625921c8c0b30af602b42be815b005a075406f80cb1fe60044044853b0a5e099c1c8838709d605cc6448c7d095e31c2275d09901820d9c008808900a613ac35b806f0146179c36085f50b62014c23b8c8918d21afe12b87aa89d70c1c2978537091603041b380b3015a014c04e8d7119ce16dc63e8c5f032601bc2754391860e15ec056857d02b600bc1c9836307211aee80b8c4289d7095c09884eb146d1ade687847719a919c66878cd518e2164c12b8a368cc317a43558687084d08260088ca7192211dc183852f0a6e122c10480c107260d9c02982c3072232942c987b30146179c360866521d1)))) (q (q (ReplayFast.packedGroup 6 0xd5605f85b48147064c0fd805b024a04ac00d802f019603740e98dad1cc202fc01c80a30326015c03781771da60fa47668ed1067201942e686d10c26187c43d82ab038d028e6d68039017e064c062806f03f601cc02d90510326015c03786230c421b0436985b30ba2185c2f2801500ca41740518309065a11b41b383251d990d160ad8db71d76051402d812501ba39c401c80cb02970a1c0b780bf00a601bc0a586030d82174403081371e15074e037816f050e074a104d0410c41056e0ad82091df63c8c7638f151b920d14751408780e603140434345868a04d47a9434581a605b40c9806d03f20d140e186270d12181c0a64345817e01b40eb80851cfe0cae2da85cd0da217fc0a6430d80da074a104c15b04123bd47788db71d763a5c037828702de034c186814a863301bc0e3818f1da90c3605f828700de07ec30186050d821aac2e88625038e071400281d700a602143158e70842b0c340b780bf00a60a1c0fd90550be21b442e6805300de411434486272252071a104c15b040a082412b8e911d3e369c74d806d050e064c0e386230c42189c36086d30d1217443168607017e05bc0628215057a0c640c2812f028e16d472e431980da05940a580cf1cb9085605f8205043a075c0428e5d1d6604dc2da4209840a015c1048dad1d863afc74880bf00de064c0b9887b1fca185c09886c11cc2188c04281d703850826102805700da08540b7820500e63c4474d8dbd017e3f9406281311cea059484f415b82b60822186c1351e150b0e166830d07aa11b41b382af9e5e089e02e832a842b0a1c0c981c70c461b0430b887a84133bec7918ec71e2a372471f81f900da064c05f81d1806e06ce0ed875082b706cc0ad8ebb1d86387c75f8057040a01ac0ed875a82b706cc036816f03a205bc036820502b63c4474f82870326034c0e9c151037a071a0adc20502de074c069815b1b7a02fc7f281ef826a3c6a0adc20500ae05bc036828702b5074e102805700da3a6c708828710f6076c84081c4836706cc75d82571d2106ce036816f0366074677a8ef11d2e38a40fd828701a6076c0e0c151038a06f63ac8604836705bc0368057040a095c74f8da71d36384405f8287032600dc0ed81c70c46188436086d30ba2179431680650146088419683670a060e54758816381920eaa0adc87b02a2423c30d414f8ca619d206dc6d10bfd008e011801101b6301a08ec06b0176077c020807a81b700445fe80712016057480b8ff3002215f45fc8be720f22f845f281fb00aa05cc01f80db00f6176c36985e5029e028c60583731f1e304a06dc01103ae076c8248bf4813731dc0e34023804600445f44023804602260088bfc80470044603801117e201b40b7907b004615f404d8f8f0afe160428b808906ea058c06d805706ea15f47c780110a7614bc8188c0b014614142f386c10cca04741338be704ae277c1528a40823b00442be8f8f1816015c1ba8c3d18060b5423b8315066a303a06dc01117e240c4605805701b3028c2828fec81370044603809b00460044044816318260dd483d816f0a7614bc2c981d304ce0514036801101b203140c2816517ca109c067868b029a194c30440d98afa1e7483c86610145026e011808900220364609859304da026c0a2857d10a2017400885830a4e14ec09280dd17ca094407989be8113004460b406980ae06ca011c5810b0615ec0348077041a07440ea81f3018a008c0dd907b02de01b406d80b507060e348348163041a15ec03b81d103ae00445f890310d3a06f45e640698022301c08e815b02c607bc064907b02de01b40088bf10112015c0c98069028a1b4c30a864f03821a440e941c180b601cc143816f00da0af48528253024a006c06581510c0a1aac312896d038107be14385830b0207bc008857d0b962f820b1c01117f1056e0088bf482b317a4051414f86d216b208ed07b02de01b40088bf118162fd45fc805701860da414381930146179436986010c4207040eb81db17c202145f280cf0295026e008857d17e22f9c60b8c1304ae026a06fc381016903662978537091600442be8bf1182e300c58c8c12813b15f42978539215d026e2c98a22811314ec2978267002215f45f88be701b22ff2034c601002244745fe4011802240e48048011802215f42bd8069192e01d40ad802f01120d8c69c408980d23374038801100d2176464b857d00ea056c06f8c590262053c0b185b50b9e1b4c2ed901700fa30ca034c57b0afa01a47d7801100a60224047809f05860e1c21d911109d60f5416682db1fe6326464d8d4d007a17ac0324089a0f615ec2be80691f5e01e41a880110112026c64d8ce5017e3fcc0ad80df0f690226034907b011215ec2be8faf00f214ec2978539013a3fcc0ad8267005e0d941c8837d070e31fc6758d771aea0fe412b859307be286a04ed07b01120d440088053194e325464885c106f202fc04e911105b63264199911b0b76002c0d9409d80220df41c38209193d02262bd857d1f5e0044029838921aa444401782db1fc6326464a8c9b192240cc649803d066602fc03285cd0da2178c30980a320ba0dac2368497193d01a604e8069002215f42bf8581216a022403a8ff32016056c06f811d02e60b0c6398c8918f60e2c21b8f8f02f6145c63f8c830a0a3e5c41e411d80d2027485a80890afa) (q (ReplayFast.packedGroup 6 0x3a4409880cd0c420d542e685cf18da17bc0e3847501e919461958eba8c9f0d9c1b780b5041e3cea31dc20f09fd07460c99013036706c4020c253056500fe020803f0656028c0d9819303a218ec0a18e11026a392231dc19303a2188471241b38146010401f832b0326074470081b304a613247ff85d506aa04c41318e1083a302fc0fb806f03a1010601f832b0146010409780c5058e06140b281ed0c7604c409b8eb28c9b1aa4032463b9cba04d474542a3871a0b641924041808218ea144c289054603d2320c16d01a60532020c1470081188605f81f703b2188231dc0c5058e06140b28040876f15242a282828083064c02b81f700de01040ec8e6b019e0d5401c85cd0b9e404c63684eb0bde06c483981c708a603d42ad8289054728ec1db85230c65010605f819303ee18840e18e6b0c461aa41aa403f807e010405d8d86808307dc6c381db008236c201fc03f0146074c6cb82c71bca04cc6d381ed84c60ad201fc03f0176361c01f832b0146064c02b81f71b6207642fa81c30c4625bc0d8825303da074c6cb41ed83ee36c40ec81c30c46179c81e846d0186378c047806f019e011429c81a5059a090c0f681451b4e04641ea830f1bb60dfc11341ed858e02dc14184a509520eac0f4c0b30565021626781ea807f0cac042819300ae07dc0378d8703b617d40e1846d0c46424c81e896f0bbe06c4129803f0282369c0b680d3023219fc1ea831106ce376c11382cd05b214ec0218dd4807f361c6cb803f00f506a60f6858f03d1021619581a9032601bc062808502ca075c15182bd028e06120d4c32b1b2e06a40ec8db08353033c0c981f7038617d46d8819303ee188c4b781b10ab6179c849805700de06a2315c4c9200a131a0d4c0450a7606940d48453048a0bc423183b7078518a616c83008c4f031c1d54621831e00ec0e190e500c1184e03781d9031e0a8a195c32b0c25187e1bb83d70625184e71486131da9186e4a980608c2f439403246138176076c0fb80418082063c0e190930bbe01ea307c5e305810cae0d9832b01450b7e16f82dd0a850cae129826303a63a5c7388db7017e04c401c806112a6131a10ac20f057106ce7ee80a2829718f431940a38146052c0d98ec31e223c8c0c98201050e094c10a431983f20ac605d804103be183a0d9c0a3029606cc1588e311b7a00dc05d832b06321852308c1df00f50cae0fc82530362063476b43199fde01f2158c14b0146094c158814b03663afc6de81d31cea0d94067832b1e29074e02481d28367052c051819303f2094c18c84c90c2a417c0d981c28633094c0c981f90992185482f81c703860a1c0ec8eb885633c8c7618f1104020a1c0c98215838e188c4b781b0838b41ac18a414b9d763bec7788ef5050e08040a58e2903b602ec0e290930bbe01fc6db414b9df63bc477a80a304a636dc75d82151d2e051475d816f050e0ac40a581651ce10ac60628201030a0c6415e86250ca20ac20a5c0391d76033c0a542a383ee0a8a307c06b2085183602b8ff88c13015c666460780ba3e8a2ddc0590b750fc61f883f28c0b0b847d2460180de3f122ffc071218d10ae1bd842a8bef0dac871407f80d601fa2fac1ff21190196029806480c3014c030406780a6019a031c05300c506c602b81b0838701bc0e1414d80da05320a8c06d02a10c5e02c8316862b016418a407b80d601ea189c05906250c6e02c831a836b015c0da41b980ae06e20dbc057036d047e02a811e8233015408c411b80aa046a08bc055022d0d4e038835280fb01ac03e41c780de071a1abc07106ad071603781c48be31b2434f45eb8d9219022f4c6c90d2514e636085388bcf1b0430745e58da24302275c6d109d5178e32f865c8bb7197c32645d98cbe18ea2e8c68d0d01172e35c86a68b831ae435045bd8d7219ba2dcc6b90d29148e36c85228b6f1b6434d45b58ca61aba2d9c6530d1516c6329867c8b5f1a2435645ad8d1218422d5c6ab0d0d149e36985268aff1b4c30645238d7a148a00ac5bd002914ee2dc80148a7316cc00a45278b5e0052275c5ab0029132602b9126898f034c02a9018898b01dc7db435d80f20d72128c54904a10d7e03c835e898715ec26141d580ee07520e7c077039d10662be8418898315ec263441b8afa106a20ec57d0839105e2be8416864b0174192412580b60492095c05b025504b602d812c811701cc045412980b604a2093c05b024d11ae2a3846a896315ec26244978af6132221bc57b0981055603a8154883f15f420f432780ba0c9a194c05d06510c8e02e83228287050c657443585c23e72213c01118250e560088c0e8723004460343638022300a0e9c165010d056e1078ffc8147056c05181d31df50a8e15181c283a7050473f8ec71b923c8c05f8f15032601b40fc8f53026e16d42e686d10c3e070c0d9c1d91dbd028e0ad80a303660e420e0c05b072906ce1b1814103f601bc0e08e611d7636b470f8039032602fc0d941c1828207ec02d816f050e07040e98395828a04920e9c1fb0326074a0e0c06f1c5239c40ed80cf0381050602d8141200d028e0ad80a307233b0c77a8f11040a064c02d8145024a074e06581d28147056c05183639d7e36f40a283631de10d9609b8f1a86c7016c09280dd1cea032c78d8137065702fc0b7806d06550d1635c86288147056c1a281450145) (ReplayFast.packedGroup 6 0xce419b8e8c99770cb465d8333067232fa661c64f075532fe012801705fa3a1265dcd9b0662364c641c32d0a7b009400b82fc88f3148c36144739b360cd46cc40d78a7a14c41fa40d583f20144845867f18ba149c7ff847908e6035406b81b10a46320c361856f0e0132de10290f0996701a41298c72995f3c340fc80a5025e061c0c48165057a0ac47274cab9ec22fc47b24ca5865a31ba650c54b0b29327e16381889933063462e4c97804a005c26882fe992b0a947eb4c8d85aa0d4a4b2c16d12c9322631a8246990f11242314be797ce15d2234c46905fd19d600980050ce9320e087810b201931fe26a859098fb017419a83411b6931c61408c7098f71a9c35c4c7780ba37b423b8dde98eb428c1104c7380ba016c75a8f6704ae11dc7aa82151ee531c613f80a503111d9602d87651b3e04dc72b4765826a04cc6c744038dee1e2c201876498d7017402d8deb1b560f6c6f0473d84de1cf41638c6a823f06e4802811e98df02c405283a898d7016c6d582571b9d31a615f8c658bc61b82631c635049130a661486e697e302c40528bf098bf174c33383370626001c0314c5d83f218322ddc5bb00d131661678331062531560c68c51840e01a2627c315014201a2326c3970c9a19e2624cf9f0649311e1c683249887116c24b4c4185b60d72208c4111fc130f602a81750cfd30de0ff81b898671a542ba4c2f888a1d6c7c14887871212ec174835e8f8b221c07987c4985303cc3824c258d8a3e142314c1f889611445ad4c178ad2150a609c5a71f51303e1798c0b8896118a603c56907dd1676225859d0965300e26d845109652ff617b82f900651ad615382c08bd317a435a46a78d4e1a625fcc07300ee13540f84bf580f201d420d4bf18a220eba5f6cf7d0b2d28ee0d08a3a97d313642cb4be78d8a18d41114be5881603cc7e94be188ca2e962dc8638974301cc03a816a97330ab47c047078d8a18d451d46e98dd203cc383455d8aba3ef25cbc5cb0c952c662258464950315445404b179f721b722e4c5c904b92a0612e85730b9317243674a7b80f201d41dc841c829715441188249029609721f0c5eb0cb20b020cec5190a3a0f820cdc19b033a150a4dfc06f03ee19fa4c1c37105aa0c6c331835689d7015c0c684ea861f0b64187496d86ea0b5423b831a92cb034c360494f820e443a4a6c07106e61792489c20502ee41d247cc18d034921ee2a985968daf1b5c361485188ce200e7c385708eb7016c3ad47b58d1612d23d9c5090f571714365479f8d2a3de23cece05026a37ba3c8c35d092d1d6e02e83f68eb303240628e028ea300dc03e46d988ee383a30dc0d302da186c08c46d380ee082c05a46d1817e0182364c5270b9d1b0602a90b8841307dc10e82091f551afe0fb818f03b2070a35ec0e502591ab61c286ac8567082c15946378c6e196235dc2ad1fb51ae62248464820f0ee420c4101820e006c08046b789ba165a357c4cb0b211ab617083248b3b118c2f486a4860b16742c842fb85f6007c18246ab80960b6c17e46a78bb2091a147c2a5051d1a862d185908d3f08ac153825c8c93192431b82228d3b108420c469b88aa10da2d2c6c50ae511662d2859088af116422b8032896f01c403784b68d2b1d0c160469382fa02d20f0c21703c11a4611682908d1b01c403784b88d171b1c35244b9889612e2344c0570cd241b47ff9075001601a2343c07106ea1792340c04b203519f606080b9017e38e233ac3150ce316fc03240df8192037a337c45b086d19963308f33067e3ca2330c33306723cb232fce4d08ee3902219c4330cbb0ee420b465381ca0552328c17304ae045a315c3b9085a105a043c4cd010d17be0aa815701da105a244c04b205d121e01d806485cb121c244854285c70b9417185428bbf19ac189409b80de0804143809a8a7716b429d44758b5610a2229c37f06490e461ec811886cb063484e87d703610cae1c58226861f0d2419242c3887e06220d9c1ff032601bc02b907512de06ca144c05b016907be143816f02a107a627f84fd08b613020adc2cf0625050e02d815a81eb0e3c31d40a3841e3e6a043c455098101fe7b7837b1ed900fe0518087007e3bd47888ec31c6e370405c803700fe39e40a18e9f02da07a409a8f3880ff01fc09b8f3880ff033c01b80b9032601b40ff805700c217342e7901318da13ac2f784c920e6070c0e3855b08a60774144407b845a0a2a01fc0f503f2021c01f8ebf1c3e064c0ed80bb0386424c2ef807f1b5900fe04380a3007e38c46de807b03de3a6c0a183651ce901ee6de8037017601842e78fef00f6077c76b40f59d760cac778408781460e4407a8ef5010e3702157c37f064507a603680d303fe064c02b80610b9a409c80985e509d604641619072810f3b0c7888fdf03a63a7c73c8131007201b40b6847501a60b1c0ff819300ae18ac129808700ce1734813901303a213ac08c907301660b341ea830f08da0aba043c2c71a3a0cb4043816903d2194a043c08700961942329c64f0c4d194679c833f1e55193e28a85130b2111d616380c500e63cdc06081ff00ae01842e681d10bca02bc32740f5814603d47788dbd08ea074c73a4621883a10ea23acebf019e3f7c74d816d02620d542e680db029907b605382b681eb19440c981f701460a7c01f8dad058e074c73081ed0072))) (q (q (ReplayFast.packedGroup 6 0x6341638cb28007320c0c4843f0eb600440b3813100820ccc19c8f031ec6000c3304189865a02c405283a90022059c0988041066e0ccc19c832d1ec21bdc7868025002e0c0413e827109261cfc63987a282cf01040b38331066a06246418dd6831300440b3813300820f6c0c482b9087e05ec3ad870e857331c420387a48313017402d86f507ee10fc37b41678082059c6f3832f190637620b3c32d016202940208167075210fc3ad8deb07be1bd40bd870e82cf0104008832d014a04bc6418dd9065e379c0b38189087e1d6c6f583df0ee5059e0b38c6e8083320c02042b183be06340fc82b10c220af42ee85e712de23e40d8824304a60a0a020c2b900220174020831886c7085c1624041865a02c40528bf10081059e0c1817f04ee30a2020cca500ba0d8c0b38703008102be0fc8700808301741b1832d015e016c332816707223ab47838131019a0d542e690270ca23d34637844302c23b3c02084c68723017419680b1014a016c09b833f1d4e3c0406683550b9a409c1d4805d00b63a9c1b18443087e05847af8ecb02e20e4218cc31906820cfc7ad43199eba0cf47b3430982e632da15cc05d0022377c1968025002e01741e78cc682c300840b0815484b310942d985fa832f094c3044169831a06c207ec1bf1ee9035626f847a813b171c2ba405f89be0a9c43d4011813a10843ad805b002211cc02f80fd06ee03546e18de71b5236e406181f907be1b9461e8db31ffe06340d8825304ae37340b482b9088905a60528147193d035607e84210eb60cb41eb80d5028e100a06ac75b01a903f602e84210eb6016c6ef8da507b21e2c06ac4450af2051c3cb840d0de9017e210875b00ba016c02f80d506823aac09a83d9028e1bd206ac05d18fa108402d8f671e663ab4060836d03f205d4668803b0632029402e8051088a169c0a3818502ca390c03581df210d017e210875b00b60ddc19c83371e1a3ad479e817507be02fc0018eed0dca04bc02f818d195e317422283090af20352008c32d0162029402d8197002203f419983390e7a05a421e8e5e82d3027407e83df065a065c0088ca506660ce412c873d08421d6c05284691cf63a140018c97025e1c0c0c28e6d08860a6c0b4872103be3812234c32d06720ccc39e80110162029421e42598e7a02c4052843d1ce503f60cb8011065a02c4052805d01fa39bc671843c81fb065c008832d0162029402e805b01fa31e421e8e5a81fb065c008832d0162029402e82591cee199468c80fd192e164428a83aa84b3065c008832d0162029402e8259026a3a246af843c84b307e40cb80bf013a05d465284210eb63f94878825304b2095423483d90dea0a0413c87970f361cb2234c011065a01747448d5f1e9a03f415c85910a26336215cc0af0b4e0ae2001c37700a205d41ef86e5017e07e42f286c10b9a000c030419788d203f4058802519ba14440a38c770c9e44440cb802288d30274210875b065a02c4052805d00b636546c58d9b07be0cc46c983ab1b1e01746ca8025002e144417f8d9d091a11a2381c5a705921642239c05d08e632fc666447380ba11cc6ca446988ee1e3a0b3cd5f067e351a04eccbb0f42027423480fd02cd119e0c9860c884f06841258ba508cd059e196833306721cf4213870302cd1cf639e8d4a8e07004419680b1014a330a0b3c33906660cdc008832d004a005c6b981671ec111a665d87a1013a109c008832d00ba009400b870319ce0cfc1a08f5b1ab611a2673c05d00220cb401280171ece357c19e84691eb933960ff9072992f02c40528c9707551c0e04e87a1197610fc3814cd9814a336266ec0a5065a336605883aa99ab06ec7ba470380220cb405880a500ba3dac6b083411ed210f607e8cc2884f0174213870319aa10f479a4cd580ba3cc41a08f328e070cdc19c8f3f087a3cf2213c5a3065a02c40528427066e0ce422083ab1ee1109e02e84271e1210f463e442799aa07e466c80bf00ba3ba409a8341084e1c060b990f0884f167c2d380af00ba109c15c870319c209c4380470384e21c0a66ac1f919b202fc2d380af00ba335409a834106ca094c12b82b9084d336602e805b1d5a3abc1a0843d1d5533562208f6a884f3d2c21e8f4e813b1e8465d832d00ba109c04e8cd519ba377c6ee833b1ba6110402e8c0119b13376213809d065a009400b8cdd181a379c1978dd9088211a266ec427013a0cb419a83311bae110466e4ce18dae308266ecc0919b3009400b846981fa059e234859081fb051c0108017049e059c07e4cd599761e8421f8426998f0bf46e9462d8afe18b2655c4d30b210276058805d00b60272635cfd11f7d1cf601280170a8e0c02213c05d1bc237ac19a8de918d61d6c6dd842718220cb405880a5028e1bd420687970e7a06140b38cc298ef008400b8549020506760ce847a97e3144c1d547a199aa31c43d2832d016202942038cab1b72320c6ec832f05e6379c3d083af17e2123463b87a2995731c43d2840719aa0cb4012801705fa0ccc19b832d016202947b08f031956331c1d74cd598e21e9419680b1014a017464184071bbe3d7419e82f31ece1e8424f83ae8633029402e8147030e06240b282bd0632390a63ec05d1e0e31f47824cd19dd20d047734ccd9d0e0d047444cbb80ba32ec6ca832d1d120cfc29e8e82998f11dc24c87a2997f) (ReplayFast.packedGroup 6 0x20604081f2997f0a9465f4d6980ea01e420e423d847a35a26bbc2a513111fb615287ec886710cc05a4103809a040a689cd7715f50bae1dd82ea970f15a468944f789ee2e1a6c1c3fd080e2a9a4b3c42d020d008e4b380229aff076415f44f389e6130a5c6c1d900f51c0e2b2870285b701e416d41dd8afa2e320edc1db1e2638ec0ee8eda83b7076c0ec81df1c65076e71381db1db135ee15382a511f92e3611e8c16930b0a844c2415382a62e3260bc3b9182d17fe02185fe85b70b6c01940cd819a0462173c2e706b9140610785009ad735ac4bb469f8aae1a7a6bbcaa30542290a67ec2a5058131461e0815318a233f420e4c51882e10641af81531f3d259e62889668b93152c2e48fca9acf359c7404b138ace08f42a149e193c22c4a6bac2a5139d35c61508a9c9adf29640df8af49ad72f6c0df8aa29ad315a4381423f847208ec019423d847a08fc01943a987020ea2589ca57055a27da410cb1310410ef62b483bd047e150a5decd691779274e15282a713a52b7656e8407155135a62038b249acf359c752480d854220326b3c1311b99278615382a513c1038e152874481c3038407185429ac7133c6aec29b03d5026e0c9809a9ab70a943684b8d878210625c3c54d170d25ee4bd82ad130d2c4e1fe840b102520be417840907fe2c4a564c87107fe2e32410cac907fe20826acc4dd054e3e026aac40708161f42415c407081620aa697c0271a5d35361fe840b0fa92c3e20383fd1265213620383fd161d20be41783fb1099251e4a383ff0fc1350e09283f49a7f152c2a88a409a77112c2594d3999d615ba69bc2a7057d34ce26e87b31f9534be00c810317411c0626d870092e725cc0d089c88e7f3e1439f4d2b842e32fa668cc650b2d1a9e1b08cd088bf1a9c232445d8aca150c22e845e8daf152c36b4d2783f6030c7f84bed8bc20e5a008c1f7002116962a885a4963315bc7c38b189087102c1fe88428d632fb43584d0582b216ac2124c69842e31a2387c70f1a0a2eea3dbc22b0f6d34760d08d1c8deb1bd4691c44b0969024610b80909a3f0b0431bc637049134761158c7a89af135c2c84d1b8092040a68bc5c50cb5344e1dd85429a1f137465b4d0b89ba244a683c2170a11341626d8bb09a0703cc125483581e620d2680c4dd0dcb1b946504cfd870e0d7a65dc4dd197533ee36585c108f933e626c8421194133de26e850699e7007401882fc96472c8c42b4829880e102c41447b58f6a15c2591c4091645027604e83d299df08ac2a8825a8de3000c3784ceb8a9615442a68a3699cf0e1c6634cdd88a2136c25a4b0d99ba10142068b0c99bb20a4200884299b315442a789e899a33ebc1fc4ccd842e0afa663c2db06bd330e26e8ca0997f31a42cb4cbb842e32de3d98c209967137c2834caf83b21422655c1a10a963084644cf890d8a147c64446a78a361a9a1fcc12507f1329e7c3856e994b013417f4c9f845e092264ec4511925317e2718c5f1ff621ea2e1c5c30ae1200e4018c0a993731744b345a5845642a42d24c93861610046498572992f16dc3614c938d96170423d4c91889215347c44c838456156c2914c7d88a2138c3804c798772301a4cfc1a1133e3de263bc565063a0fba5f0cbe118dd31ce2a6857098e30684637c22b048d2dde1fe8b7698bf114427184b298bb0df42224c5186fa0e2428b4c3d86fa0d7a61bc2e1070a0d7a612c4e310f52fe630786e0933f08ac4cf455f8abe122a5f8c56509152ebe14981f2965b0a843cf4b2b80061dba594c2a70f3d1dae001876a964f00b401781d50166443a590c02f003e040a58fc5450b3e16424dfd0710ae5244e2ab82a70b2d23e62d384450726141a15cc4510a9a0ae23d2c2a518423eec03d47a384463f3c61045558a9a155460147a18e7a1b9637286dc8f2f101c58f478b880e2c823b9c4df1fcd1cfe35985068e7b154c26f85948e5b15841f7472189ba138c594470f89ba138c5d74703877a150a182c54506091b5e36b85728e030c2c23d448d891a2cb237bc4dd1fcd1bd62e586df0b2d1b963638c208da3137c43d46bb855a40b434dc7b90b2d13f610684fc8c9b030432646918aae1aea04dc16f013503562a980d48ceb030462f466580ae244a1f1c54f07c519860b881508c0300ec47c45ff817a01f2100c2010c0115e61ba85fe885705dc215435386d20d4a29bc2a71f8d14be036857b0afa01c464e8faf193601bc6498c9121aa329c29b852f0af11946266869a8c9f0a5c5fc46118932129c19245dd88ee144a2e3c06d00de1a422ddc38f041a02d22bcc47709161e020f1c1a103c5155634585728a7b0b3c18b4515818e022a27dc389041a12fc27d45138cea16ea27cc193186d0f8e1fe83b507c513de2ac854f0aaa2f52263c48d1656136c598448d89be1374593441181da104223cc18d040a06c222fc45f0065059e2a5816686a70b441a944738906311a234c0ed082a3f82221c29b0b4632aa21ec0390da1100e27b80b309f10e462bf861486cb19e41cb4187830e304c0c243198a9a11246128570857311e42b8404188ee3142001c0030082016c15c83390666320c75442b980b60cb46d483310a7a368a0c4c419221d059e7e6859480233eac84989be800701040b383370672000c0088f3d1e1a04c406680bf06aa07e42e69027202619447768f5506ca)) (q (ReplayFast.packedGroup 6 0x37f20e3c5931e5634ec25681c6832f13c4017832b1bfe37d423b805701ca37c40368f2b02de41d4354906d032e04ac0978ec31e0a36120cbcdf508ee03946f8806d1e5605bc0cb44f181ce03941bd837906ea381c6ff8e0101de3782157ce091bea015c072802f0042009c23686250a6215942b3812b038e13c41b3837b06de0de47038e031bfe10e47c182ae89e312b42368e091be205bc0368f2b005a19fc2d784f10b26381c79783871cde125c26781ce9e5f008401380b5030210e20e3c0e51be205bc6fa8f2b005a071a312c46d1c1203946f8816f1bea03a40738f2b005a306c60c854308b6071e0ea8df703260a1c31281c7095e3804233802f06ce0d7a312c0cb0c4a40940a84efb9df60d5a795cdf51e5307e46fc494f871212ec4a74f239fbe1e7278ac145024d2c4e029805d06da3c4460d8c1920ea179435486771b2a3c54097879d00f20b841c285331a0a0f541138f230256120400d83c116253c8e0298f1120ea341435483d91b2a37bc09781269e2b3c447008369072d3c4e2d883969e2303046c24f09861e37f2782c063000e0c52769c32f02b52ef64a990a08337066c0ea4bb58f3a36123cbc0bf1b09199e29e8dfc89d316ac33341b987b2381208fc38d044d003e1438150801305cc02a8257001241d410f896f001e06e2004c0090016047a24ac505018607d41058df51bee37cc6728fad1da50ebe70480b3014e0dbc1bc837b06ea380c6ff8e071c020c7c18e8e05092a116c2798791085a0eba24ac31d1f5e10b47cc8495177a13a43cb8bb48faf1f5c0324f01824a37ba763cec71b093bee25681d49deb0dac1b4836f1bfe380470484831bc13bc63eb81b69dcf0d2c1574edf83621f5c8504ec79daa37e4061803b00ca17348078ec71c120e3c1c48e071c023b446dd4edb9d6a11dc3348fff18a93b661ed8e049daf03040324ed5866a3812769c1d904413b461eb8e049d9f015c2f6860d029e004c1ab446780de119a766c47706f241b44b78315179b004c02044c58186081c19b85dc831707e402b860d179a062c0c981d7098a37da765cdef0f3a43c2763cdf903fa030c19b85dd1be93b0e6c28ebb8672381275cc1c101ca37c40b78fdd1bf53ad623b82cf06f20c6a758c3d507d210ac7034473869211ca591cb231bb20cdc7b04b23865e0ccc6f3482990522c8a72bce5715320a8451b4eaf94622b9c1508a909af735ec4f782ad149d35ee15382a513b135d672b82a7054a276a689c9ed11fe2434156892e93db35ec48582a1123d20363f6880d10451fb63f687fa93c3278468949d793ae27b4526c2ad14991f663ec895890ef0fb42a147bd8f7a03cc43b48898be6417c10047ef879a2f8a2f0c5e1073118a602586288f8f1f1c07988888fdb1fb43f749d7854a0a9c4eb4acb854e35d253bca7714360a845654eab80061d82719c2171c6531967bc8fbb1ee9310e06182088b0f319429b41f180e601dc2c3858903e112c603c8077188507a60f484b08c6f08b431b4031806200bc120430589a60c12653cca71815021e03b8079010d39ee14b81ea99a30a946688cfc939315142a48e7b13913a9e06080bf1a4106560c68195048d3a8e0c681b49d3f147c12343c38786118a6a4c33f0682352274dc18d1d2f07e40344e9186720bec6a34e8d8892320a066c17301993a2e0608d949d0f151c17d4e838aa2361a73fc647205918a62a3862897430bec5ff488b81e6222a374c0f10b1a15245d086e890ab102c42a4e7b81e621c206cc0c301b139e62b382668f6b114426d87b49cef41dc7ba4e758342117a738c0bf213908f611e80329cdf0e3c1c3866e9cd70ee41734da580a63692493c92f124e1b444954da580aa01646d241f7817e07dc0c7803b03b2087431681a49cc3014c05f81f702b1397e2be85909cbb303c2038ca69cb70ab4118828a9b17137425a44f388b613ca5c2c077041a362a433cb8507fe219a72bcaef14a20ab44f845dd86f2177271cc0b900c90ca61bf83289c673dd41508fc898cb319435a4e27819211120e2c379059e0cc40e2450b8f56142a712c0d3023138660cd81ce998f0df46634e1184620a32707c06f00da386206cc1fd01b108260c781d904110b7e018802f04820b7a6f6c06f03ee07647f84de98536133c58f4de381ca049a6f0c38505c2089a006c00d1bb7004c3064db5899a36d269dc37b09e1097e02a805704bd322628383531a75318e06e812898bb03cc631442f885e317420b445f9912146422f4c89991215c263ac0bf18ea01926eac5410a6a0fca3ecc40b0fb1251e6a689468d0b10940a690110d09373e26f8b988bd3141c2f484629b932a0c1568a249a4f0db40bb8d269b830d6c20b466d8da219b435c4d978b96365a58bc557162e3f1a6dec053219931661bb8c589b770dc416a831289fb12fc27e4db7818e0df480d801f06b936d622a84c29b6302fc0324dad8ba6018a6d5c5371b4f319467e4da3835e11f26cfc379031a07126cec22d0519059e23b81669b37052481647ab8f5615c2364c6c900c9366611882a104b5365e83b8d228ceb0dac33a44f3899613ca158c0b9056107460ff81d0838b11dc0e280409b2b0cf401e80628c3318642e98061000a01a24b2c06d12c9364e0268fb101fd363e14b85909b1703247fe4d878d2a15c231bc63719f91e5e426842d0f2d) (ReplayFast.packedGroup 6 0xdfc7038e011c0605d40388f1102362ed4360411b801e37bc1c581b91c0d039e0078def1e56032c073836707160e141bf8e071c02380c0ba80711e2206e410f40e79b0a37e43cb802f01ce0c942368323001e3cac3ce811b02973e9c30c8df481cf37d46c280e71f4e174c2fc8fff065a3cac6fc81179b6200140d840e7865a003c6f780e7011e027c0b68df101d603b46c28df50236045c08fc34b1c05046e0078def01960f543ce811a822f37e4795802f18363064113846d05ca06dc704861d0a0a03a62d8839a81cf003c6f780cb176a045a072c60312de064c04dc2570361003e00780e71c1237d404d820d1bee37e41078dfb0992094c0728df1050e1e5c6f981a903b227b4104409b801e039c70480e51be2083c6fd820d1bee0a1c04d80cb01d21852073c0e71bf103a6808815081cf37d43cb811f1c0e0dec6c2809b00ae03946f8806d1e5641d4836867f1ffe039c6ff847700821824009800504a60c6c7f583d5025e04aa073c09b01ca37c40368f2b001e02cc07480e7005e306c60c812302870cb43034123a23636f4236803d1e11047e017811f06de0de470181231bfd047e3cb8d850136015c0728df100da3cac83a800f016600bc08f8dff1d763b3208fc3e9044e0c8c236832d2235026e00780b3014e03946f880e901ce3cac0178021004e023c0b8816f1c0e37ec0518e091b0a37d404d8dff01df3aec2ee409b98363064077400f81ca37c407480e7005e306c60c809b028637fc00781711c0e03be1f48fa1044d003e0138021013602d43ac811f1c1237e4282836f016e003c6fd8df501ca37c403680ef0315048e1f48ee681df050c6ff81231c02026c0728df100da039c795802f08da378419280ef065a0c3c1a58e051c0e37f47018b131b09050e08f8e09004e008404d80b51bea3cac05b87591daa17746c24123801e37ec0a181230575050e0a18dff023e38241ba8351004e008404d80b5016e003c6fd8df501ca37c40748f2b005e089c236814b0c42381a0a1c11f1c1237d423b8188823f009c010809b016a003c6fd8df501ca03a4073802f183630640cb81b31c0207540a183a50a8612f415d8df704a6048c26486152242047a0a1c00f028637ea0eacc191836039c074800f1bf6065c0d98e0108da0b940c48dfe836712ec0a18542832f026c0078dfb01d2039c0178c1b1832140423682e51bfe06241af8e008313009c010809b016a02dc6fa8f2b06e21d6476a85131b09052e036817121d6182208fc4ad08b60d5c08f82d51bfd050e13282ba813737d40e3809b1bee064c1b3800f1bf6015c0728df100da03a40848f2b0196050c6ff838b070a0e34703841f1c0238240b88687095e19fc2f681970b9a0c340d98fff029e13240c48277094226ec0a58b9e8287050c7018df5038e026c6fb836700ae03946f8806d1e56032c0ea8e09071e381c0b8900283ab064c1b380e51be23cac02084770c3a119c335817103aa381c16a83871c01050e0e3809b1bee0d9c054800f1bf637d40728df11e56009c1bf8143070237fc7048e0708ee05c423341c79b0a02fc6fc409b801e37ec04d82631d71026e1b38df500ae03946f8806d1e5619fc83a85ed1ffe41b40a7809b1c12071c1c2837d1bfe380c23b8bcd03ab0d9c76a8314838f03946f8806d1e560d9c6fa80570bda053c04d800f1bf600b40ea81979c020d9c0368f2b00ae17b40a790750d5212b4328818986ce00bc00d835705a237f417f832d1b0a3c8c850409b86ce00b41c683891bfe380416a8efa801f37d402b80e51be201b479580cb005a05bc0cb81c7064e40940078367071a0e3c1c485ed1bfe381c700814f0cc20b5414382af06ad003e1939025032e071c0728df102de37d403680e901ce3cac0168c1b1832026c23682e51bfe003c6fb81d5031212b425f8e071c020ddc767400f82de032c007418983aa12f425f8543083a0faa04dc027004202d41939025032e071c0728df102de37d407480e7019600bc01683a50312380404d843a831300bc0cb8189085637fc0e380e51be201b4795816f1bea015c07380e9004e008405a83a50bda053c1939025019600b416a83ed087707540078df687db12b41ab43eb87d610ea0c4c197038e03946f8806d1e5605bc6fa8057005e039c0748027004202d41d285ed029e0c9c81280cb005a306c60c8e070312380433082871bee075425e84ad0a860d5c16a8dff07da047a0c4cdf10312026e02b84ad097e026c6fb43a5983630641d28e0706ee0dcc6ff8e01023e253c43b43a5983630642158dff06d6380c1d283711c010e9627f83a5110e150c1f5843888570fa408f4327832e071c0728df102de37d402b806d01d2039c7958021004e306c60c815906ce02d41938e0708560dac1b48dff1c020fa41728de08857065c0728df102de01b47958df500ae071c0ac802700420d9c1a9c75901690cae25f81d4864f0db43ac41c78042009c05b8f11016a0e0c70141979bea00840138e09032e02dc78880b51c060dfc1c0837d1bfe381c7008ed1038d0abe25681d51bed071e4b684e90855065e70480e51be205bc6fa805700da3cac15784f102b241d42d5906d032e0f547588dff08ee376c18d419781ca37c40368f2b02de37d402b84f10bda053c33f85af005e065c70381c708ee37fc6f083271dce38041a48e0306a6))))) (q (q (q (ReplayFast.packedGroup 6 0xae6fc8df503f21e5c0048e0100e2361400780071bfe0dfc091846d0056381206fc00f1bf237d40fc8d850f2e014c000860d0c12001412982571fd6037c6f740ed9bf60dfc0b981771bde381c1f4843f0871027e003834b1bfd00260038dff0146001c6ff846d0696382404f8dfb000e37fc21a800f1bf21e5c6fa81f907aa00246f783e705c20dfc6c28c1b1832181c07686190b563ac2076c001025e0984092409f800e37fc1bf805d1b0a37e46fa86d31bee0d2c356846d01da33946fe9013007a17346d8833f1c09003e0038dff013e380c00781191c120dd470080a386961ab204fc1171c0e37e46fa81f90f2e361404f80411bf6001c6ff805d06de0da47048e0100f2028a08cc0071bfe01740078e0906ea380481f83671bf237d40fc87971b0a027c0208dfb0da60ebc1a58434801f045c7038df91bea07e43cb8d85013e01046fd80071bfe017400780a2822f37e46fa81f90f2e361404f80411bf6001c6ff805d06da0dec1b98e031c123804107903e813f001c6ff8001028a049c1f48e0706da0dec04f8e0281df094c000812f021e3c0203ac477013d001e0038e0300ea027e0138e0880eb36146fc8df503f21e5c0774007860e37e46fa81f91b0a1e5c262809f066e0dac704851308da001c6fb8077041a02d402d8def00ea045c03886e31c02129c27d411780a6179483a8dbd21fe17344b780052142044c0d8407582e601d46fd40079bea36146fc81f906d61e5c19b851308da13147048307013e001c6fd820f022e01d46f7828900f2380416a8501011e12b4339835680eb083c60d8c1902da05d46f88e0700ea03d405a850f0a1a05842c841179bea064c037836b1b0a0cdc6fc81f90f2e014c00085e520ea43fc2e6896f07aa42840d8812f0226045a003cdf5032601bc1b58d85066e37e40fc879700a6000400385e520ea43fc2e6896f07aa42840d8812f04ae045e0938dee800f0dac6c283371bf237d40fc8797000205cc6f781170362187480985cd1b624284003812f024e0f542ef411782e637bc1298eb881db1b542798cc681d70cdc76b40e78b5a1752072cea300761f5a06fc12f0249027e6ff8ec71be5024e01d80b700c9023e0fc879700021aa44b790a1022e04bc3ce8253024901066f781731d9500ae19c833f1bfe3e446fe402988aa11aa013cdf91c0a1e5c013802b1bee17340148df4805736141c1802b00ca00ec6f9402b867e0ce46fe8dff09060c3a014c0012026132412981c11bde095c6fd820f058e0742013cd85019214441c18077041a2e14144805d000637bc6ff8e050f3a0f6c85085bf1b76380427d84bf08da331c333401985b211ca007c0010052006401580791c020dc46ff848306963122000c02f000237fc0208df1001e0d9c1bb837101ca381a007c021004e023c70380eb01be38241c780b50eb203ac06f8e090126023c703809f01ce37d40008dff001e37bc02a8f2b1daa36146fc90ff01da19a43358fff0bae045c08790a081db00046ff8ed501be38240478e0701ce0e3c0208df1005e36ec072c0e51c01037e6fc80011bfe37d40478e0701d6008401380df1b0a131470140eb81ce37d40008dff001e37bc79580eb038e03b47048477001237ec1058df91bee12546728e030c3a19ac4b68eb51c023e346fe40ed81ce37d40078def1e56032c107820d1bf637dc0b982570e9903ae0738df5011e381c0208df1001e37bc79580cb0826380403881c701d638241078dfb02e63542075c1c7008237c40478e07082638040738df5000237fc0078def1e5611dc00489831bf612bc1058df681cf00046ff800f1db237ba072c41306b9027e0108027016e3c4405a83811c05023e6fa808f1bf1024e016806f00e237dc1958e00811f36143cb800f1bde05d40008dff07be3cac016800d08ee3824047806f00e237dc700820d0655023e0078def1e5605d40008dff07be032c3ce86c0801b1a24006831a8083003c6f78df5011e095c6fd825300820aea047c041000237fc0108027012637e43cb808e81270d9c1b58352808301047048df5001e37bc0b68f2b0196083c1068dfb1bee0a1c07281508083071c0008dff06f237d423b800f1bde05b403680551e5619fc2f68fff0cd6024c0208d850026001418d81131fd5024e0008dff06f2003c6f7816d1e5601b46fa84770c11023e0008dff001e37bc036816d01963cac76c821e800337d46c2800108da039c129800f1bde00bc60d8c1904ae024c6fd808f02ea05b40878e071be20e2c16380eb01da0acc6fb8ce5202617340a190a081273cac049800108da003c6f780e704ae37ec04f90eb01cd027e1058df91bee1e5c23340939b0a003c3ce811f0126027c1b3800108da003c6f78f2b019600bc850832d06460f540a58118823f027c0078def01961734813811907aa047c77a8e02823f00bc1b380cb013e003c6f785cd204e04641ea834b0645046e6fd86d31bed0006017811b064a047c017811b064a0cb40078def1e2200047038d850f3a062404f81731bf637e41a48dfd1b2a175c2d883990a06141407a8e08831300bc08d8227001e36143ce8f11064a0cb41ea8def01962ef408c40019e22003c6f7817506da3614017811b064a0cb411383d5001e37bc79580cb031204643608fa7000236b20c4c00f0f39046e0078def1e56032c1b3838b070a) (q (ReplayFast.packedGroup 6 0x3b247aa8e811b9a00e406082ad0462186c58b407f8b121114210807f114627542c388b280ff01fc05782a10f3e36ac5d340af80fe288c21d889e80ff223c56a8691118500fe0a582710296028c14d8157007e3b1414982b51d920f540978147028a398c7498daf087a254c066403f8296051401f814b087e04bc05183d507ee14cc79f8f3903ca3a8201fc14b0b1210fc3ad8e27029204bc05183d5052602bc12c83f704020dfc2998f6d1d661b4c0b883751e3617e42fd8fff0b660ad412982b7041e3c2c01f807f1ede13e4271842884b3048415a42018eb604bc1ea83f706fe1b4c10082591d6e05c41b983550b560e946d4425987aa04bc1ba85f320221902100cf1d1d3a07960b88258815f052c21f812f01460f5414d81d7015e36dc0f2842502de051427484ef04023c7412c8e9c89df3bbc74a825986e609641ba4201825e0f540c782010c461aa481e8e7106ea36a2274cf1b1dd63acc0c7888906e910967ab8f531e2e05c41b984250b560e946e640af829610fc09780a307aa02bc7ab8171028a3a941fb83750a6617ec7a985b306ab0dcc21240af82960d5405d81fb02de052c21f812f01460f540a283f7015e13a42998eb31bca0c2478540af9d6e37ac0578f0e89d301b41b98d0512ca014c6d44355825e0f540a381450002384c6c483751f4e174c1aa8e2a88e711cc46282ad111d12fe0b7816d1d49052e051829b052e052c44144af9c4e0612235c29b0526028c45c414b81460a6c149829711c61f0c45488b9029618da0c3c29b0b1a160c2c4858f1c4e061a120c88b0f91028e2c482410536259c329842d0c560ee41f9844507ee15940514459854e0a944bc4433930a2642120c297135a299c21985690526090414d856516b223a445d88e5112e373c23588e708b20f34111443396b212bc2198293156510ce1dc84330832108453384bd9b4e3252219c149097a10842578b5905260a6c14b8885115622ec64a87b9086512f614d865309770ee41f944af84820a6c46c449585423842239c2a505422282120c29b04821584233c3b912ce10b423342418536233a00dc01b04810fc61dc83f088d7155c15686d70ae6108436281070c8e366a1f8c3f1082d119e32983f288b30a9c2ab83b90b1a160c2c4858f0c663df431e85370b2e1a7c21084d90212105c28b8dd507ee0d2c30243f18772041c32983f088770a9436b44399af63aba219c2a51b3908162a8854b1435026e102809a874b01bc730402d805a0e92040c295010110ae1b88c8c883f0dac76943ff8af637a21f6c0371c710e261c484fc87d70f5c62c438b8ada0e2a1f3c06b1c1d0ebe2a78c92874b006c628439b8afa305a1c5c54b09ed0b36166882e86eb05b4712411f823e2c8c19c83350662375a08fc11f06ea0cfc19d8ddc86eb3d6c1a08dd2823f047c7ae434785b20d1a1b3c2a106ad04e60898138833b0c2c0ce436585360c121aec4d90dc90d5e118855c84eb049c13a812c86a71ecc2b8432b89be154c16843278222043480643258a8e31fa08fc11f1ecd0c8e1e883188637068463d4317862e2f442718bd6862f137426f8bce862b2f545ee84db17b50c4e30a8fef02390c36219835901690bfe205884e85cb137439f8c0a85c3130421b82d5841a13fa168c6b10a0d046e26f811a859b101c20583fd104d00c601882e2857709bc49042af9f86096a144c4df196d00a62668028850f08c485442658a9a1eac283426183423e1431a8e9f08c9089e223851917d2130a10fcfcb04231b3c2f18cfc83db1c1c7e541d580062cac7c08770833b156434185b7033907461718322838f007401680fe8383029c0c2408b818a022a0dec4dd1a4506e615082ad155906de0df8cdc836712d45cb828a8363115c06f41898b4606220cbc9d313d1062e1508e82831315ec3574161852e08fc12841398aea04e42fe86cc82a30a5c128414b81e6220a0a1c40b07fe2df2091c84310ad047e591833d1bbd046e22485e882330524143841d06a2317a08bc297047603dc12840ef8a92363a076c4db0a0d037e26a846a816f13646da409f9cb640b40e181bd0299024e1568231022610142e4408fa05a0ab40a4869d0dad01d60df8e5a80c3112c2d24041845631743628f7a80570db40bb85e4804f0a5422c40138fda203415382ad0ff9003e02582da800f100c27f8389098100066fa8f2900020b1c00081ed000d00060008dfb000e02dc6c280411be900067028d85000e00041a087588003003c0008dff07d2381c6c28df91bea001c05b808f0cf2004c701836d072d004e0648006800337e46fa81f9001e0f5401385cd201e404c761800100ea01a400983168003003c1ea80270b9a403c7618df91bea07e480980011c060dac18980130362094c0e040279b0a001c7028339012637ca007c0011e29001e0038e03001e37d46fc87971b0a38141a0808f06c9002601e833d1dad001e01380071bfe0dfc02e8d851bf237d43cb802b01da1b4c6fb80df08da3e446fe803d001219cc354896f00c203bc2644009813e001c6ff837f01be11b419282cd00123804704805d005603b436985791bed037e0048e011c12001c6ff837f00ba027c01580ed0da637dc2578df5001e37e40fc8ce50c3a16d410884ee805700247008071000e37fc1bf800f00ba37e46fa81f90f2e00ac23380df0235) (ReplayFast.packedGroup 6 0xab42a58fcb0dae1b1436184210c8e18f48168e5b029210641d982870892112c4d2899f0bea33ba07ccb09118e0d4c07c817f02f220a207cc353003a0ad420582fb104a03e41e683cb1cf90d4e1a9817f15fd0d4e52d801d160e2c2c7e586f70ee61b1436186cf0c8e18f42f1854b154a27ec72d8d371b32085c2fa43238ae230842a88a008373085c69b401d803a279400e81b91489007600e82a11596280209ac1350cdd0616054818482d73f840b54259842e0d4a0e3c1c704a1000e00182588603000c18041438006050a186c0030619058600181608363000c0d8431580061172007c003001d0b6e00184568587000c5c2429180060b6a0eec00303b908fe001823e84cb000c5fe41d580061b4a09cc0030d2502d600180b48067000c0194135886a122a088c5ef083504161e3828681cb06ec26140b7845a200c1e8879a81631acc68340a580060c046e0803280bb0d8c68b8d0680b706ec05b4051899e1642001ceab0952000a020c4510e01009636c8e0a80430b3c6cf4017880a04e2001c003004a3aac02880b1014a129c0bf83ac80071c640ea82c3004a0e4c0288021002e000c08283231852044413684a7093a0a4438285710d8a3e14028826d00ba1c5438886e70e261c2420580e5190e09940208edb1d11000e161801700420414012839300a2017402d811104fa000c253849d185236347338e651cd239b472a80bf03f204d42ee86fd04ca1bea161c27700a10a462a8854d093a1d02012ceab00ba07541a78025002e0c0a0eac4a31d550446028800304fa09b413b86f10e6a1c9c205855101e63f543a2410f81e63f52086c10f02ee2a02072c7651ce5038e26d8d0681af404c2e68db081a7084c2124051800602c405284290856035c071876901a60eac02840e38eaa000c214842b01ae0c8c05284a9093a1bec3d780510726038c3c7854f1ef6101428586cb0426086c2e2850701ca0b0c08640e580ba016c0728ddf07be36a2072c05d00b604447838ead1dd2044c072411180b617741ef8e98821b01746f58f0f0bba3daa071c75b08421ec4071875481af1db424e87ac81a7126c24e876e80a3000c21480d300a2043408880d7093a1dc2088c49d0ec5035e02e805b0eb6035c210835c821b1d543c7875b08421ec4071cce1054a1d3a069c49309461da2028c7550ada000c069805103aa038c3b8405181a601741a782ed093a153c2b886cb0b8a1b147c284290646000c02e805b0df61e043d3840f080a118c2848507089e113406180511bbe36e46d4836b02223262028c05d00b6014401d8ed70d921734086900f0bee3ab2069c4530a9e15c436785e308520c8c02e84d908d60d3c176849d0df6101421e831509b21d542b886c50c8e3e14214800300b6014424e87810f4e1c8c20787a908c6133c223851f089e1134261874f1b3e06ec1488db91d320f04069803b0d9111ae2b6842b0646000c02e86f109561dac22d87710916159c3a280930e69114e2a784291d5601741a782ed100612743d3442b8852000c24c84a70ed110a6214878509523aaa214c42b0f0610a4001854d0eaa15c43618f7d0e8a356c3b84429894610a43be443d86c61d52215c4290006129c24f8766885310a4215443b854235fc7ba442b80061d8425387828853140c230856d08da12ac63986c51f0a112423182ed0d96171402e834f072632cc3c4432384e20c8a212c54d08490c8e00183230ec1109626d8352881f21443d343238e72103c13c849d09461ca43be85510ae21b1431a8fbf06461dfa207c2810f090f9614d84d5163d0f0605f89be81df168c26980ee874b112467d435d80ba0d745f84387886e13041068e18827f26fc05f813e870b05dc68243758b0a111206cc36f01b10dce1c28e6b08690d563c58bb8862f01ac0388e1e85cf103c1c382e6862b3d9c2828f32840b153c102430f80de01ac0388e30847b0ab452a4143970e08f2091c14302450c061e083bf00650b8e2b886c50d460d4c0ec84b4856f153426d8c7303fe32441a986cb04121714061850683ff15343da4193832607fc0e142af8e1e2eca12cc0770b75083e58182f316b5080e7bc8f7f122508067ec868b19b907962038934830f0c5c18a415780de01ac717414b8856198c6dd40a397f21b42031c2af058100fe1508645092900765658a608037006c051829b11bd006e00d83cd08d6007401f80a3052e018c4de8637174d018e031846b0316007201fc03f00360a6c14087cb09521024465403f85360a4c2c685830b12052c210803e829711ac2c3806380c6028c14d8894819b364409a8e58815f0a9403fc2c10e863082031c27101462d3414b829b08d6007413980630482061c21084bc80c7007423582970536028c00d82730c6e26f420587be807f11142b0806307ee375401f4063828a12ba01fc2e30696126c229401b803609c40a5401d81460a6c454401b8296162401f844508621084051829b02ae04bc1ea8297052616342c182b500fe051c0a280af003622cc2c3888c803710841ea80cd03ca22841508ec91eaa3a946e68375018200e47d385d30cea018c7458f4d065a3d1c1f2830f05b2123c3038301003a006a0f2c2a519fa3b247aa8ea51b9a195c32a806d019e12fc06086471efa166c2cc836f0a361b04101828a819b11cc74040af82ae292c56a89eb055a))) (q (q (ReplayFast.packedGroup 6 0x203a092c3fd08162002009c27904ee004a047c5650a7e081411f4013811e124c24c8269093a04a42b2856d043e004c41482570855004e10f82fb0ada0d7414b85490aea1b147c2801304a203ec07b8203169a2ac45a4812505e610145044125856a3d1c21c82a71816287a009c21f05f615942b6835d0a8214fc11d824d0432058412b812516aa281c5ac801305e6101212bc62b186e0fe20b0c565052e1a9c0b5808302c20c7c1754129811e124c134849d08da075c14b856d06ba15b416682fb04860ad42ba86c51f0a04a41288c63060e09ac0dc8f471e06302c12b8a0c82530ad4121823b049a04a4009826b060f3a9474a8ea11d3236a40fd818d060e1802009c2b51e8e3a147548dd90262004a18acf611e5a14147b24307872201a2135c2f30371023e249808e843f16cc46b42199ad21dda047c499011d06e65048b37022620da047c1b904d6023a0dcc08f0432060c0dc8b548433023c0dc82190a26087c183856f0d8a191c0bd8582860f146428983fd0796200c5c4421f96f612fa10cc1b90ada087c69f849d06ba101c10c84ef0ade259c72e86c5029228e45ec8e7f1535087e25f856d093a0d52047c269037234fc04785310ade1b14323821f062a0c1a10fcd3f0a6213bc18e89f513be087c520431d8ade1b0c31e831d07ee2a6c5968af087ef15bc36183b904622ca452a43b98896200c1d6c3c70a450c764398af9171e0d9c550408f84ee023a18ac17f0629023e0dc8d3f0ae21b1432385650ada0eb42c183f709de08641dc83f9063a0d7472e8a3917b2023c54d43f788160f2c435880310bd0eb669f85710d8a191c1834315916223b444e887d00ea23c2183c957176628a45dd8075150d08665ce8ad1144229fc2578950837309a40dc4209880e0ff458a4205863e122a101c57d14f60ee418a41b984f2080c24e82190ada0d741fb8277040a0eb42b786cf0bc6082418383ad041208142b786cf0bc61b1423786471f0a1014179846308d614741e980f103720a641288541011e12ea0dcc20503710fde1d683f702fe23bc23984008977294c2e98918880305fc47543ad8802103442788010fe61f54422884904620ab40df84dd089606ca10cc203093a15b41ae8b0d040a15bc3628f850976086415e83ad144e303c51243ad875a2de4542809310a50eb61d68dc90ded12ee102856f0d8a3e145d58c0f176d11ce102856f0bde1b1210cc2050ade1b3c2f18209144e2b6459685d31229080e13c820284133f2c36286a30a961bdc26e8d330872344c69182191632085c0df82088407135c2b2849d0ada0d74203827709760fdc7e586c50d9e3e142f1820308e6303c183c9dd0bca241a101c3f71f961b3c2f186cb0b7a1b1432384050bde0bcc235896707f20524183902d0686080c529446b959e2cb453e44059f961b0c7be854b0872101437b846a87ef0fdc2df8a3d0ff60bcc2da45bf8aa215bc36286cf0bde178c4b885d315e912ee2ba86c51f0a16fc4b381490bd212ec44d8c0f113112ee323902d097622bc2f7cf85181d17a67c283f7181e23ba2dfc5750d8a191c44a88a90b7e2cb427483ad159d16fe2a883f71cba23ba26bc27904ee233c14c849d0ada20a41ae85490b52135c2df8a1d0aa215bc3628f850bd2303c5c845e995ae319454145e593e6177e10b89c68ba7085c15f8d371ae1172615286f689af15f426b45bf92962e440df8a78875b15442b786cb0b8a1b143518b1908961bdc26e8d331b160ab41d642039a6e141410145bb89ba341a0dcc5710d9e178c40188bf03722cb445741b985fe06e46a645b5981616e4365840b0ae916ce44988d5116a356446d4405887210122d7c85d1032342c43145ab89ba080a2cdc48f107116665e08bbf1792165e271820287f310b41fc4583913a23b443e88c101fa22c22bcc3fd11b914de1dc842d18ed14c61fe840b1095147e1fe89b88a330ff45c045138a9e154450c450f90c61fd415388188a1b07e463a450b9aea395a27bc54d09ed14062058868896b03f454443f7896a28c2083c3b9020e105c3298c3707ed009e2688547004d0a865098abf054229ca27ecd6f125d0fe61dc815307f113e62a0823b1a85071e11c81c689ef153c2a88a1689e7250455b84af14d513c64d888fb134212bc4c744ef978228b44af8a8f095e2b8a274c92515c201d452744c1854e1ada25fcbb315b628a44ab84af150d12f615386f4897722f459688ac896b2b9c5e28963152212be0df8c64891f15441158be488e727bc10f89d888d72cb4546445d85360c92070c0e101fd115e2d38f8a88a718ac61b840e888f13540f9443d85321a821dec5470af611541de41ed9f961b3c2f186c50c8e0a940f68b8d138d10d620583fd108d0c0e02683028857101c57e442987fa102c3f442ff87fa0bfa0e8c37f03a1103e2168c78880b2b8435b8ae687830eec18a43ad9886141a1aec0f916110d4e21684ba81f3231c07c8afe86470d4431540f982fe27ec07c8b0b14b60d4c58e8aa9043e20a413c89a7064618d43238c711cb624d40dd84d31ab90c8e362832286a7296c00e89fb161608c40bd8353101e102c0498f790d223f9c540810d0d8a0dec08586470d0a38421a9c21f08162092087c40b021d03e607c8b08844f06ec11340f994b603e458089fb15fa2c2c11883530a960f343cd89a486a7) (ReplayFast.packedGroup 6 0x142c37b40618aa215bc362863500c104ee4cc87b710290186030899a8257207c4d0810f14a901863db881680af127c020c06100ae1544020856f0d8a191c095813b002605842cc80fd0b562a4209dc5510ade1b1431a8205027a1edc2d5885e825715442b786c50c8e04fa020c06100ae154400a83d5089601047bc80551632329c36286cb0b82171409d8013078e0a1c09581990b56038c54c41998aa20fdc550412b922e04ac48d413b9ef21b142a88ca700aa112c27885ab078e0a1c4c84113837e080202bc0610aa2015c00981130ade1b14323813b027d05864ae859712c504fe2748ae680af15442b786c50c6a044c02b8b29027b270c3db8862822715442b786c51f0a303c25380f880c309ac009811300c204ee5b0859716b5044e03080150226004c02a8551194e2c6472e844b1ef21b2c00d81d707aa04ec26984a71b2e2c2c271820e827704ec5b485ab16c904ee7bc86cb0b8a17042a8859716e204ae02384db03fe03b423d818f034a107a089c0550aa239744d284a702c101567bc86c30aa20152030c04100c2004c56f85510ade1b0c7be8ae709c610e443d40618aa215bc362863500af20643db899c8083010400980150aa20f5402b8e5d1549015e19684a7089615442b786cb0b822aec55b84db07f2155202ac22b077101062a88995102203cc7ea8a46802f1f6c07e8804802b005c00a8a0c802f005459d8015002e004c0208ab9107613dc2b786c30d0618f4089836707c6128c52f830b0639010600a8b3b002a20ec00a8017002613dc2b780410d8618f41b38a6c80831b1427b8ae9158a2b8422483b5050e294a00bc015141a00542ba86c5136218d43db883a802b015c02a826b0026018400a849f002d0056030826b002613dc2b786cb0b821b143518055002a135424f813b008228640958a168083282c22883af0082138c520413b93fa27fc095ccdd01a706ec73d40618aea1b147c2801500aa03e46078a0880ab005402b8f790d961714069812b00260154030813b063e2cf209dcf790d861a0c36585c109e60ed42a8825480c33de436585c500c22c1c0718b0280c324dc3e88933027a24e202ac12b00c2004c0698057002a04ec7bc86c50d96170414b864709aa39dc02a8a63022620f4020883882773de414b86c50c8e135473b8a5a8257018424980d31ef21b1431a816104563efc2cd83c90571034e24f806184d6004c7bc86c30d06154400a80f91cba2d6c0dc8b3706160f8a02ac24303ae135473d81bb02563a547508e991b5206340fc8601017e182c2f390130c5e01a40ff8220802f13dc2b786cb0b8a283c48180e31415005600a84a700ae004c00b832d094613dc2b786cb0b8a1704362824300c20ed439d8a0f183e282450580d303fe03b48548ca705e20bd418881990c9a0f443f886cf0bc61b342fe8fb500aa04ea030c4f70ade1b2c2e285c10d8a0adc50a4015802e280c00b87f10946129c02b8017065a12741da854f0aea1b342fe86cb0b8a170436286a314122c642258ca70d1a0bc417a90a912fe283c39b8a0b048a0644117831101da04fc7898014802f005c4198057002e018400984a7065a128c171431f9672038c49e42e384863de436585c50b821b142a88b37056f1a8c58c844b194e0bd459e8b3901c607fc26d8c03031e11ec6dd81a5834a16b43344061802e3de436286350f6e26aa00bc05700c2004c00b84a7076a128c41c82431ef21b142a8845105720a1c11a8233100a3de436585c50d8a1a8c2a88b19194e1a3417882f50556202407187cc8557075c0d286f30a75005e2538061065a128c02b8f790d8618f400982ab002e0c7a155c057002604f42cc80178aa2329c1e8801680c30ed415b849d09460aac3f5806110b50aae22882aa856f129c02b849d1ef21b1431a87b7065a26cc09e89ae855716943f3413d82263de4361863d06ce1b342fe86cb0b8a17042a88451064e038c0ff84db01da11f40d68fab0c46005c09e86a900723b5a02bccd90ade1b147c280570556279460789ef092627944f48cd90ade1b2c2e089f10082127c4fa42ab8ada0aac0098282855733642b786c500ae1b2c2e285c11f0a0aac5538ac3181e114456084010486127c56380ed09b60b8c23d83371b650aae66c856f00ae1b0c34186cb0b820aac40d880f076a095622882b9061611fc12a83e2855733642b786c300ae1a0c08983b507c62adc66c856f0d8a114418582871489015e4f3849d065a33642b786cb0b8a170436286a3094e015c5618ac708a2136c601842501da11ec1b48dbb01863e5202bc4a719b2128c55b856f0d8a11441aa8abb00ae0ed41438a4e80af15bc36585c108a2136c23e80570b8a03b421280c303fe0c44361863d16320adc6f682ab06ad1006409848f132d0b8e228832703fe136c21280ed031e0b8c061821d0c5a069a1fcc14b08f50d56228881f10320ed41aa43918a9210f21aac287056d0c4622884e5062211ea193c45109ce368a18fc85b16fe0d9c545431d970621941b38a9281f315b407c402d805e00b218bc06d062d015602a8326860f016487f42b1806e0ac2177c1710d090bae21a8866840f081c2ee41e583ca25620d8c64f036101062ac804084d715b4141423f8b5e217a10cc2ef089a118a102c9c3130227042d5899c82c326cc4ca897f0b5626da094c40b080e)) (q (ReplayFast.packedGroup 6 0x12c43c88205039a04e2027cae5145e0a9c5e54049847e2f1a00fc31504ee09ec13c801f06ba0ad412a82fb048a12042418485009e004c12b8e7d1e8e37147a481370091013e1ae8255056a0bec12280890962038402784cf0cde04d4299835b0571013e17d835d04aa0ad418582f5011e3d1c6e2804f068214547a240e18a9209442a1858f06e619ba00fc27904f609dc00f404990da21c426e8874803f093c126846d0a92071c00f82b506ba095404482450902120c24280e10a8601240e082571dba3d2477c8f1f034a38f20e0c2b506ba007c12a824500260dcc21b8497099e07040e742e590da21c4430887505ca0bcc430431584f612ac13b827b04f20e9c41482fb06ba047c2418311856a083c21c82f3055e0c545b8412b8256362200fc01f1949091618e831104890c767a18dc506723d1a188c33f0662371a185c2fb06ba0ad417a82cd1e8d0bd617988d0855f0abc15682a7148d0abe4e882a513cd08d61a8859c83570abc3878235176d069e0d3800503550bc64eb8b5885c70a9c526419794ee065c15689d314910ae621683f0856f101c4f042ab8026061c5ea8aed122628d2135cf4704af0bcc5af4255916a0a841538892848f004c46c420f841e3732122cdcd06663d3211fcbcb09ba2f0a11ac4df1759001e0e780068467102c42c422197a61ae45e441a999d615c20cdc1a903e6133c0cd421f82820fd2095c12b1c9d083e7aa833d1e8d0666107819906660cf47a5420f9e8a371419b8f42840b1c0c1e080328403310417041b99aaa10243f041b79b863cf419b8f32834b0c4c62a41999b8e0cbc6e5412b86820cdc72141078256041a0b3c4cf175d039e0738600800f001c26140a981520b8207fcdb31dda0cdc774402f909a2e2c1fd8b2e803f00bc00f80fe8257131c0954161831a0c4c74b412b8e422cca090c2f3076a0f0a083c48d166103f62b4812106a503be2be832480c3325c2b840558a9a152c5d840178a9e3272009c013002e01540bd889280ab005c503401b855a1b4200bc01b002e235200dc01302f62d4c00bc0170036004c0bd88cd085a041a00bc01304f2005c2a885710d8a18d402089ac802f004c13c8ab3002e127c5aa85ab16b1006e00982790036015410f4023869a111200dc01b004626b4030849316a101862a885710d8a18d47df86c308a20f246414055893e008e0098055004622040bd851e8047008c5bb817b0af10156030888100aa2342030c017003705ec0094017969e01544d640138026005c00d840b0fed006e00b801b103a21bc1538e82802f005c00d87f0802f006c0778551002601842b886c50d86191c7be8017025603f43ff412b9aaa1f8c48984e309221f7200bc01301de006c03085510ae21b143238f850796302c00b4113880e20b2011c5510ae21b1431a80231f7d03be2a8801300c215c43618f7d003603bc24f84a3080e20b4260883081df004c077840701f103be00d85510ae21b0c7be801304d6129c11f85510ae21b14351824308961a344018f89008e0bc41e290a9046a08cc155406180362042020c3cd1f7d008e1e788028037102c00940158afa03ba009c01b141a006c449801b04d6004c00a80231a721b1436586c30d4617147be80610082058408981b7042e04aa089c90b1a261bda020c04113bd018647f89f513e2044c4e64023802a09ac009801b004501065198a41054a3092011c1d71a721b2c2e286c31efa008c50789d11416356c50940238e621ccc4fa804113f1005624f801b002a09ac03080230026059c35286c71fb2282a0b3c9031412274450281bf064612e2011c5a30a92110c269857d056a008a0b0c8fd0b76278a09fc0f317cd04f61b189ec825734cc51b40618036281a02bc54d0b85010626e8d330dee330c69385068037006c02088d48037018400980570082006c2a8856f0d863df45b58b6300be2db2030c551008215bc362863500ae26c47df801b002a1b0c7be8647106a2d1c4b382570292159424a8a9d1536017c549401b893e005402085510ade1b14323801b00c2004c095813f027a2a3424a814912ce2e4a09ec013027904fe5d4813d8aa215bc36785e30d8a191c7c2894316c629b421d86b882570184009804115d2127c2a8856f0d8a3e145708449190e0414529406180361544020856f0d9e178c36286470c6a26c4115824700c204ac21d87b7100d04ae3db87de80c326c43db881c8037015c00a801b09a61544020856f0d8a191c73b8a6c80af2ae4020c26b0026010402b88d30b2e236a02bc8b5008301042a8801500ae15bc36286cb0c8e1a8c2e2806104d6004c095813d0b5604fc0b0862b12ce0d440a48c03092a2a620b0c95501c62e6a09fc4b512b504f6020805700c209ac009812b027a165c5968a94827b2a84257897482570a642a8856f0d8a191c26a8e77025616ac539412b96522a82030c55100ae15bc3628647008200541ea8061002604ac09f813d0d9617142e086c50d46154422884db0aaa080419380ed08f611f428484b709fa030c1b4805902ce0e1437b413f92562be403a8a54825715442b786c50d4615b409581170946135414c84471cf6020c0dd81b10d5618ac5688cdd159904ae2d4812a827714d427c412b85320e54192406180ae010400a8061092615442b786c50d4618d409d862b06a204ac601813d95de) (ReplayFast.packedGroup 6 0x13c5218bd50462114426a80d30365024613b82b5003e09ec024801313c2023c0c384031dc6030414c8461048602440eb8117034e182c2bf84471e4e3bfc6e890130b9e020c0fc8169007606c42ab82fd05a20b640758f508123004c4f080a901460242060c04904f609dc12340a980262bcc4fb813509ba155c34d4091802628d41558969054e31a2047c493003d012600f827704f6124c024808f17a22bdc51f8bdd153e154c67e8cd10cae13643238cd51b69023e0248277011e2a8457c818b1481023e13b801f092633ac02482b5094600a422a84cd013a0bb413c808f03a201fa047c5710d8618f47be86cb0b7a2aac57589f514aa1d7440f875f17320ab47e38231081a043412d847706860364790404984ee0ad400f84a3092600a422a84cd013a09ec02489e101522a8c57d8a43046202444bb808f0376191414540a984ee09ec024801f0946124c0148abd13c20ad422a84cd013a02a414c80c1088e1aac04182fd0ca20b8416e81628183024405189688123085c04882bf1de636fc790865b01820cdc2e282071a0d02a655e89e1056a1154266809d01520a5c22386ab0ca20b841c7811111c102a60548217012236fc7908337119102a64b484df0405012613b801f0946124c0148455099a09e402480a901c20a6407384470d56020c17e865105c20b741c78417169903de09e82c081cf33ac2b886cf0bc6039c10b82a1057d039e2b886c30c7a1b14323891f0fc6242c689836704620a344a4814912b6259c4aa40e1809209dc00f849319d615c436785e304aa0b02054c04904ee09ec00f849319d615c436785e30d863df436585c50d8a191c251802904f202a414c80e101ce344c07b805b1f0103de68986d1122e3dd448240e1842e341c4e38d3709be276a054cceb0ae21b3c2f18455099a02746c980a9059a038409d815081c303dc6aa40a988aa133407082970152111a070cceb0ae21b3c2f180e101ef085c12a82be81c3344c6194049809209dc55f404984ee007c2498ceb0ae21b0c7be86c50c8e128c01482790a9201240cb829904a204a42a08535047208ec07080e7888e1aac32884d90409038622a84cd0af603841c3800f03b606ec07382af0da102a635580a90d01012613b801f092600a42518279009a364c07b8cf30091039e5288e5b13e1038668989268093021c22a84cd052200cc32882e105ba0e3c20b8ab0803f09dc13d80e10382004c0c389e1003e2f5c5e88bc715ee28fc5ee8a9f08a2154c43d86f50db6191c1438495076604645d1401f84ee09ec0e0801313c20ad407081870806007c19682430092075c771810501ce2bea082c0e104ee0704009827b030e0ad44f08403003e012477181d7065a090c08280e79e4e3bfc6e8821b0076039c032410584f609dc1218af315da2b942a986f51e4e07dc6e84049802627840c38049009e071c08281cf12d22f3c0df8a35179e155c25e4203840601744844203854e028a0e7ca97123a137c36881cd8762341a0e3caed15ca27dc4968a5709be1b4433682310db61b7c32385c5195e0a2a0e0c0e104ee09ec0e081c716ce2dcc4f084cf052e2dbc2a986d10db6191c0e68a711cee28420e6cf8515ca11240e68c86838f0704267829701c209dc67581c70ae21b143618f850c8e080c0e78a731cee284a0e7cae7039e11241d68c8684072bbc54c8e77146d071e0708ceb04ee071c10184df040b0abc7c0420384ee0384285807f156d071e13b8abb0ae21b3c2f181c683a30a9415389de838f33f413c880913be102c59441c184f6038413b81c116e627845b38b6f020b154c36884df0db61b7c2e28f850a12071c2248c87039a085c48e8105121107364fb810514ad071e4b08d0715c90706070827704f233ac0e085710d8a1b0c3678f850c8e178c0e381d1054207320e8c22112ea2a8457c843b148107360e6844906320f1c29181cf057e085c4858287123d073e52c823113f107365738ccd12c5071e577896b17a6142c66641c1855e33ac2b886c31efa1b140e086d116ba112418c83c714de0a1c50741c196ca15c436785e3156e0afc10b87dd120a245c2058b2c834b065c46d419991a6137c46b419799d615c43618f7d11a6235c45a805f1125058e1c78417169504d60098af313ee24b403a8a56809f004c4bb8aa317ba2bec5218d6b1c6501260098049009e2f1c4b08a2f17962b94634891281f714c456440e1893a007e13d801f0955027635682a3086d023e2678e7a803f0bec13b801f002609e413d82b506ba2784047839305ca1024135408f80260ad41ae89e1013a066200fc08f08b6007c14c827b04ee094429a80e102c613d41bf848a81c30d7408f809d89060ad404e89e104ae083c7a283411b89027615a809d056e0c4204ec407041d023e070801f01ee03ec12680f104ee09ec1ae857b062a152415a808f013a09144f08197076a04d204ec48503a1023e15a80f108b615ec2b282030a860ecc0478bf109b202744f08244813b0e4c203809c811f15ec22d85650a860eec241837f011d02762ba86cb0b8a141c04e8b9481c3007c07b80fb049a03c42bd831504ee09ec13c8549056a0d7407082cd023e083c7d089e108720ecc04e40e1856a116c2bd85650406150c1d980e10332278409ac439056e0276179809c81c315ec22d85650a860eec2418321011f)))) (q (q (q (ReplayFast.packedGroup 6 0x15b40078033003e127c2d48027005233cc2668455013a15b4007803301ee20a42ba86c31efa1b2c2e2849f074e001c0538b5516a22d6457f84890da2137c07f812b15660a9402e4017802e009e14d80ef1681005e00b85750d962d540d585c501d62aca00bc56d03ca1e2c56e809300aa0962007c4a3093e007c007829b09aa00d400b81eb03762d245a281ff168d005e14d84d5005a03bc0f8801719e607cc04186ab0602110420b401785361354027400f8066127c007838b0ae21b0c7be86cb0b8a170401a8015004e00fc06c80d3005e356c26f8aaf1572005c552403f967a2dc45b58b0718fa2d92013c0491b06024c6838b0e801f00cc24f8035003e003c0258453007e135414d817b105603840f58027168900fe0bd803e8097003c24f80350066012a027c0df009e0b6a025c45316922ac45a68b470b92299201fc82b025203840548cbb1aa900d62b6801f093e041401480870066003c00a8035007e358c07381bb009609941de8821024a0bfc3d28428809715ec22e84550052133404e8fb1059a040c220804a807f115404384cd0a8e00fc1de810302fa122402f82f705f20774100816b016610c42c48c2e80bf0274679840f011d00d6251801f006a00cc2bd845d0882039c01485750d9e178c7d8805f169a2ac467e8a6480bf0a6c04384cd014a013e04181f280970a6c22a80870af6103c603816b0a82012a01ac4a30052007c0be84890066115424f84cd002a04142ba86cb0b8a003c04e8cf31f62023c0038103016607d417083ab052200d4207838b024e369403f805f009e2dc455f8d071289013e2ba86cb0b8a3e040bb804f00ea01ac04085090a0e02ec1b6908880bf15d436785e30d863df4650805f16e20d8c55f407f802a15b426c808900fe041c282808194de02044d941079dda379c1588f0c820b05ec00f402f928229ac4d781ed156d007e0178033093e0e2c00f8570805f233c019849f001e00bc08384d5005211541388105030a0802082c56908cd012e2a380df0096050a017c033020a042c08684a3005d043646784d1006600542a388cd053a0302085c105001e233c083c4531199024e2038106805f15b41c580931b0600bc58782090092137412c4105919e128c22a8029099a00cc07b849f1f6233cc047815512ce00fc04940f784e2003a049c38b0ade1b2c2e288b511ae236c0cc8d0710f10206087883c80bf25244b5819d1275016e20583fd106500ce136800f801e044c5034027837607fa007c1131682128c0138093006600b4009829b01de07c408280df09aa33cc5d7800f01060c040af841c806704640138113006615b4049829b093e16a407740338ada024c0138029010e15ec26a80150a8e02042518167092633cc7d88032804f046400a811300b6024c24980130afa009c2a885710d8a18d44d68c6f16aa2d4c5a88425021a07fa02dc113093e017c02d85510ae21b1431a8c6f02161b3c2f180f71565042e53785510ae21b3c2f186c50c8e042a02fc05f0233044c5a0405f81260a5426685470596397a02dc5510ae21b0c7be86c50c8e0054249811900be016c4db41199396016c4c74033810615ac16f80328227024c089811782fe004a089c0930ada00542a384cd0af6115c0bd82828217016c57c843b12e9016e5cc805b1cb5017e4c8898d00be261a082c4d505b6020c5d7408181020a6c18681c903d5024e467810b020a13542a3829301262332085c49f119e235c085810511b6235426e8c210dca1b2c21085c511f1044600a8880821b076449f410b919e0414266854702160b24049410b893e133422a84a3005233cc249808e820b124c24f81a481d7341c49f40e78396358a071c59102f616a206cc0d912890386205811281b32afc5b480e316d9034e5238911220e341a060c5a31cbd02a6203840b1061024e2d38e5e812313248408192802b09a400a408f800e02cc10040899e82370c79981b71dee19f4103407f9ca238ec6c48e4f1c86131471540759b12384c098800080bb14240ef8910809f20f43e9805d102101261fe8407162100fe2b682ff024a20844a3853105d6356c26f81cc803f1b0c7be88db116a235c4698d5b114d005600f849f04ee005400f804904f6278400984cb0af60e4412a4015809209dc15a801f04f601fc01f84d3002a0224470403f80fe09ec5b9827b00fe284403a804f011e08c42ab82c1007e161c668865906f617ac1ab825d02160bba047c27b00fe29c2044c089072101d6027807f0092007c13c827b0a92202c3f087f9011e0a640c4886d0c8a01d2047c27904f61f2403fc01f009e126403f8e83146e1a54639407f80fe013e024801f04f609dc027808f002a2b4a047c049003e02442bd84cb0722023a048c27704f6013c572892d13ee295c1188afb003e2bcc22581bf0366138c24c8aec811f013c13b827b1185013e024801f04ee004c2bd84cb0722231400f804904ee004c2bd84cb0722223c13b801f009209e4009857b09960e4402787c1011e024c7088149116e259c45c408b81160002047c54b2045013e1c888a2809309dc178827b16ae09ec00f82790092129c4144049809209dc67585730d2a2aca024c499003f09ec13b801f0092004c0278af7147e2f742ab8a9f0926061c668404f803e128c13b827b0092004c4f0801f011e061c0488aa317b6) (ReplayFast.packedGroup 6 0x3342d0859f14ba041455240b581a602d406680d9063608b413989ce81a700540768b0709be02d42a980cd12fa2624069826f1325034e10b8cbe816b02d40698b01002a033468e80e681db129406640b5819a02d407c40e784fe264a040c081002a2692040c0cd010212845804081819a03e40738081127603dc0768aac810303dc55280cd01f2039c0408930820b369c6ad40818102137c066849b1605039e073810384e60332073c58f019a16041828b07099e03dc4fd8b0b160a039c55240f9894a2c1a066cb09019a03e41368b0b16122a940578a5a81fb02ec0ef821c81ab05ec69740ad815206a204ac2a70c1d018626f844904a602a403087a1051232447c086cb00be17042e2896f01aa32cc1b580c3012902ae1388de31cf102a661080a90ae2153c59f40a98ae2153461080a901562ec2054cc21015215d46108271046502a65a68575184203f429b80a8815715c42a685751842140407e8b4c8017002c183402b801600aa052c00b201902660058dbc812f002c275409580161992046c00b0a4d021e005815880e3002c845406f801641d2036c00b0a7101ae11e8af8805b06845f040258aae1aea005c015004a002c610872f0aea1d4c1e680aa804b1b1400a86470e56171c3a4400b804a002c38e40258016040c386800b0e160094036806f051e176c3708d5b0f02126c3c3402580161c5c252878680171e1c005801e801b03cc043400b820601b4038806f020a0ffc14d80ad163e002c0f3800d02be3afa006c3ff0b3e041c1ff80ad186e0a6c58f81e700da01bc016800d082610b413a8e8f1d7a01bc0368ec107b61dd2006c59f07fe057c085400b87fe02b41b283e500d601bc00583e7061e30dc0ab800d082a104c396817b1c6a378c70683df0eae1e343a587990f2a1e4c15284dd01490036187859f020d002e005807100d60ffc056859f06ca39240128e4b088a389c16180e11c820f5c714807100d639040468099012a025c32f800c804b01ac038800b1c920c5c14d83ff015a38dc1b280251c7e05ec0be815d087e000c0008e471c9a141437f87bb01e60054254840900fd00962a2841104160acc2b1819a80170ffc005806d00d630dc0128e1d02fa385c086800319ce388471181c51c3504361ff859f0217111483e8c3d077e1062083c361193500961ff8c37020e1054209872d02f6378c1ff859f015a30dc3968365071210bc61b806b06be0ba42af878102161dd408680251c29043603583d907be390a085ce2d1ca611dc7224107964e3f82056c07100d601bc2be852f020e30ac0568c38820f405c297410582060054395817b020a03cc0558748820b01ac03786ef0dd61bb42e3864b068a078c0f086f9093e1bfa081c27f0f0d02b65938fe2815719242e3407998c2314c2828c6680ef01dc03c80ab015a07a207fcba5190d03de00f817f118d03be0bf801e80b7007c007817b00b503b6130865706c500fe14d803e81d7005414140b7816e1b42073c2a717f2342a072c5b708f502f605e875081c30dfc392409d8192027206fc32d037103660698b0081af00ec06b805e81a71284066c007161102de22484df0db61b7436f8f850be2171464380d5065e141a05ac55b09be0a9c69540b3801e0902058c45b01c901862a6806108f9029e05f86bf0076185a04ec43f075101f61c780b480bb21545dc404b817a178403e402797da17fa00fc01f009600544d68e75004d012e02e804b169e2d5c00f81a1013a18e42dc86b909362d4204eca671476007e00f827f16ae020e1368034803f007c5598b5714ce02bc5ac4027800e2d3a00fc93f168202745aa808316a6126c5a8845104e6281c00a8b59035602c457f84a3169e029c05985b90b82172c2e28c8701aa007c2598c8901da14241b5814b029e030c21180268167155c36f82e30d6d02c624d8083035609cc00a8b53140e26b45ac8b510aae08ac22880b109422d3c05384210cba0bcc11a40b189422d3c0908b34810709cc250849b002a233c0588017899e0a6c0f980850106005a058c421014f2d3c5aa8a07135a2d645a885570456112439e86db1f0a42a41e38c86814b112c37a851b0365027649f88cf06ca15f45a04093870202d2047c54d074a31ca044c3e10ab9021e11582a71a3d020613080b080ff35dc4c9407580b201c41b8907480bf07e40b44013806a004a02ec015135901566b380cd026e04cc6d040518f9e1f9440c8cab1045013e1c184fe809712845ab4049990e1a5c2e883d2802f072c00b403f8af6014201ac0150069005e0a98016806b00cc5ac80350066003c0bc8c210d8a18d450388351f7d00d64d6803382fe003a017c22d0771009e3bd87790bd9003e013801511b6003c44088d50a9602dc453400f801e220445a8e7510f2133c46d8c210d863df42a588a7045a1e8c01783c90a4500be3d282a5044d003e00788ce80530bcc4124027800e2342007c26d0306001c007802711a20054440845f033e068c44988d50aa208ac225857118d6200c36286cb0d861a8c85485c50c7a1a3406882d304be14e43398c8909ba236a013c00711a2044473a8015112615442b88c6b0d8a1ef43238293010a06ec4538e5b11b5003e46b8499001d007e2ad8326802f2fd4052400f894e001c07c88d111a60bcc18c40078926128c019856d001e007c24f85a9002e)) (q (ReplayFast.packedGroup 6 0x2f1c01f803d1b6201142e6802d2026113c74b403d807200f4213403f8a8e15145e385491366112435c802d0d3228fc2ec82711392092a013c03f17c6051c0008c09004e30541b7804a804f00740008c0900ae2ffc013803f17c6152408080431822006c292852d0a8a014460680fb00ba12741f4817f01ea099c1db404b804e00245f781f900023024061801d073219e433d896f0c622fac112805f057a094c1db404386da05945ef8043009501661ba801e807f015c5ff83cf1819009e02b8bff007e0f445f180011812015c5ff8c0506d20024061801d03a6009c5ef403f807e016c00e801b00120004604849d0a0a305427d8bf317d6076402b8bef076e094c02c809080b72fac00e801b00120004604849d0a0a305427d8bf300ae030c15e861300b312b461b834e80af007400d8349007e01460288c0d079a074c5f14003800607aa028cc0d17d62fbc00485250b1a15142c5852b03e62f7c0ef8313128e017c129821f0fdd00fe6068023879a051c5f1401d8a8e0cb400e8ba100020074604833b181900760008023003a35246b9402386820cf41968e871a9500260008d2117ee3a9c00485cd2026335c2a3858d0a8a162c2a48023007e01640a3883f1962063400f817f076e059412981f3036a11e402b805080b300fc2a48147020101362e78fef0179011e0bd801e807f314c1e68d24804700242e78fef0046314c09b8d24804704bc2a385491642008c61685ff06063452011c12f0a9200860b281008013151c2a480091a2a008403290a1007204bc6298b21060500860048d15003b151c03d400b895a100a000c00b00020e7c00f400b803a0004196800b004633241a6834b1a960354676803b1a4a36c42e6900f1abe0b3c35480bf00a6149429581f901ae008404b82531afa032c07a8d7907de0ddc096806f02b604546404023803a0004196800b008e01341a6803f00ce01642c6858b03d6403c809809300da151474d802319be334c29e83eb03b20f54678843f00b62562049cca919ca32b2036cd1919ae345416780d280cf03240ea40598b9a0cb46d88066809b0d2c000404780020d2c00f800b000200741a6846d007e0134196829f072614a4292858b0a560e8c02c81d50986011c04981f5016a0fd40368263022e003a05ac1f5053e016c036c58b0a52130c2c681eb08da15140c38d2d199e34340ec8c75065625da02cc0010746007400585290a4a15142c5852b07de075426180b500b602fc0c38d2c809b11b431d401d80020d2c00e8c01181a14942a2852b06fa0e0460883ef082e016c1eb8b74803b00041a5834d00160cb424e863b019a3052000c5470a8a006c255846d00022fdc6068beb1d0e2ffc1988c0106fe2fbc0b0862717bd000600d80c70002332419f8cb900da013400e40018a8e1514255846d018e036402c806d0c5201341e6800118a5016600d85470a8a12ac23680c701b20cfc0408cdf1d36404c2e6805881b30dfc6928ced02c2189c61f40c78036151c03ac075018d02e617d8d4e8047346474d8ce28017002c24e802280cf0cb40328067017204dc0e98c5281ab0cb42368c0d1a4a357c1a6803b017e352c03282cf0b9a403c8098ced01a706346274023804602662a3801b01323034063cd5f066602ee17d8d4a8133006c2a3807518020cc45d040758036151c19f8e908047151c1a5801b00462fac664833f19720b64652801c8047002c2a3834b00360dfc236802307560bec063807501032fdc19f8d1480eb01d419f8bef02c22f7a000cc4d02c2000203accdf02c230d202cc4091ce1008e005846d1a4a33b40b08c3f018e0382005c07f003e161429285470a8a14ac255834b065a008c1f7803f00b202040058ccb1a5235840fd807502e605bc6428ca30d7a09c46f140759a5202fc03286a9013201d41bc8d6d1b0213ec20180d51a11002e0bb80bb1a2a351c6a580bf03f60ddc1eb800a8103344404080bf0ce102ee0bb80bb1a4a357c05f81fb06ee026205dc17700a602ec03285cd201e0fac68c8cbd03f6034c4a68d651aae13ec2018cff01ab12b405340bb817e02e40e983cd18a501665fb8bff17f630346008c1103f601641bb83eb02ee0f34836806f17c602ec0e98bde81a705dc1bd8098819b2ffc6008beb00422fba05cc0bf017230b205ac32d080614942a2852b069a0d2c01f83ef00ca173480780b5030e016c6af820719d902d66b28d7d1aa63604167861e810334c469a8d3d07d63502023c58d0a8a152406a800f0e3500fe01f8bff008e2faa03fc43f003d01ee19682fa80db151c1a3404583f23bc46d8403f807a00ec65c40258612315a00ec3cd1895006e00d849b0199006e581801b003a2c6c04080cd0afa2c9458f829b1195007600d8a61003624ec00a89a9045a0c6c06c401b8036033400a84a5160e09fc4c9807f0145006e06684a501a60074156822b016a154c58384df0036009436d86dd0c6a191c35185eb18de088c03d825f04b6097402280cf031e06bc0b68641013e180c2288c0300da0b5c143401d816a24c406988a501da2c1c26f825308da297414d8081019a15142cf803f163e100c13f801d1a89034e06980ed160d034e05a80cd01a6240415d80b501a6041448740d389be140c2368081019a151406980e7053600fc2c884031a8a09cc066827f0039039e081889081a7) (ReplayFast.packedGroup 6 0xc46c400f800626d2005c003157900260018b72800f29c4001c0070016007c0bf800f0012000c5344009815e0022007c0031569002e00188d080132d84001c009001e002c009801f0af6008c01a80031a7e2dc455d85710d9e178c67e8a6e8007002401a801113ce2afc0058013099e291c6e78003156d0046004800f0016004c267829b0022284c2a885710d8a191c73b8a728023308436785e30012025467e89d080130044013800b099e15ec2b6802b003a02a43628635005e229c14d8009045208dc4c5824901e600943ff4009914e00242bd8a6f00c229ac22d85670032002c26780a90d863df4010803105ce005a018c66f19f2106a010c45b004215ec2b3801908d219bc32180aa805f0074539401181521b147c28027003a00ac0178463078e002c23286c31efa1b2c2e286a303ae29cc2a58523032229b453787470022291a017c44b14d900ae00e800f02fe299a00ec00b005615ec267802f003a007a017c03111b6007c0bd8841081604fc0174031804e00ac00584cf00ee02a43618f7d003e002401988b515760a6c0308ab7010a00c40e48ca109b219bc1ac81388063108400bc017001500ae0138083006200ac05486c50a961b0c7be86a3077200cc55d86b7050a06f2019c211015100c65b680a90d8a3e1431a8c0b07a2088c017c015136d009e004800b001e0a6c2698027003d00ae5368ab9015e2db2005c01f006600ac73a800b006100ae491800b0062251401780a90d9e178c162800b005e02a436286350d863df422f80af033e246c38f8061122e152c0d18f850436084c0158fd70b2a0aa4270849d003609c410c87ff014a03cc64f402b805e02a436785e30582002c01780a90d8a18d422f80af1236084c10d871f033e068c36585c51f0a0aa42c9850700560db433b807104e21ffc0798249045e023410c83968023152c6878d0119ee1adc0de821b02ee0db4008402f805e344c6c3402f8a961544485400b801e00e4488800b01521b0c01b8039002a00f4497890d11e624a42a5802e807300ec1308038806f007c2bd84cb0722002c054803b006e09844918911007b08444a2403b8d8a02a40054039802a00de4ca898b015e26da018c00b01521b3c2f18015136623d44ca898b0bbe26da016c11f069e006a000c0010061009e00080c0804b000407140238002110a010c001073500760008c12803300042a1400b806a15b40758047001d0026004827f15620064005801d0952002200ecb43001212945a6801d054e281200ec01b00122d3424d8b49016e2d1200cc4a10011002e139800980122ac45a58b4d015e2992001cc210d8a191c5cc80031cb5002600f817f11990016179801a8007136405840018006129c00040038132001400d8009003e0004005843f0005002e2c2858b0a2e00646a44009801201fc0014009800a006c00085850b16145c60483350676300400c8bfe800b30342a380bb00360cf46b9809d0007151c0018005003601d40058009000a006c00180590002151c1bf82fb00420cfc00e85250a9214ac1f983cd028a316c59086108043144405f80530a4a14ac6be81fd06f600741ea83f31fbe34f40bb859308ea021a00ec4990651002e002801b0a8e349417d8080801335e4002801b0006151c19f80b8800b002402c400380b20004292852b000a30341f980230005002600083a1003d001602c8145181a2fdc000858d0a8a162c2a483cd17c6037468d8bdf03e62fac0ef87d901be0e8400d40038a8a048c1d082cc8003007c0058145028e09f4138812f000a009c000817b0012003c00140099d4e313403c8c45042a0092001c009000a00040058147003a05ec2a280210a0a0dd40c0821710fe0f342c6858b000635f2010cc61079a35ca00ec00b04fa007c0bd88b48017009c00480010a8a15240058ce9003a31840808165198a0ac461d401d801200040058ce9004e00742a28549198a035c12980eb01de02ca005c01d0036127400480050a0a00040138ea7003a151401b80650b9a17548098631001633d466781f9031a035c12980eb057a0b1c07e803b00f20f346be400b9d4e01942e78fef0b9a036c0168ca900160474010400b99521ba401c811d184e03140af8c8f019e00f4669800b014d00f6106807d19e205c40a640398a8e15142a487c50482023c3e3402d9d4e01942ea86310b9a014c2a385450a9207e40168039007a308c625803f0f8a090464887c6807f0314039901301b6057c64580cf007e32b410684fb00fa33046658171129900fe2a284c903de094c65a82c701d500f60fc8ea70a8a035c12980eb057a08740eb80ef0a8a1524059808a80730134032402d80ca173c7f785cd202602f42a4810102ca1514611818d01ae094c07582c70075001600080271d4e0074004802d057a09b413e82c7000a336c0fd82250c5e1aa41f6806500720082002c1f9044a18bc354896f090e0fb403280050072312c01dc549020205040b28c1d013630c2010c549184e0084626402d8002009c753801d0036002424e802d006e01942868c750bae33a405080e8806f00e401b803b1896074c611402d9d4e151c2a2854903ae00f401f8bc712e600b201fc1f90a9226cc2a380ad1cea1b143678ae3179218d42f181950d6a035c6818ede807b3a9c6748ca9090e175c2d8839c805b15142a489b30a8e))) (q (q (ReplayFast.packedGroup 4 0x245074007800e005426f80091365001e2a9822b003a11240018007054e0f8434f81090b0e0b04210865721520ecc1ee83f30031001e00e84490456094c26f855300563a3485486330c7e0024003825d005204247df8fdd01e20152015c01d04560092014c027001200aa012c3c9078e03fc124401d89be007400780090061007626f8025003a00ec153822b0aa60f847d9869f08e204242c384210582195c85483b307e5009611584df0012003c01382a70112217a00ec009001e2e0200cc0390aa613b426f82a71a3a00641f0869f035a112411584e30582161c32b81750c6a191c854824901a2002404f8a7480330a9c012401380320074009801b1b8d00666e58f4b00323d52010c021086600a200ecdcd003a3d32003c00700d500f6003850e800715dc001403b8ac2000a01cc007155d00de0038994806b001c55b4033800e2ad2018c00715c500be00388188057001c40f4029800e268a013c28100050086003845912f5007e1398002802312a4001400f8942000a005c49b0005002625280038006001e010801e8007004400480150016003c003801f0c6e03cc0bd8002804b08ac2ab8062804700a441b402182fe09fc008401b866a006a00ec3370035006619c801a802f102400d40138682006a000c001188d000e001883e8023) (ReplayFast.packedGroup 3 0xcc0068a088033001400c401380060044007800116c2001400980f30033012429080248027009c42040038012004400f80270002005c00180130032001464386990bb201043fd4019801e009c43140138022005c007801f004e004c017803d0145004e0038553000a1124643811b0d1e006c0724003804e20f2000c0110002009c00b87e6800300dc00f8009001600847ee8f250002000c47b82171389000e4db801f004200dc0038bf910f500064db801f00423f7477e8ee1031a3c940fc8dcd072a002c00480030022075c300860b18da404c03480071eb2100c00084ad0026070c02781c91e2d001e00f800709be)) (q (ReplayFast.packedGroup 2 0x400380030012001442d800d145500160018a0b05f6001c00482a7000a009c0018fdd1e8e005c41c400980062da2003c00b006a000e0018009002211b400980070032003c01382fb00463cb46ec8ee51eca39c420185cd095a31b435f8f1905aa0e0c1c6802c8033004c001800101e60044007801f0032) (ReplayFast.packedGroup 0 0x11002a003c005801f004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26847 : (runProg 6 (evenMask 217) (s26847,get4 s26847 0) p26847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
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
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h79 h80 h84 h92 h93 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s26847 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4817 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1143 7),(R Z5453 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2250,(R Z6002 u68 68),Z2250,Z2250⟩,⟨Z3443,Z6895,Z3443,Z3443⟩⟩,⟨⟨Z287,(R (R (R Z4941 u14 14) u38 38) u102 102),Z287,Z287⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R (R Z5565 u45 45) u93 93) u127 127),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u116 Z2642 116),(R Z6218 u108 108),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3713,(R Z7141 u108 108),Z3713,Z3713⟩⟩,⟨⟨(R Z489 u106 106),Z5210,(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R Z1762 u106 106),(R (R Z5657 u38 38) u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2877 u127 127),Z6468,(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨Z4042,(R Z7605 u83 83),Z4042,Z4042⟩⟩,⟨⟨(R u80 Z802 80),Z5321,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u71 Z2012 71),Z5804,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3197 126),Z6706,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4535 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4836,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1205 u20 20),(R Z5485 u45 45),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2401,Z6040,Z2401,Z2401⟩,⟨Z3519,(R Z6928 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4965 u14 14) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1554,(R (R Z5585 u93 93) u127 127),Z1554,Z1554⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6280 u108 108),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3789,(R (R Z7244 u88 88) u108 108),Z3789,Z3789⟩⟩,⟨⟨Z529,Z5235,Z529,Z529⟩,⟨Z1808,(R Z5690 u48 48),Z1808,Z1808⟩,⟨(R u57 Z2947 57),(R Z6514 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4218,(R Z7698 u88 88),Z4218,Z4218⟩⟩,⟨⟨Z882,Z5349,Z882,Z882⟩,⟨Z2073,(R (R Z5834 u45 45) u127 127),Z2073,Z2073⟩,⟨(R u126 Z3303 126),(R Z6755 u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z4650 u48 48)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4858 u38 38) u102 102) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1282 u93 93),(R Z5507 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u80 Z2490 80),Z6092,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3575,Z7016,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z341 7),(R Z4988 u14 14),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5619,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2766,(R Z6378 u82 82),Z2766,Z2766⟩,⟨Z3854,(R Z7339 u108 108),Z3854,Z3854⟩⟩,⟨⟨(R u80 Z573 80),(R (R Z5263 u38 38) u102 102),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1836,(R (R (R (R Z5725 u38 38) u45 45) u48 48) u102 102),Z1836,Z1836⟩,⟨(R u121 Z2963 121),Z6590,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4350,(R (R Z7729 u88 88) u108 108),Z4350,Z4350⟩⟩,⟨⟨Z1044,Z5405,Z1044,Z1044⟩,⟨(R u121 Z2128 121),Z5857,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3331,(R (R Z6833 u68 68) u88 88),Z3331,Z3331⟩,(R Z4738 u14 14)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4892,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u92 Z1370 92),(R (R Z5531 u93 93) u127 127),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2560,Z6150,Z2560,Z2560⟩,⟨Z3642,Z7062,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5034 u14 14) u45 45),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1698 65),Z5639,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2833,(R Z6420 u83 83),Z2833,Z2833⟩,⟨Z3886,(R (R Z7535 u82 82) u108 108),Z3886,Z3886⟩⟩,⟨⟨(R u80 Z681 80),Z5301,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R Z1921 u102 102),(R (R (R Z5742 u38 38) u102 102) u127 127),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u121 Z3047 121),Z6642,(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R (R Z4470 u38 38) u102 102),(R Z7808 u108 108),(R (R Z4470 u38 38) u102 102),(R (R Z4470 u38 38) u102 102)⟩⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5429 u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2210,(R Z5956 u68 68),Z2210,Z2210⟩,⟨Z3380,(R Z6866 u68 68),Z3380,Z3380⟩,Z4782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4823 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1149 7),(R (R Z5458 u38 38) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u42 Z2257 42),(R Z6010 u68 68),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3449,Z6900,Z3449,Z3449⟩⟩,⟨⟨(R Z296 u102 102),(R Z4947 u14 14),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1464,(R (R (R Z5571 u48 48) u93 93) u127 127),Z1464,Z1464⟩,⟨Z2656,Z6232,Z2656,Z2656⟩,⟨Z3756,(R Z7154 u108 108),Z3756,Z3756⟩⟩,⟨⟨Z493,Z5220,Z493,Z493⟩,⟨Z1768,(R (R Z5661 u38 38) u102 102),Z1768,Z1768⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6482,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R Z4062 u14 14),(R Z7615 u83 83),(R Z4062 u14 14),(R Z4062 u14 14)⟩⟩,⟨⟨(R u80 (R Z809 u79 79) 80),(R Z5328 u93 93),(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨(R u71 Z2019 71),Z5811,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3203 126),(R (R Z6727 u68 68) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R (R Z4550 u38 38) u102 102) u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4842 u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1235,(R Z5491 u48 48),Z1235,Z1235⟩,⟨(R Z2426 u48 48),(R Z6052 u83 83),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3531,(R Z6965 u83 83),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4971 u14 14) u45 45) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1563,(R Z5591 u48 48),Z1563,Z1563⟩,⟨(R u116 (R u84 Z2712 84) 116),(R (R Z6350 u82 82) u83 83),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3821,(R Z7268 u108 108),Z3821,Z3821⟩⟩,⟨⟨Z543,Z5243,Z543,Z543⟩,⟨Z1816,Z5699,Z1816,Z1816⟩,⟨(R u121 Z2951 121),(R Z6522 u88 88),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4270 u38 38) u102 102),(R Z7705 u88 88),(R (R Z4270 u38 38) u102 102),(R (R Z4270 u38 38) u102 102)⟩⟩,⟨⟨(R Z887 u20 20),(R Z5362 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2078 u102 102),(R Z5839 u48 48),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R Z3315 u127 127),(R (R Z6760 u68 68) u108 108),(R Z3315 u127 127),(R Z3315 u127 127)⟩,Z4694⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4872,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5512 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2509 57),Z6108,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,(R Z7023 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5000 u14 14),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u92 (R u80 Z1644 80) 92),Z5623,(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨Z2771,(R (R Z6386 u82 82) u108 108),Z2771,Z2771⟩,⟨Z3861,(R Z7366 u108 108),Z3861,Z3861⟩⟩,⟨⟨Z599,(R Z5284 u127 127),Z599,Z599⟩,⟨(R u116 Z1847 116),(R (R (R Z5729 u38 38) u45 45) u102 102),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6610,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨(R (R (R Z4379 u38 38) u93 93) u102 102),Z7775,(R (R (R Z4379 u38 38) u93 93) u102 102),(R (R (R Z4379 u38 38) u93 93) u102 102)⟩⟩,⟨⟨Z1053,Z5415,Z1053,Z1053⟩,⟨(R u46 (R u42 Z2143 42) 46),(R Z5861 u127 127),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨Z3339,(R Z6850 u68 68),Z3339,Z3339⟩,(R Z4749 u14 14)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4897 u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R (R Z5536 u38 38) u93 93) u102 102),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u116 Z2598 116),Z6168,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3649,(R Z7088 u82 82),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5040 u14 14) u48 48),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1704 65),Z5643,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2839,(R Z6430 u83 83),Z2839,Z2839⟩,⟨(R Z3976 u14 14),(R (R Z7548 u82 82) u108 108),(R Z3976 u14 14),(R Z3976 u14 14)⟩⟩,⟨⟨(R u80 Z692 80),Z5305,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u7 Z1981 7),(R (R (R Z5746 u38 38) u102 102) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3060 121),Z6656,(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨Z4494,Z7824,Z4494,Z4494⟩⟩,⟨⟨(R (R Z1123 u82 82) u88 88),Z5434,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2233,(R Z5968 u68 68),Z2233,Z2233⟩,⟨Z3386,(R Z6875 u68 68),Z3386,Z3386⟩,Z4790⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4827 u38 38) u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1177 u83 83) u88 88),(R (R Z5462 u38 38) u102 102),(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨Z2334,(R Z6018 u68 68),Z2334,Z2334⟩,⟨Z3495,Z6911,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z305 7),(R Z4954 u14 14),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5576 u93 93) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u116 Z2695 116),(R Z6244 u83 83),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3776,Z7182,Z3776,Z3776⟩⟩,⟨⟨Z500,(R (R (R Z5224 u38 38) u93 93) u102 102),Z500,Z500⟩,⟨Z1782,Z5677,Z1782,Z1782⟩,⟨(R u116 Z2910 116),(R Z6498 u88 88),(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨(R Z4098 u14 14),(R Z7637 u88 88),(R Z4098 u14 14),(R Z4098 u14 14)⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5339 u93 93) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z2024,(R (R Z5819 u45 45) u48 48),Z2024,Z2024⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6739 u68 68),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,Z4603⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4848 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1248 57),(R Z5498 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2432,Z6066,Z2432,Z2432⟩,⟨Z3550,Z6976,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4976 u14 14) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1574,(R (R (R Z5600 u38 38) u45 45) u102 102),Z1574,Z1574⟩,⟨Z2738,(R (R Z6358 u82 82) u88 88),Z2738,Z2738⟩,⟨Z3826,Z7278,Z3826,Z3826⟩⟩,⟨⟨Z548,(R (R Z5247 u38 38) u102 102),Z548,Z548⟩,⟨Z1820,(R Z5704 u127 127),Z1820,Z1820⟩,⟨(R u121 Z2955 121),Z6570,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4317,(R Z7713 u88 88),Z4317,Z4317⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5369 u38 38) u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2082 u102 102),(R (R Z5846 u48 48) u127 127),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3320,(R (R Z6800 u68 68) u82 82),Z3320,Z3320⟩,(R Z4706 u127 127)⟩⟩,⟨⟨⟨Z88,(R (R Z4882 u45 45) u127 127),Z88,Z88⟩,⟨(R Z1339 u82 82),(R Z5516 u93 93),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u57 Z2518 57),Z6124,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3610,(R Z7033 u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5006 u14 14) u38 38) u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u1 Z1666 1),(R Z5629 u45 45),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2809 126),(R Z6400 u82 82),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3866,(R Z7384 u108 108),Z3866,Z3866⟩⟩,⟨⟨(R Z625 u45 45),(R Z5289 u45 45),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1871,(R (R (R Z5733 u38 38) u48 48) u102 102),Z1871,Z1871⟩,⟨(R u57 Z3022 57),Z6620,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4406 u93 93),Z7781,(R Z4406 u93 93),(R Z4406 u93 93)⟩⟩,⟨⟨(R Z1073 u93 93),(R (R (R Z5420 u38 38) u93 93) u102 102),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u46 (R u42 Z2154 42) 46),Z5866,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z3353,(R Z6855 u68 68),Z3353,Z3353⟩,Z4772⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4901,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R (R Z5540 u38 38) u93 93) u102 102),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2626,Z6188,Z2626,Z2626⟩,⟨Z3663,(R Z7101 u83 83),Z3663,Z3663⟩⟩,⟨⟨Z440,(R (R Z5055 u14 14) u127 127),Z440,Z440⟩,⟨(R u42 Z1720 42),Z5647,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2851,(R Z6438 u83 83),Z2851,Z2851⟩,⟨Z4002,(R Z7572 u83 83),Z4002,Z4002⟩⟩,⟨⟨(R u7 Z720 7),(R Z5309 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1990 7),(R (R (R Z5751 u38 38) u102 102) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6672,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R Z4510 u127 127),(R Z7843 u108 108),(R Z4510 u127 127),(R Z4510 u127 127)⟩⟩,⟨⟨(R Z1127 u82 82),Z5438,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R Z2237 u108 108),(R (R Z5980 u68 68) u83 83),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3422,Z6885,Z3422,Z3422⟩,(R (R Z4802 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4832,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1198,Z5478,Z1198,Z1198⟩,⟨(R Z2344 u110 110),Z6030,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3503,Z6920,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z310 7),(R Z4960 u14 14),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u126 Z1545 126),(R (R Z5580 u93 93) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6264,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3783,(R (R Z7223 u83 83) u108 108),Z3783,Z3783⟩⟩,⟨⟨Z515,(R Z5231 u93 93),Z515,Z515⟩,⟨Z1790,(R Z5685 u45 45),Z1790,Z1790⟩,⟨(R u57 Z2939 57),(R Z6506 u88 88),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4114 u14 14),(R Z7663 u108 108),(R Z4114 u14 14),(R Z4114 u14 14)⟩⟩,⟨⟨(R u1 Z828 1),(R Z5344 u45 45),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z2053 u38 38),(R Z5829 u45 45),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6743 u68 68),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4619 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4854 u38 38) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1270 121),Z5503,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6080,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3568,(R Z6987 u88 88),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4983 u14 14) u45 45),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5604 u38 38) u102 102),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6370 u82 82),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3830,(R Z7314 u82 82),Z3830,Z3830⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z5255,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1827,(R (R Z5720 u38 38) u102 102),Z1827,Z1827⟩,⟨(R u121 Z2959 121),Z6580,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4326 u38 38) u102 102),(R (R Z7719 u88 88) u108 108),(R (R Z4326 u38 38) u102 102),(R (R Z4326 u38 38) u102 102)⟩⟩,⟨⟨Z943,(R Z5383 u48 48),Z943,Z943⟩,⟨(R u121 Z2121 121),(R Z5850 u48 48),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3325,(R (R (R Z6814 u68 68) u83 83) u108 108),Z3325,Z3325⟩,(R Z4720 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4888 u48 48) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1361,(R (R Z5520 u93 93) u127 127),Z1361,Z1361⟩,⟨(R u121 Z2542 121),Z6136,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3616,Z7044,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z5010 u14 14) u38 38) u102 102),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u65 Z1689 65),(R Z5634 u48 48),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2825,(R (R Z6408 u83 83) u88 88),Z2825,Z2825⟩,⟨Z3881,(R (R Z7508 u82 82) u108 108),Z3881,Z3881⟩⟩,⟨⟨(R Z650 u93 93),(R Z5296 u48 48),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1911,(R (R (R (R Z5737 u38 38) u48 48) u102 102) u127 127),Z1911,Z1911⟩,⟨(R u57 Z3032 57),Z6632,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4455,(R Z7793 u108 108),Z4455,Z4455⟩⟩,⟨⟨Z1077,(R Z5425 u93 93),Z1077,Z1077⟩,⟨Z2196,(R Z5870 u127 127),Z2196,Z2196⟩,⟨Z3372,(R (R Z6859 u68 68) u108 108),Z3372,Z3372⟩,(R Z4777 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4926 u14 14) u38 38) u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R (R Z5559 u45 45) u48 48) u93 93),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2633,Z6206,Z2633,Z2633⟩,⟨Z3691,(R Z7122 u88 88),Z3691,Z3691⟩⟩,⟨⟨Z478,Z5204,Z478,Z478⟩,⟨Z1754,(R Z5651 u127 127),Z1754,Z1754⟩,⟨(R Z2873 u127 127),(R Z6452 u88 88),(R Z2873 u127 127),(R Z2873 u127 127)⟩,⟨Z4027,(R Z7597 u83 83),Z4027,Z4027⟩⟩,⟨⟨(R u80 Z796 80),(R Z5313 u93 93),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u7 Z1996 7),(R Z5798 u48 48),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 (R u92 Z3115 92) 116),(R Z6690 u108 108),(R u116 (R u92 Z3115 92) 116),(R u116 (R u92 Z3115 92) 116)⟩,(R (R (R Z4525 u38 38) u48 48) u102 102)⟩,⟨⟨(R u7 Z1135 7),(R Z5442 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2241,(R (R Z5988 u68 68) u88 88),Z2241,Z2241⟩,⟨Z3428,(R Z6890 u88 88),Z3428,Z3428⟩,Z4811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4818 u45 45) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1145 7),(R (R Z5455 u38 38) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2251,(R Z6004 u68 68),Z2251,Z2251⟩,⟨Z3445,Z6896,Z3445,Z3445⟩⟩,⟨⟨Z290,(R (R Z4944 u14 14) u45 45),Z290,Z290⟩,⟨(R u92 Z1443 92),(R (R Z5566 u48 48) u93 93),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u116 Z2645 116),(R Z6220 u108 108),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3716,Z7145,Z3716,Z3716⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z5211 u38 38) u102 102),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5658 u38 38) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2878,Z6472,Z2878,Z2878⟩,⟨(R Z4046 u127 127),(R (R Z7608 u83 83) u108 108),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩,⟨⟨(R u80 Z803 80),Z5323,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u71 Z2013 71),Z5807,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3199 126),Z6708,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R Z4542 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4837 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1206,(R (R Z5487 u45 45) u127 127),Z1206,Z1206⟩,⟨Z2420,(R Z6046 u82 82),Z2420,Z2420⟩,⟨Z3521,Z6931,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4966 u14 14) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1556,(R (R Z5586 u93 93) u127 127),Z1556,Z1556⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6282,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3803,Z7259,Z3803,Z3803⟩⟩,⟨⟨Z535,(R (R Z5236 u38 38) u102 102),Z535,Z535⟩,⟨Z1813,(R Z5691 u48 48),Z1813,Z1813⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6516 u88 88),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4234,(R Z7699 u88 88),Z4234,Z4234⟩⟩,⟨⟨Z884,(R Z5351 u127 127),Z884,Z884⟩,⟨Z2074,(R Z5835 u45 45),Z2074,Z2074⟩,⟨(R u126 Z3304 126),(R Z6756 u68 68),(R u126 Z3304 126),(R u126 Z3304 126)⟩,(R Z4654 u48 48)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4869 u48 48),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1288,(R Z5508 u127 127),Z1288,Z1288⟩,⟨(R u80 Z2500 80),Z6100,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3579,(R Z7018 u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z344 7),(R Z4989 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5620,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2767,(R Z6380 u82 82),Z2767,Z2767⟩,⟨Z3858,(R Z7347 u88 88),Z3858,Z3858⟩⟩,⟨⟨(R u92 Z575 92),(R (R Z5264 u38 38) u102 102),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R Z1839 u52 52),(R (R (R Z5726 u38 38) u45 45) u102 102),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2964 121),Z6592,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4355,Z7769,Z4355,Z4355⟩⟩,⟨⟨Z1046,(R Z5407 u127 127),Z1046,Z1046⟩,⟨(R u46 (R u42 Z2137 42) 46),Z5858,(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨Z3333,(R (R (R Z6835 u68 68) u88 88) u108 108),Z3333,Z3333⟩,(R (R Z4743 u14 14) u45 45)⟩⟩,⟨⟨⟨Z163,(R Z4893 u127 127),Z163,Z163⟩,⟨(R u92 Z1373 92),(R (R (R Z5533 u38 38) u93 93) u102 102),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6152,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3644,(R Z7064 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5035 u14 14) u45 45) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1700 65),Z5640,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2836,(R Z6422 u83 83),Z2836,Z2836⟩,⟨Z3927,(R Z7538 u82 82),Z3927,Z3927⟩⟩,⟨⟨Z683,(R Z5302 u127 127),Z683,Z683⟩,⟨(R Z1922 u102 102),(R (R Z5743 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u121 Z3048 121),Z6644,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨Z4478,(R Z7812 u108 108),Z4478,Z4478⟩⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R (R Z5430 u93 93) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2213,(R Z5958 u68 68),Z2213,Z2213⟩,⟨Z3382,(R Z6869 u68 68),Z3382,Z3382⟩,(R Z4783 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4824 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1169 71),(R (R Z5459 u38 38) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u42 Z2258 42),(R Z6012 u68 68),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3488,(R Z6904 u83 83),Z3488,Z3488⟩⟩,⟨⟨(R Z297 u102 102),(R Z4950 u14 14),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5572 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2665 u83 83),(R Z6238 u82 82),(R Z2665 u83 83),(R Z2665 u83 83)⟩,⟨Z3757,(R Z7159 u108 108),Z3757,Z3757⟩⟩,⟨⟨Z496,(R Z5221 u127 127),Z496,Z496⟩,⟨Z1773,(R (R (R Z5662 u38 38) u102 102) u127 127),Z1773,Z1773⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6484,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R (R Z4067 u14 14) u93 93),(R (R Z7619 u83 83) u108 108),(R (R Z4067 u14 14) u93 93),(R (R Z4067 u14 14) u93 93)⟩⟩,⟨⟨Z811,(R (R (R Z5329 u38 38) u93 93) u102 102),Z811,Z811⟩,⟨(R u71 Z2021 71),Z5812,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3204 126),(R Z6731 u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4594 u48 48)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4845,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1239 57),Z5494,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2427 u45 45),Z6056,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3545,(R (R Z6967 u83 83) u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4972 u14 14) u48 48) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1565,Z5595,Z1565,Z1565⟩,⟨(R u116 Z2713 116),(R (R Z6352 u82 82) u83 83),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3823,Z7273,Z3823,Z3823⟩⟩,⟨⟨(R Z544 u79 79),Z5244,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1817,(R Z5701 u127 127),Z1817,Z1817⟩,⟨(R u121 Z2952 121),(R Z6524 u88 88),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4271 u38 38) u102 102),(R Z7706 u88 88),(R (R Z4271 u38 38) u102 102),(R (R Z4271 u38 38) u102 102)⟩⟩,⟨⟨(R Z890 u20 20),(R (R Z5364 u38 38) u102 102),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R Z2079 u102 102),(R (R Z5842 u48 48) u127 127),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3317,(R Z6761 u68 68),Z3317,Z3317⟩,Z4695⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4873,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5513 u45 45) u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2512 57),(R Z6114 u82 82),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3594,Z7024,Z3594,Z3594⟩⟩,⟨⟨Z387,(R (R Z5001 u14 14) u127 127),Z387,Z387⟩,⟨(R u92 (R u80 Z1651 80) 92),(R Z5624 u127 127),(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨(R u126 Z2800 126),(R Z6390 u82 82),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3862,Z7370,Z3862,Z3862⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z5285 u45 45) u48 48),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u116 Z1850 116),(R (R (R Z5730 u38 38) u45 45) u102 102),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u57 Z3019 57),(R Z6614 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4387 u93 93),Z7777,(R Z4387 u93 93),(R Z4387 u93 93)⟩⟩,⟨⟨Z1056,(R Z5416 u127 127),Z1056,Z1056⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z5862 u127 127),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨Z3341,(R Z6851 u68 68),Z3341,Z3341⟩,(R (R Z4750 u14 14) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4898,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u92 Z1423 92),(R (R (R Z5537 u38 38) u93 93) u102 102),(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨(R Z2611 u82 82),Z6172,(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3651,(R Z7089 u82 82),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5046 u14 14) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1706,Z5644,Z1706,Z1706⟩,⟨Z2842,(R Z6432 u83 83),Z2842,Z2842⟩,⟨Z3983,(R (R Z7553 u82 82) u108 108),Z3983,Z3983⟩⟩,⟨⟨(R Z703 u110 110),(R Z5306 u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u7 Z1984 7),(R (R Z5747 u38 38) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3069 u127 127),(R Z6660 u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩,⟨Z4498,(R Z7827 u108 108),Z4498,Z4498⟩⟩,⟨⟨(R (R Z1124 u82 82) u88 88),(R Z5435 u45 45),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2234,(R (R Z5974 u68 68) u82 82),Z2234,Z2234⟩,⟨Z3388,(R (R Z6878 u68 68) u108 108),Z3388,Z3388⟩,Z4794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4829,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1191,(R (R (R Z5463 u38 38) u102 102) u127 127),Z1191,Z1191⟩,⟨Z2336,(R Z6020 u68 68),Z2336,Z2336⟩,⟨Z3498,(R Z6913 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4955 u14 14) u38 38) u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u126 Z1541 126),(R Z5577 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6248,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3778,(R Z7184 u108 108),Z3778,Z3778⟩⟩,⟨⟨Z503,(R (R Z5227 u45 45) u93 93),Z503,Z503⟩,⟨Z1787,Z5678,Z1787,Z1787⟩,⟨(R u116 Z2916 116),(R Z6500 u88 88),(R u116 Z2916 116),(R u116 Z2916 116)⟩,⟨(R Z4102 u14 14),(R (R Z7639 u88 88) u108 108),(R Z4102 u14 14),(R Z4102 u14 14)⟩⟩,⟨⟨(R u1 Z823 1),Z5340,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2030,(R Z5824 u45 45),Z2030,Z2030⟩,⟨Z3231,(R Z6740 u68 68),Z3231,Z3231⟩,Z4607⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4850 u38 38) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1250 57),Z5500,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2438,Z6068,Z2438,Z2438⟩,⟨Z3563,(R Z6978 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4978 u14 14) u93 93) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R (R Z5601 u38 38) u48 48) u102 102),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6360 u82 82) u88 88),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3827,(R Z7279 u108 108),Z3827,Z3827⟩⟩,⟨⟨Z550,Z5249,Z550,Z550⟩,⟨Z1822,(R Z5706 u127 127),Z1822,Z1822⟩,⟨(R u121 Z2956 121),Z6572,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4319,(R (R Z7714 u88 88) u108 108),Z4319,Z4319⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5370 u38 38) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2083,(R Z5847 u48 48),Z2083,Z2083⟩,⟨Z3321,(R (R (R Z6802 u68 68) u82 82) u108 108),Z3321,Z3321⟩,(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4885 u48 48),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1341,(R Z5517 u93 93),Z1341,Z1341⟩,⟨(R u57 Z2521 57),(R Z6126 u88 88),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3613,Z7035,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5007 u14 14) u38 38) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1668 1),(R Z5630 u45 45),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2813 126),(R Z6402 u83 83),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3868,Z7385,Z3868,Z3868⟩⟩,⟨⟨Z632,(R Z5290 u45 45),Z632,Z632⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R (R Z5734 u38 38) u48 48) u102 102),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u57 Z3029 57),Z6626,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R Z4419 u93 93) u127 127),(R Z7783 u108 108),(R (R Z4419 u93 93) u127 127),(R (R Z4419 u93 93) u127 127)⟩⟩,⟨⟨(R Z1074 u93 93),(R Z5422 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z5867 u127 127),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨Z3355,(R Z6856 u68 68),Z3355,Z3355⟩,(R (R Z4773 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4902 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R (R (R Z5541 u38 38) u93 93) u102 102) u127 127),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2629,(R Z6192 u88 88),Z2629,Z2629⟩,⟨Z3665,(R (R Z7103 u83 83) u108 108),Z3665,Z3665⟩⟩,⟨⟨(R u42 Z456 42),Z5195,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u42 Z1726 42),Z5648,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2852,(R Z6440 u83 83),Z2852,Z2852⟩,⟨(R (R Z4005 u38 38) u102 102),(R (R Z7579 u83 83) u88 88),(R (R Z4005 u38 38) u102 102),(R (R Z4005 u38 38) u102 102)⟩⟩,⟨⟨(R u7 Z722 7),Z5310,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1992 7),(R (R (R Z5752 u38 38) u102 102) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6674 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨(R (R Z4518 u38 38) u102 102),(R Z7845 u108 108),(R (R Z4518 u38 38) u102 102),(R (R Z4518 u38 38) u102 102)⟩⟩,⟨⟨(R (R Z1128 u82 82) u88 88),Z5439,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R Z2238 u108 108),(R Z5982 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3424,(R Z6887 u82 82),Z3424,Z3424⟩,Z4804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1202,(R Z5480 u127 127),Z1202,Z1202⟩,⟨(R Z2345 u110 110),Z6032,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3505,Z6924,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z311 7),(R Z4962 u14 14),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u126 Z1546 126),(R Z5581 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6268,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3784,Z7232,Z3784,Z3784⟩⟩,⟨⟨Z517,(R Z5232 u93 93),Z517,Z517⟩,⟨Z1791,(R (R Z5686 u45 45) u127 127),Z1791,Z1791⟩,⟨(R u57 Z2941 57),(R Z6508 u88 88),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4116 u14 14),(R Z7674 u108 108),(R Z4116 u14 14),(R Z4116 u14 14)⟩⟩,⟨⟨(R u65 Z854 65),(R Z5345 u48 48),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2055 u48 48),(R (R Z5831 u45 45) u127 127),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6744 u68 68) u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R Z4633 u45 45)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4855 u38 38) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1271 121),Z5504,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6082,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3570,(R (R Z6988 u88 88) u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4984 u14 14) u48 48),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5605 u38 38) u102 102),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2757,(R Z6372 u82 82),Z2757,Z2757⟩,⟨Z3832,(R Z7326 u83 83),Z3832,Z3832⟩⟩,⟨⟨(R Z570 u28 28),(R Z5257 u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1829,(R (R Z5721 u38 38) u102 102),Z1829,Z1829⟩,⟨(R u121 Z2960 121),Z6584,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4327 u38 38) u102 102),(R Z7722 u88 88),(R (R Z4327 u38 38) u102 102),(R (R Z4327 u38 38) u102 102)⟩⟩,⟨⟨Z1023,(R Z5393 u45 45),Z1023,Z1023⟩,⟨(R u121 Z2123 121),(R (R Z5851 u48 48) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3326,(R (R Z6815 u68 68) u83 83),Z3326,Z3326⟩,(R Z4727 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4889,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5521 u38 38) u93 93) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2544 121),Z6138,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3617,Z7046,Z3617,Z3617⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R (R Z5011 u14 14) u38 38) u102 102) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u65 Z1692 65),(R Z5635 u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2826,(R Z6414 u83 83),Z2826,Z2826⟩,⟨Z3882,(R (R (R Z7518 u82 82) u88 88) u108 108),Z3882,Z3882⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z5297 u48 48) u127 127),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1914,(R (R Z5738 u38 38) u102 102),Z1914,Z1914⟩,⟨(R u57 Z3033 57),Z6634,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4456,Z7798,Z4456,Z4456⟩⟩,⟨⟨Z1079,(R Z5426 u93 93),Z1079,Z1079⟩,⟨Z2198,(R Z5871 u127 127),Z2198,Z2198⟩,⟨Z3373,(R Z6863 u68 68),Z3373,Z3373⟩,Z4778⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z4929 u14 14) u45 45),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R Z5561 u45 45) u93 93),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R Z2634 u52 52),Z6208,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3694,(R (R Z7124 u88 88) u108 108),Z3694,Z3694⟩⟩,⟨⟨Z483,Z5205,Z483,Z483⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5652 u127 127),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2874,Z6460,Z2874,Z2874⟩,⟨Z4030,(R Z7599 u83 83),Z4030,Z4030⟩⟩,⟨⟨(R u80 Z797 80),Z5314,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u7 Z1997 7),(R Z5799 u48 48),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6692 u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R (R (R Z4527 u38 38) u48 48) u102 102)⟩,⟨⟨(R u7 Z1137 7),(R (R Z5443 u38 38) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u42 Z2244 42),(R Z5994 u68 68),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3430,Z6892,Z3430,Z3430⟩,(R Z4812 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4820 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1146 7),(R (R (R Z5456 u38 38) u45 45) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2252,(R Z6006 u68 68),Z2252,Z2252⟩,⟨Z3446,(R Z6897 u108 108),Z3446,Z3446⟩⟩,⟨⟨Z294,(R (R Z4945 u14 14) u48 48),Z294,Z294⟩,⟨Z1458,(R (R Z5568 u48 48) u93 93),Z1458,Z1458⟩,⟨(R u116 Z2647 116),Z6222,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3752,(R Z7148 u108 108),Z3752,Z3752⟩⟩,⟨⟨(R Z491 u106 106),Z5217,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z5659 u38 38) u102 102),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2888,Z6476,Z2888,Z2888⟩,⟨(R Z4058 u14 14),(R Z7613 u83 83),(R Z4058 u14 14),(R Z4058 u14 14)⟩⟩,⟨⟨(R u80 (R Z805 u79 79) 80),(R Z5326 u127 127),(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨(R u71 Z2016 71),Z5809,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3200 126),(R Z6713 u68 68),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R Z4546 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4838 u38 38) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1207 u20 20),(R Z5488 u48 48),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z6048 u82 82),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3522,(R Z6953 u82 82),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4967 u14 14) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1557,(R (R Z5587 u38 38) u102 102),Z1557,Z1557⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6284,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3805,(R Z7261 u108 108),Z3805,Z3805⟩⟩,⟨⟨(R Z540 u79 79),Z5241,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1814,(R (R Z5692 u48 48) u127 127),Z1814,Z1814⟩,⟨(R u121 Z2949 121),(R (R Z6518 u88 88) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4240,(R (R Z7701 u88 88) u108 108),Z4240,Z4240⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5352 u38 38) u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2076,(R (R Z5836 u45 45) u127 127),Z2076,Z2076⟩,⟨(R u126 Z3305 126),(R Z6757 u68 68),(R u126 Z3305 126),(R u126 Z3305 126)⟩,(R Z4666 u48 48)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4870,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1296,(R Z5509 u93 93),Z1296,Z1296⟩,⟨(R (R Z2501 u108 108) u110 110),Z6102,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3589,Z7019,Z3589,Z3589⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4990 u14 14) u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5621,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2769,(R Z6382 u82 82),Z2769,Z2769⟩,⟨Z3859,(R (R Z7349 u88 88) u108 108),Z3859,Z3859⟩⟩,⟨⟨(R u92 (R u80 Z578 80) 92),(R (R (R Z5267 u38 38) u102 102) u127 127),(R u92 (R u80 Z578 80) 92),(R u92 (R u80 Z578 80) 92)⟩,⟨(R Z1843 u52 52),(R (R (R Z5727 u38 38) u45 45) u102 102),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6600,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4374 u93 93),Z7771,(R Z4374 u93 93),(R Z4374 u93 93)⟩⟩,⟨⟨Z1047,Z5409,Z1047,Z1047⟩,⟨(R u42 Z2138 42),(R Z5859 u127 127),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3335,(R Z6848 u68 68),Z3335,Z3335⟩,(R Z4745 u14 14)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4894,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1386,(R (R (R (R Z5534 u38 38) u45 45) u93 93) u102 102),Z1386,Z1386⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6160,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3645,(R (R Z7082 u82 82) u83 83),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5037 u14 14) u48 48),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1701 65),Z5641,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2837,(R Z6424 u83 83),Z2837,Z2837⟩,⟨Z3939,(R (R Z7542 u82 82) u108 108),Z3939,Z3939⟩⟩,⟨⟨(R u80 Z689 80),Z5303,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1923,(R (R Z5744 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u121 Z3058 121),Z6650,(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R Z4486 u48 48),(R Z7814 u108 108),(R Z4486 u48 48),(R Z4486 u48 48)⟩⟩,⟨⟨Z1110,Z5431,Z1110,Z1110⟩,⟨Z2226,(R Z5960 u68 68),Z2226,Z2226⟩,⟨Z3384,(R (R Z6870 u68 68) u108 108),Z3384,Z3384⟩,Z4786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4825 u93 93) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1171 71),(R (R Z5460 u38 38) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2262,(R (R Z6014 u68 68) u108 108),Z2262,Z2262⟩,⟨Z3489,Z6905,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4952 u14 14) u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5573 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u116 Z2693 116),(R Z6240 u82 82),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3763,(R Z7163 u108 108),Z3763,Z3763⟩⟩,⟨⟨Z497,(R Z5222 u93 93),Z497,Z497⟩,⟨Z1777,(R Z5673 u48 48),Z1777,Z1777⟩,⟨(R u116 Z2905 116),Z6490,(R u116 Z2905 116),(R u116 Z2905 116)⟩,⟨(R Z4071 u14 14),(R (R Z7623 u83 83) u108 108),(R Z4071 u14 14),(R Z4071 u14 14)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5335 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2022 71),Z5814,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3206 126),(R (R Z6734 u68 68) u82 82),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4599⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4846,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1242 57),Z5496,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2428,(R Z6058 u88 88),Z2428,Z2428⟩,⟨Z3546,(R Z6968 u83 83),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4973 u14 14) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1566,(R Z5597 u127 127),Z1566,Z1566⟩,⟨Z2719,(R Z6354 u82 82),Z2719,Z2719⟩,⟨Z3824,(R Z7274 u108 108),Z3824,Z3824⟩⟩,⟨⟨(R Z545 u79 79),Z5245,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1818,Z5702,Z1818,Z1818⟩,⟨(R u121 Z2953 121),(R Z6530 u88 88),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4278,(R (R Z7708 u88 88) u108 108),Z4278,Z4278⟩⟩,⟨⟨Z932,(R (R (R Z5366 u38 38) u48 48) u102 102),Z932,Z932⟩,⟨(R Z2080 u102 102),(R Z5843 u48 48),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3318,(R Z6773 u68 68),Z3318,Z3318⟩,Z4698⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4874,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 Z1317 92),(R (R Z5514 u48 48) u93 93),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u57 Z2515 57),(R Z6118 u83 83),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3596,Z7026,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z5004 u14 14) u38 38) u45 45) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1659,(R Z5627 u45 45),Z1659,Z1659⟩,⟨(R u126 Z2803 126),(R Z6392 u82 82),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3863,Z7377,Z3863,Z3863⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z5287 u45 45),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u116 Z1856 116),(R (R (R (R Z5731 u38 38) u45 45) u102 102) u127 127),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u57 Z3020 57),(R Z6616 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4390 u45 45) u93 93),(R Z7778 u108 108),(R (R Z4390 u45 45) u93 93),(R (R Z4390 u45 45) u93 93)⟩⟩,⟨⟨Z1062,(R Z5418 u93 93),Z1062,Z1062⟩,⟨(R u46 (R u42 Z2149 42) 46),Z5863,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨Z3351,(R (R Z6852 u68 68) u108 108),Z3351,Z3351⟩,(R Z4770 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4899,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R (R Z5538 u38 38) u93 93) u102 102),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2613,(R Z6180 u82 82),Z2613,Z2613⟩,⟨Z3653,(R (R Z7091 u82 82) u108 108),Z3653,Z3653⟩⟩,⟨⟨(R u65 Z431 65),(R Z5051 u14 14),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1712,Z5645,Z1712,Z1712⟩,⟨Z2843,(R (R Z6434 u83 83) u108 108),Z2843,Z2843⟩,⟨(R Z3995 u93 93),(R (R Z7557 u82 82) u108 108),(R Z3995 u93 93),(R Z3995 u93 93)⟩⟩,⟨⟨(R u7 Z716 7),Z5307,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1986 7),(R (R (R Z5749 u38 38) u102 102) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,Z6662,Z3071,Z3071⟩,⟨Z4502,(R Z7837 u108 108),Z4502,Z4502⟩⟩,⟨⟨(R (R Z1125 u82 82) u88 88),(R Z5436 u48 48),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2235,(R (R Z5976 u68 68) u82 82),Z2235,Z2235⟩,⟨Z3390,(R (R Z6880 u68 68) u108 108),Z3390,Z3390⟩,(R Z4799 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4830 u45 45),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1196,Z5475,Z1196,Z1196⟩,⟨Z2339,(R Z6026 u68 68),Z2339,Z2339⟩,⟨Z3500,Z6916,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4958 u14 14) u45 45),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u126 Z1542 126),(R Z5578 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u116 Z2697 116),(R Z6252 u88 88),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3780,(R (R Z7211 u82 82) u108 108),Z3780,Z3780⟩⟩,⟨⟨Z512,(R (R Z5228 u48 48) u93 93),Z512,Z512⟩,⟨Z1788,(R Z5679 u127 127),Z1788,Z1788⟩,⟨(R u116 Z2921 116),(R Z6502 u88 88),(R u116 Z2921 116),(R u116 Z2921 116)⟩,⟨(R Z4110 u14 14),Z7654,(R Z4110 u14 14),(R Z4110 u14 14)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5341 u38 38) u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2036,(R Z5825 u45 45),Z2036,Z2036⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6741 u68 68),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4611⟩⟩,⟨⟨⟨Z35,(R (R (R Z4852 u38 38) u48 48) u102 102),Z35,Z35⟩,⟨(R u57 Z1251 57),Z5501,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6070,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3564,Z6979,Z3564,Z3564⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R (R Z4980 u14 14) u38 38) u102 102),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5602 u38 38) u102 102),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6366 u82 82),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3828,(R Z7283 u108 108),Z3828,Z3828⟩⟩,⟨⟨Z555,(R Z5251 u48 48),Z555,Z555⟩,⟨Z1823,(R (R (R Z5718 u38 38) u48 48) u102 102),Z1823,Z1823⟩,⟨(R u121 Z2957 121),Z6574,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4322,(R Z7715 u88 88),Z4322,Z4322⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z5371 u38 38) u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5848 u48 48),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z3322,(R (R Z6811 u68 68) u83 83),Z3322,Z3322⟩,(R Z4718 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4886 u48 48),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1355,(R Z5518 u93 93),Z1355,Z1355⟩,⟨(R u121 Z2538 121),(R Z6128 u88 88),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3614,(R Z7039 u82 82),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z5008 u14 14) u38 38) u102 102),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u1 Z1672 1),(R (R Z5631 u45 45) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2816 126),(R Z6404 u83 83),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3875,(R (R Z7495 u82 82) u83 83),Z3875,Z3875⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R Z5291 u45 45) u127 127),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R Z1894 u38 38),(R (R (R Z5735 u38 38) u48 48) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z3030 57),Z6628,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R (R Z4426 u38 38) u102 102),(R Z7787 u108 108),(R (R Z4426 u38 38) u102 102),(R (R Z4426 u38 38) u102 102)⟩⟩,⟨⟨(R Z1075 u93 93),(R (R Z5423 u45 45) u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2189,(R Z5868 u127 127),Z2189,Z2189⟩,⟨Z3357,(R Z6857 u68 68),Z3357,Z3357⟩,Z4775⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4903 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u92 Z1430 92),(R Z5556 u93 93),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2631,Z6200,Z2631,Z2631⟩,⟨Z3670,Z7112,Z3670,Z3670⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z5197 u38 38) u102 102),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u42 Z1732 42),(R Z5649 u127 127),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨Z2863,(R Z6446 u83 83),Z2863,Z2863⟩,⟨Z4014,(R (R Z7582 u83 83) u88 88),Z4014,Z4014⟩⟩,⟨⟨(R u7 Z723 7),(R Z5311 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1993 7),(R Z5794 u45 45),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6680,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4519 u38 38) u102 102)⟩,⟨⟨Z1129,Z5440,Z1129,Z1129⟩,⟨(R Z2239 u108 108),(R Z5984 u68 68),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3425,(R Z6888 u83 83),Z3425,Z3425⟩,Z4807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4834,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1203 u20 20),(R (R Z5481 u45 45) u48 48),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2346 u110 110),Z6034,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3506,Z6925,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z314 7),(R Z4963 u14 14),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1547 u93 93),(R (R Z5583 u93 93) u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6272,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3786,(R Z7234 u108 108),Z3786,Z3786⟩⟩,⟨⟨Z518,(R Z5233 u93 93),Z518,Z518⟩,⟨Z1799,(R Z5687 u48 48),Z1799,Z1799⟩,⟨(R u57 Z2945 57),(R Z6510 u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4119 u14 14) u127 127),(R Z7682 u108 108),(R (R Z4119 u14 14) u127 127),(R (R Z4119 u14 14) u127 127)⟩⟩,⟨⟨(R u65 Z856 65),Z5346,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z2056 u38 38) u48 48),(R Z5832 u45 45),(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R u126 Z3301 126),(R Z6747 u68 68),(R u126 Z3301 126),(R u126 Z3301 126)⟩,(R (R Z4645 u45 45) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4856 u38 38) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1276 121),(R Z5505 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2488,Z6084,Z2488,Z2488⟩,⟨Z3572,Z7001,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z338 7),(R Z4985 u14 14),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1606,(R (R Z5606 u38 38) u102 102),Z1606,Z1606⟩,⟨Z2758,(R Z6374 u82 82),Z2758,Z2758⟩,⟨Z3833,Z7336,Z3833,Z3833⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z5259 u38 38) u102 102),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1831,(R (R Z5722 u38 38) u102 102),Z1831,Z1831⟩,⟨(R u121 Z2961 121),(R Z6586 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4334,(R (R Z7723 u88 88) u108 108),Z4334,Z4334⟩⟩,⟨⟨Z1025,(R Z5395 u45 45),Z1025,Z1025⟩,⟨(R u121 Z2125 121),(R (R Z5852 u48 48) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3327,(R Z6823 u68 68),Z3327,Z3327⟩,(R Z4734 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4890,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1364 u28 28),(R (R Z5525 u48 48) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2547 121),Z6144,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3619,Z7047,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z415 65),(R Z5023 u14 14),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1694 65),(R Z5636 u48 48),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2827,(R Z6416 u83 83),Z2827,Z2827⟩,⟨Z3883,(R Z7531 u82 82),Z3883,Z3883⟩⟩,⟨⟨(R u80 Z679 80),Z5298,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1919 u102 102),(R (R Z5740 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z3034 57),Z6636,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4457,(R Z7799 u108 108),Z4457,Z4457⟩⟩,⟨⟨Z1082,(R Z5427 u93 93),Z1082,Z1082⟩,⟨Z2202,(R Z5872 u127 127),Z2202,Z2202⟩,⟨Z3375,(R Z6864 u68 68),Z3375,Z3375⟩,Z4779⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z4934 u14 14),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z5562 u45 45) u93 93),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R Z2635 u52 52),Z6212,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3696,Z7137,Z3696,Z3696⟩⟩,⟨⟨Z487,(R Z5208 u93 93),Z487,Z487⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R (R Z5655 u38 38) u45 45) u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2875 u127 127),Z6464,(R Z2875 u127 127),(R Z2875 u127 127)⟩,⟨Z4038,(R (R Z7601 u83 83) u108 108),Z4038,Z4038⟩⟩,⟨⟨(R u80 Z799 80),Z5315,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u71 Z2007 71),(R Z5800 u48 48),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6698 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4530 u38 38) u102 102)⟩,⟨⟨(R u7 Z1139 7),Z5449,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u42 Z2245 42),(R Z5996 u68 68),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3437,Z6893,Z3437,Z3437⟩,(R Z4813 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4822 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1148 7),(R (R (R Z5457 u38 38) u48 48) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u42 Z2256 42),(R Z6008 u68 68),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3447,Z6898,Z3447,Z3447⟩⟩,⟨⟨(R Z295 u102 102),(R Z4946 u14 14),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1461,(R (R Z5569 u48 48) u93 93),Z1461,Z1461⟩,⟨Z2651,Z6224,Z2651,Z2651⟩,⟨Z3754,Z7153,Z3754,Z3754⟩⟩,⟨⟨(R Z492 u106 106),Z5218,(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1765,(R (R Z5660 u38 38) u102 102),Z1765,Z1765⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6480 u108 108),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R Z4060 u14 14),(R (R Z7614 u83 83) u108 108),(R Z4060 u14 14),(R Z4060 u14 14)⟩⟩,⟨⟨(R u80 (R Z806 u79 79) 80),(R Z5327 u93 93),(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨(R u71 Z2018 71),(R Z5810 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3201 126),(R Z6725 u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R Z4547 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4840,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1208 u20 20),(R Z5490 u48 48),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R Z2425 u45 45) u48 48),(R Z6050 u83 83),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3524,(R (R Z6955 u82 82) u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z4968 u14 14) u38 38) u93 93) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1560,Z5589,Z1560,Z1560⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6292,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3806,Z7265,Z3806,Z3806⟩⟩,⟨⟨(R Z541 u79 79),Z5242,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1815,Z5698,Z1815,Z1815⟩,⟨(R u121 Z2950 121),(R (R Z6520 u88 88) u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4266,(R Z7704 u88 88),Z4266,Z4266⟩⟩,⟨⟨(R Z886 u20 20),(R Z5356 u48 48),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z2077 u102 102),(R (R Z5837 u45 45) u127 127),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u126 Z3306 126),(R Z6758 u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z4674⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4871,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5510 u38 38) u93 93) u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2507,Z6104,Z2507,Z2507⟩,⟨Z3591,Z7022,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4991 u14 14) u38 38) u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u92 (R u80 Z1638 80) 92),Z5622,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨Z2770,(R Z6384 u82 82),Z2770,Z2770⟩,⟨Z3860,Z7364,Z3860,Z3860⟩⟩,⟨⟨(R u92 (R u80 Z584 80) 92),Z5283,(R u92 (R u80 Z584 80) 92),(R u92 (R u80 Z584 80) 92)⟩,⟨Z1845,(R (R (R Z5728 u38 38) u45 45) u102 102),Z1845,Z1845⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6602,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R (R Z4377 u38 38) u93 93) u102 102),(R Z7772 u108 108),(R (R (R Z4377 u38 38) u93 93) u102 102),(R (R (R Z4377 u38 38) u93 93) u102 102)⟩⟩,⟨⟨Z1049,(R Z5414 u127 127),Z1049,Z1049⟩,⟨(R u46 (R u42 Z2141 42) 46),Z5860,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨Z3337,(R Z6849 u68 68),Z3337,Z3337⟩,(R Z4746 u14 14)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4896,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1393 u83 83),(R (R (R (R Z5535 u38 38) u48 48) u93 93) u102 102),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6166,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3647,(R (R Z7084 u82 82) u88 88),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5039 u14 14) u48 48),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1703 65),(R Z5642 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2838,(R Z6428 u83 83),Z2838,Z2838⟩,⟨(R Z3974 u14 14),(R Z7547 u82 82),(R Z3974 u14 14),(R Z3974 u14 14)⟩⟩,⟨⟨(R u80 Z690 80),Z5304,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1977,(R (R Z5745 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u121 Z3059 121),Z6652,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨Z4490,(R Z7823 u108 108),Z4490,Z4490⟩⟩,⟨⟨Z1112,(R (R Z5432 u38 38) u102 102),Z1112,Z1112⟩,⟨Z2230,(R Z5964 u68 68),Z2230,Z2230⟩,⟨Z3385,(R (R Z6874 u68 68) u108 108),Z3385,Z3385⟩,(R (R Z4788 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4826,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1175 71),(R (R Z5461 u38 38) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2332,(R (R Z6016 u68 68) u108 108),Z2332,Z2332⟩,⟨Z3491,Z6910,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z304 7),(R Z4953 u14 14),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5574 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u116 Z2694 116),(R Z6242 u83 83),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3775,Z7176,Z3775,Z3775⟩⟩,⟨⟨Z499,(R Z5223 u93 93),Z499,Z499⟩,⟨Z1779,Z5676,Z1779,Z1779⟩,⟨(R u116 Z2909 116),Z6492,(R u116 Z2909 116),(R u116 Z2909 116)⟩,⟨(R Z4086 u14 14),(R (R Z7627 u83 83) u108 108),(R Z4086 u14 14),(R Z4086 u14 14)⟩⟩,⟨⟨(R u1 Z817 1),(R Z5337 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2023 71),(R Z5815 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3208 126),(R (R Z6735 u68 68) u83 83),(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4602⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4847,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1245 57),Z5497,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2429,(R Z6060 u88 88),Z2429,Z2429⟩,⟨Z3547,Z6975,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4975 u14 14) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1569,(R (R Z5599 u38 38) u102 102),Z1569,Z1569⟩,⟨Z2735,(R Z6356 u82 82),Z2735,Z2735⟩,⟨Z3825,Z7275,Z3825,Z3825⟩⟩,⟨⟨Z546,(R Z5246 u127 127),Z546,Z546⟩,⟨Z1819,Z5703,Z1819,Z1819⟩,⟨(R u121 Z2954 121),(R Z6532 u88 88),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4311 u127 127),(R Z7712 u88 88),(R Z4311 u127 127),(R Z4311 u127 127)⟩⟩,⟨⟨Z935,(R (R Z5368 u38 38) u102 102),Z935,Z935⟩,⟨Z2081,(R Z5844 u48 48),Z2081,Z2081⟩,⟨Z3319,(R (R Z6775 u68 68) u108 108),Z3319,Z3319⟩,Z4702⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4875 u127 127),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u92 Z1326 92),(R Z5515 u93 93),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u57 Z2516 57),(R Z6120 u83 83),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3608,(R Z7027 u108 108),Z3608,Z3608⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z5005 u14 14) u38 38) u48 48) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1663 1),(R Z5628 u45 45),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2807 126),(R Z6398 u82 82),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3864,(R Z7379 u108 108),Z3864,Z3864⟩⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R Z5288 u45 45),(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R (R Z5732 u38 38) u48 48) u102 102),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u57 Z3021 57),Z6618,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4402 u93 93),Z7779,(R Z4402 u93 93),(R Z4402 u93 93)⟩⟩,⟨⟨(R Z1070 u93 93),(R Z5419 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u42 Z2151 42),Z5864,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3352,(R Z6853 u68 68),Z3352,Z3352⟩,Z4771⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4900 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u92 Z1427 92),(R (R (R Z5539 u38 38) u93 93) u102 102),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2625,(R Z6184 u83 83),Z2625,Z2625⟩,⟨Z3656,(R Z7100 u83 83),Z3656,Z3656⟩⟩,⟨⟨Z436,(R (R Z5053 u14 14) u127 127),Z436,Z436⟩,⟨Z1715,(R Z5646 u127 127),Z1715,Z1715⟩,⟨Z2848,(R (R Z6436 u83 83) u108 108),Z2848,Z2848⟩,⟨Z3999,(R (R Z7561 u82 82) u108 108),Z3999,Z3999⟩⟩,⟨⟨(R u7 Z719 7),Z5308,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1987 7),(R (R Z5750 u38 38) u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6664,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨Z4506,(R Z7839 u108 108),Z4506,Z4506⟩⟩,⟨⟨(R Z1126 u88 88),Z5437,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R Z2236 u108 108),(R (R Z5978 u68 68) u83 83),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3413,Z6884,Z3413,Z3413⟩,Z4800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4831 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1197,Z5476,Z1197,Z1197⟩,⟨(R Z2342 u110 110),(R Z6028 u68 68),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3501,(R Z6919 u83 83),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4959 u14 14) u48 48),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u126 Z1544 126),(R Z5579 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u116 Z2698 116),Z6260,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3782,(R Z7221 u83 83),Z3782,Z3782⟩⟩,⟨⟨Z514,(R Z5230 u93 93),Z514,Z514⟩,⟨Z1789,(R Z5683 u45 45),Z1789,Z1789⟩,⟨(R Z2928 u88 88),(R Z6504 u88 88),(R Z2928 u88 88),(R Z2928 u88 88)⟩,⟨(R Z4111 u14 14),(R Z7656 u108 108),(R Z4111 u14 14),(R Z4111 u14 14)⟩⟩,⟨⟨(R u1 Z827 1),Z5343,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z5828 u45 45),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6742 u68 68),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4614⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4853 u38 38) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1265 121),(R Z5502 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6076,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3566,(R Z6986 u88 88),Z3566,Z3566⟩⟩,⟨⟨Z334,(R Z4982 u14 14),Z334,Z334⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z5603 u38 38) u102 102),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6368 u82 82),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3829,(R Z7287 u108 108),Z3829,Z3829⟩⟩,⟨⟨Z561,Z5253,Z561,Z561⟩,⟨Z1825,(R (R Z5719 u38 38) u102 102),Z1825,Z1825⟩,⟨(R u121 Z2958 121),Z6576,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4325 u38 38) u102 102),(R Z7718 u88 88),(R (R Z4325 u38 38) u102 102),(R (R Z4325 u38 38) u102 102)⟩⟩,⟨⟨(R Z942 u20 20),(R (R (R Z5372 u38 38) u102 102) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R (R Z5849 u48 48) u127 127),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨Z3324,(R (R Z6812 u68 68) u83 83),Z3324,Z3324⟩,(R Z4719 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4887 u48 48),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1358,(R Z5519 u93 93),Z1358,Z1358⟩,⟨(R u121 Z2541 121),Z6134,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3615,(R Z7040 u83 83),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z5009 u14 14) u38 38) u102 102),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u1 Z1677 1),(R Z5632 u48 48),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2821 u102 102),(R (R Z6406 u83 83) u88 88),(R Z2821 u102 102),(R Z2821 u102 102)⟩,⟨Z3880,(R Z7506 u82 82),Z3880,Z3880⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z5295 u48 48),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R Z1897 u45 45),(R (R (R Z5736 u38 38) u48 48) u102 102),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u57 Z3031 57),Z6630,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4435,(R Z7791 u108 108),Z4435,Z4435⟩⟩,⟨⟨Z1076,(R (R Z5424 u48 48) u93 93),Z1076,Z1076⟩,⟨Z2194,Z5869,Z2194,Z2194⟩,⟨Z3359,(R Z6858 u68 68),Z3359,Z3359⟩,(R Z4776 u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4921 u14 14),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z5558 u93 93) u127 127),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2632,Z6204,Z2632,Z2632⟩,⟨Z3689,(R Z7121 u88 88),Z3689,Z3689⟩⟩,⟨⟨Z472,Z5203,Z472,Z472⟩,⟨Z1741,Z5650,Z1741,Z1741⟩,⟨(R Z2872 u127 127),(R Z6448 u83 83),(R Z2872 u127 127),(R Z2872 u127 127)⟩,⟨(R Z4022 u48 48),(R (R (R Z7584 u83 83) u88 88) u108 108),(R Z4022 u48 48),(R Z4022 u48 48)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5312 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1995 7),(R Z5796 u48 48),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 (R u92 Z3106 92) 116),Z6688,(R u116 (R u92 Z3106 92) 116),(R u116 (R u92 Z3106 92) 116)⟩,(R (R (R Z4524 u38 38) u45 45) u102 102)⟩,⟨⟨(R u7 Z1132 7),Z5441,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2240 u108 108),(R (R Z5986 u68 68) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3427,Z6889,Z3427,Z3427⟩,Z4809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4835,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1204 u20 20),(R Z5484 u45 45),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2347,Z6036,Z2347,Z2347⟩,⟨Z3517,Z6926,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z315 7),(R Z4964 u14 14),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1553,(R Z5584 u93 93),Z1553,Z1553⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6276,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3787,(R Z7242 u88 88),Z3787,Z3787⟩⟩,⟨⟨Z519,(R (R Z5234 u93 93) u127 127),Z519,Z519⟩,⟨Z1805,(R Z5689 u48 48),Z1805,Z1805⟩,⟨(R u57 Z2946 57),(R Z6512 u88 88),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4197 u93 93),(R Z7697 u88 88),(R Z4197 u93 93),(R Z4197 u93 93)⟩⟩,⟨⟨Z873,Z5348,Z873,Z873⟩,⟨Z2061,(R Z5833 u45 45),Z2061,Z2061⟩,⟨(R u126 Z3302 126),(R (R Z6751 u68 68) u83 83),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R (R Z4648 u45 45) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4857 u38 38) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1277 121),Z5506,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u80 Z2489 80),(R Z6086 u108 108),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3574,Z7003,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z340 7),(R Z4987 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5607 u38 38) u102 102) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2761,(R Z6376 u82 82),Z2761,Z2761⟩,⟨Z3835,Z7337,Z3835,Z3835⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R (R Z5261 u38 38) u48 48) u102 102),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1833,(R (R (R Z5724 u38 38) u102 102) u127 127),Z1833,Z1833⟩,⟨(R u121 Z2962 121),(R Z6588 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4342 u48 48),(R (R Z7727 u88 88) u108 108),(R Z4342 u48 48),(R Z4342 u48 48)⟩⟩,⟨⟨Z1032,(R (R Z5396 u45 45) u127 127),Z1032,Z1032⟩,⟨(R u121 Z2126 121),Z5854,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3328,(R (R Z6830 u68 68) u88 88),Z3328,Z3328⟩,(R Z4735 u14 14)⟩⟩,⟨⟨⟨Z156,Z4891,Z156,Z156⟩,⟨(R Z1365 u28 28),(R Z5528 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2548 121),Z6148,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,(R Z7049 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5029 u14 14) u45 45) u48 48),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1695 65),Z5638,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2830,(R Z6418 u83 83),Z2830,Z2830⟩,⟨Z3884,(R Z7533 u82 82),Z3884,Z3884⟩⟩,⟨⟨(R u80 Z680 80),Z5300,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1920 u102 102),(R (R Z5741 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u121 Z3046 121),(R Z6638 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4459,Z7800,Z4459,Z4459⟩⟩,⟨⟨Z1088,(R Z5428 u93 93),Z1088,Z1088⟩,⟨Z2207,(R Z5954 u68 68),Z2207,Z2207⟩,⟨Z3378,(R (R Z6865 u68 68) u108 108),Z3378,Z3378⟩,Z4780⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4935 u14 14),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z5563 u45 45) u93 93),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R Z2637 u52 52),Z6216,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3708,Z7139,Z3708,Z3708⟩⟩,⟨⟨(R Z488 u106 106),Z5209,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R Z1761 u102 102),(R (R (R Z5656 u38 38) u48 48) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2876 u127 127),Z6466,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z4039,(R Z7604 u83 83),Z4039,Z4039⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z5316 u38 38) u102 102),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u71 Z2010 71),Z5802,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3195 126),(R Z6700 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4534 u38 38) u102 102)⟩,⟨⟨(R u7 Z1141 7),Z5451,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u42 Z2246 42),(R Z5998 u68 68),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3441,Z6894,Z3441,Z3441⟩,(R (R (R Z4815 u38 38) u93 93) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26847 ok26847)
