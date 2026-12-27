import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s34042 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1116991672963498036) (lf 6493947549655459119124) (lf 155653)) (node (lf 1450149) (lf 981879282807029804) (lf 1450149) (lf 1450149)) (node (lf 16040714443) (lf 126452293746746) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 134700912672800) (lf 1859795) (lf 1859795))) (node (node (lf 1207006483456303108) (lf 16644137080) (lf 8191120063133374562326) (lf 1207006483456303108)) (node (lf 3959857203) (lf 9150404814656219037748) (lf 3959857203) (lf 3959857203)) (node (lf 1117015867253129368) (lf 13422805064) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3547567) (lf 134703462809670) (lf 3547567) (lf 3547567))) (node (node (lf 1252047979033067543) (lf 10201169944) (lf 7674737335355692335136) (lf 1252047979033067543)) (node (lf 1564735) (lf 9150620987438333214772) (lf 1564735) (lf 1564735)) (node (lf 15772442819) (lf 136355146301546) (lf 15772442819) (lf 15772442819)) (node (lf 3227973) (lf 7674566185375712411656) (lf 3227973) (lf 3227973))) (node (node (lf 1297089471455658008) (lf 85770363158556) (lf 936853183077679166) (lf 1297089471455658008)) (node (lf 1468229559387742274) (lf 8855464076158700388406) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 9224444022773874507946) (lf 1103503963624030216) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3383707) (lf 7674512144379207122956) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 1116992772475125814) (lf 7674584206371291693076) (lf 1335435)) (node (lf 1417261) (lf 109962706092076) (lf 1417261) (lf 1417261)) (node (lf 132506252353737) (lf 1035933474257207360) (lf 132506252353737) (lf 132506252353737)) (node (lf 7986798647) (lf 1130507971215212582) (lf 7986798647) (lf 7986798647))) (node (node (lf 113259362467974) (lf 1053968765970890854) (lf 891795196571336726) (lf 113259362467974)) (node (lf 12685058213) (lf 8043645206227906461748) (lf 12685058213) (lf 12685058213)) (node (lf 9224371956382669815962) (lf 15033172044) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211543) (lf 6272523563778688778248) (lf 3211543) (lf 3211543))) (node (node (lf 10805780631) (lf 8634040080386325397528) (lf 855774096133701668) (lf 10805780631)) (node (lf 175926223028272) (lf 1116992771199549494) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029942616103) (lf 8634103167064992415834) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342675) (lf 8191102041038283653128) (lf 3342675) (lf 3342675))) (node (node (lf 15235063971) (lf 1026906483658948636) (lf 999907975907491910) (lf 15235063971)) (node (lf 44535120453641) (lf 1008911876090232890) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960551) (lf 1130500272888872972) (lf 7449960551) (lf 7449960551)) (node (lf 10201653272) (lf 6125012663782550487052) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 4630814725) (lf 105562445021248) (lf 882786897804951572) (lf 4630814725)) (node (lf 8707709976289488486540) (lf 8412697176895033917484) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134467) (lf 8486484164185122619456) (lf 14430134467) (lf 14430134467)) (node (lf 2056427) (lf 1130512369530224682) (lf 2056427) (lf 2056427))) (node (node (lf 3422740499) (lf 7084324427007554584600) (lf 8191102050933888303130) (lf 3422740499)) (node (lf 105015642841255) (lf 12080218164) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245099727) (lf 1117024657037197388) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195173) (lf 7674512142180183867400) (lf 3195173) (lf 3195173))) (node (node (lf 85772310036618) (lf 7379472334386467536924) (lf 8191246172719034187814) (lf 85772310036618)) (node (lf 5033730115) (lf 9150485880549023481910) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720617126) (lf 1117018060370149476) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539301) (lf 8191210127429340741640) (lf 3539301) (lf 3539301))) (node (node (lf 10773348927599370608644) (lf 8486529180390187106332) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 14027399305) (lf 123151745384506) (lf 14027399305) (lf 14027399305)) (node (lf 62129454063665) (lf 134700107366420) (lf 62129454063665) (lf 62129454063665)) (node (lf 85771235721244) (lf 6494019602851450667020) (lf 85771235721244) (lf 85771235721244)))) (node (node (node (lf 1122313) (lf 117656804573260) (lf 7305631311597431685142) (lf 1122313)) (node (lf 7583834161) (lf 9150638997438796218412) (lf 7583834161) (lf 7583834161)) (node (lf 14430036119) (lf 1053947874377547840) (lf 14430036119) (lf 14430036119)) (node (lf 17249018097) (lf 1103512762401538096) (lf 17249018097) (lf 17249018097))) (node (node (lf 99516339626131) (lf 8486322012608304431128) (lf 7674593220167616217120) (lf 99516339626131)) (node (lf 1581209) (lf 12080627764) (lf 1581209) (lf 1581209)) (node (lf 17248821457) (lf 125359358771296) (lf 17248821457) (lf 17248821457)) (node (lf 3424567) (lf 5903651732698609958920) (lf 3424567) (lf 3424567))) (node (node (lf 88521223397517) (lf 7084369465202851627036) (lf 7453340386469849055280) (lf 88521223397517)) (node (lf 97926681079912863791333380) (lf 12214845494) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925227) (lf 1103469878763061256) (lf 1925227) (lf 1925227)) (node (lf 3482023) (lf 909801898499457032) (lf 3482023) (lf 3482023))) (node (node (lf 1368103) (lf 9150395803058917769260) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 1026940568519524410) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974899) (lf 1130496975293464602) (lf 974899) (lf 974899)) (node (lf 1035922481624170540) (lf 999876090070286348) (lf 1035922481624170540) (lf 1035922481624170540))))) (node (node (node (node (lf 548899) (lf 864791193073483830) (lf 6272613642368306118676) (lf 548899)) (node (lf 96768164659336) (lf 1080958476085575724) (lf 96768164659336) (lf 96768164659336)) (node (lf 8781650092566125297862) (lf 1117024657037197370) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2040053) (lf 1103478676735262756) (lf 2040053) (lf 2040053))) (node (node (lf 95118293082253) (lf 1080981567373705302) (lf 7305766419586253045782) (lf 95118293082253)) (node (lf 12148170915) (lf 12080070708) (lf 12148170915) (lf 12148170915)) (node (lf 6376087579) (lf 9150611991234194735176) (lf 6376087579) (lf 6376087579)) (node (lf 3227913) (lf 134703731245130) (lf 3227913) (lf 3227913))) (node (node (lf 963853893275631750) (lf 1080947480969445400) (lf 936836690403262496) (lf 963853893275631750)) (node (lf 4362592311) (lf 1080962875072053300) (lf 4362592311) (lf 4362592311)) (node (lf 1603338648727339076) (lf 16644030584) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3260743) (lf 6272631650169745866760) (lf 3260743) (lf 3260743))) (node (node (lf 106113677893777) (lf 7896071240443822080028) (lf 8191246189211708604484) (lf 106113677893777)) (node (lf 127008023044291) (lf 9150620988537844842550) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175177957) (lf 1103512759717183496) (lf 16175177957) (lf 16175177957)) (node (lf 3506559) (lf 5682272791614206427148) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1597603) (lf 109960491499578) (lf 6494019607249497178132) (lf 1597603)) (node (lf 26941055082509) (lf 1116987273641558060) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080987069898670280) (lf 119859653066816) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16712130743) (lf 1103492970520854566) (lf 16712130743) (lf 16712130743))) (node (node (lf 14026940557) (lf 126453166358630) (lf 999881587628425238) (lf 14026940557)) (node (lf 1499191) (lf 8633941016587685855284) (lf 1499191) (lf 1499191)) (node (lf 794701) (lf 16107044940) (lf 794701) (lf 794701)) (node (lf 3424537) (lf 7305541231908302716936) (lf 3424537) (lf 3424537))) (node (node (lf 10268876937) (lf 8855446045267516456984) (lf 7674737337554715590692) (lf 10268876937)) (node (lf 175926222913568) (lf 7896071254737473241142) (lf 175926222913568) (lf 175926222913568)) (node (lf 108203214782563847118798886) (lf 9150621011627589025888) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211615) (lf 7231889363602151653384) (lf 3211615) (lf 3211615))) (node (node (lf 12013887651) (lf 119857237147676) (lf 999910174930747466) (lf 12013887651)) (node (lf 57729259970569) (lf 1080969471201902650) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507192090831) (lf 1103496267310956556) (lf 132507192090831) (lf 132507192090831)) (node (lf 1026904287253135384) (lf 7305604284502109274124) (lf 1026904287253135384) (lf 1026904287253135384)))) (node (node (node (lf 13221568645) (lf 1053947875249963072) (lf 891794097059708948) (lf 13221568645)) (node (lf 401447) (lf 8412724198492798189612) (lf 401447) (lf 401447)) (node (lf 981902380672499858) (lf 9150593972437638709312) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056381) (lf 134701583761450) (lf 2056381) (lf 2056381))) (node (node (lf 12013707411) (lf 810731500911099928) (lf 7305766421785276301338) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 1035926877187440692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160269340878) (lf 126458199326806) (lf 123160269340878) (lf 123160269340878)) (node (lf 3162407) (lf 5903633718300100444168) (lf 3162407) (lf 3162407))) (node (node (lf 119857170497674) (lf 9150359765465805717532) (lf 999890383721447462) (lf 119857170497674)) (node (lf 13624713411) (lf 1035927976699068470) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498697) (lf 9150666050922397696102) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178857) (lf 7453367386077380771848) (lf 3178857) (lf 3178857))) (node (node (lf 125905692565667) (lf 9150638988642703196188) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979607107) (lf 8456339514) (lf 58829979607107) (lf 58829979607107)) (node (lf 1657386792259289136) (lf 1103472078725873686) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 981870490002604060) (lf 7010555458514021908492) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 145140366901257) (lf 131950724382796) (lf 6272631657866327261206) (lf 145140366901257)) (node (lf 11879686289) (lf 1116987274044571692) (lf 11879686289) (lf 11879686289)) (node (lf 15101255833) (lf 13422395464) (lf 15101255833) (lf 15101255833)) (node (lf 17248952513) (lf 1130512370872401982) (lf 17248952513) (lf 17248952513))) (node (node (lf 6641530511650192507012) (lf 10201022488) (lf 765699904562872352) (lf 6641530511650192507012)) (node (lf 34638576050203) (lf 8412697181293080428596) (lf 34638576050203) (lf 34638576050203)) (node (lf 1153045214564843680) (lf 136354475212896) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3440955) (lf 7231817306008113594376) (lf 3440955) (lf 3440955))) (node (node (lf 88521223348365) (lf 8486322014807327686684) (lf 7674728336952530599984) (lf 88521223348365)) (node (lf 109964384813188) (lf 963870384271835190) (lf 109964384813188) (lf 109964384813188)) (node (lf 1630363545429098538) (lf 1130496974085505032) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3252619) (lf 1071931485487693832) (lf 3252619) (lf 3252619))) (node (node (lf 1324114369164140578) (lf 100067101294636) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 5167996997) (lf 1035951066443415610) (lf 5167996997) (lf 5167996997)) (node (lf 2023669) (lf 1130512368456482842) (lf 2023669) (lf 2023669)) (node (lf 94567329153068) (lf 6124994653782087483412) (lf 94567329153068) (lf 94567329153068))))) (node (node (node (node (lf 1204357) (lf 100064886882358) (lf 7305631310497920057364) (lf 1204357)) (node (lf 58827831877675) (lf 864785691555921964) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192781) (lf 109964048269376) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523817079) (lf 1103496268921569316) (lf 8523817079) (lf 8523817079))) (node (node (lf 774698310208405636) (lf 1117012563684425818) (lf 8781505945485701529622) (lf 774698310208405636)) (node (lf 819754100241744018) (lf 1035926877187293236) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 52232909840411) (lf 1035937873914544200) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 1130534363252768862) (lf 3195149) (lf 3195149))) (node (node (lf 1253401) (lf 125354526933016) (lf 7305676355290286866468) (lf 1253401)) (node (lf 8523341879) (lf 12214288438) (lf 8523341879) (lf 8523341879)) (node (lf 125909316706469) (lf 8634112172065223917654) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195211) (lf 7305649318299359805448) (lf 3195211) (lf 3195211))) (node (node (lf 1008894837687255184) (lf 8486367050803601473564) (lf 8191291225207982391364) (lf 1008894837687255184)) (node (lf 8486466154191170060422) (lf 9150666024534118629430) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 1130488178260787212) (lf 1957999) (lf 1957999)) (node (lf 774702707851493400) (lf 6493929530858903093260) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 1409359877) (lf 117657073008698) (lf 7010555462912068419604) (lf 1409359877)) (node (lf 103915460059301) (lf 123156845821996) (lf 103915460059301) (lf 103915460059301)) (node (lf 8855446076609906933904) (lf 128655746220096) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1117028512710705334) (lf 1103503965637296166) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 11879587985) (lf 1117024658312331376) (lf 6493974574551758274586) (lf 11879587985)) (node (lf 11437512784544503578646) (lf 900818886621462580) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701911) (lf 1117010363385823308) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244315) (lf 5682263782215928414216) (lf 3244315) (lf 3244315))) (node (node (lf 10805780617) (lf 1026904286380720152) (lf 7010528451209908797478) (lf 10805780617)) (node (lf 12953559201) (lf 8486367065097252634678) (lf 12953559201) (lf 12953559201)) (node (lf 135805726941383) (lf 8855473108646722584676) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375457) (lf 765686710423339016) (lf 3375457) (lf 3375457))) (node (node (lf 55528894275619) (lf 128653330300956) (lf 55528894275619) (lf 55528894275619)) (node (lf 13490512069) (lf 13422362682) (lf 13490512069) (lf 13490512069)) (node (lf 1080995317913796814) (lf 1103472078591655956) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 1116976279532273688) (lf 7453205258689818394636) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 11074183301) (lf 13422878792) (lf 999880488116797460) (lf 11074183301)) (node (lf 516139) (lf 8634103141776224976940) (lf 516139) (lf 516139)) (node (lf 12618104419007622332438) (lf 9150611986836148224064) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007277) (lf 1103486374122078256) (lf 2007277) (lf 2007277))) (node (node (lf 14161207443) (lf 8486313005409049673752) (lf 936833391868379162) (lf 14161207443)) (node (lf 1581239) (lf 117659824472116) (lf 1581239) (lf 1581239)) (node (lf 6510338081) (lf 14362329174) (lf 6510338081) (lf 6510338081)) (node (lf 3309873) (lf 7010438362724686807048) (lf 3309873) (lf 3309873))) (node (node (lf 2214830107) (lf 810733699934355484) (lf 7231979454286396899370) (lf 2214830107)) (node (lf 14161600707) (lf 117659958689846) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642341) (lf 1080992561886003306) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391851) (lf 8781532959386884407304) (lf 3391851) (lf 3391851))) (node (node (lf 12148056197) (lf 810742494819418156) (lf 12148056197) (lf 12148056197)) (node (lf 120410416439491) (lf 15301640250) (lf 120410416439491) (lf 120410416439491)) (node (lf 141303419117745) (lf 1130496975025029142) (lf 141303419117745) (lf 141303419117745)) (node (lf 1116978478823964700) (lf 7453340366678639755276) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 7379382255801213173892) (lf 14362435670) (lf 7010510428015306260502) (lf 7379382255801213173892)) (node (lf 132503030833297) (lf 819754093328646196) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711950537) (lf 117661166649416) (lf 16711950537) (lf 16711950537)) (node (lf 3195139) (lf 134702925938750) (lf 3195139) (lf 3195139))) (node (node (lf 810733704834072708) (lf 8265006119719660945432) (lf 7305766425083811184672) (lf 810733704834072708)) (node (lf 1414164371814563866) (lf 8412724202890844700724) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 7181492323) (lf 131956697071716) (lf 7181492323) (lf 7181492323)) (node (lf 3375425) (lf 8191047997842755108872) (lf 3375425) (lf 3375425))) (node (node (lf 846764701413228684) (lf 864776894657544220) (lf 7305793463174249873470) (lf 846764701413228684)) (node (lf 125357748953220) (lf 981884782781349942) (lf 125357748953220) (lf 125357748953220)) (node (lf 131407411962059) (lf 1130507969201946632) (lf 131407411962059) (lf 131407411962059)) (node (lf 3449251) (lf 6051198665889813790732) (lf 3449251) (lf 3449251))) (node (node (lf 127005875298467) (lf 8633895976193365557292) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388872717) (lf 1035953265466703930) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007219) (lf 1103472079396962336) (lf 2007219) (lf 2007219)) (node (lf 98965375254580) (lf 7231799298206673846292) (lf 98965375254580) (lf 98965375254580))))) (node (node (node (node (lf 1204359) (lf 1026920779927552054) (lf 6272631656766815633428) (lf 1204359)) (node (lf 94569476931722) (lf 8633941012189639344172) (lf 94569476931722) (lf 94569476931722)) (node (lf 1513271053890756680) (lf 12885524544) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 8523800679) (lf 1130496976098770982) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187975) (lf 1117015862219309152) (lf 8191237156723686408214) (lf 1187975)) (node (lf 1387137825643986964) (lf 98964502691892) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1126021967331868874) (lf 9150666034429723279432) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326221) (lf 5682227753418909384712) (lf 3326221) (lf 3326221))) (node (node (lf 18143619751945) (lf 136349643374616) (lf 792723701350400036) (lf 18143619751945)) (node (lf 12886466742) (lf 1026920777309962294) (lf 12886466742) (lf 12886466742)) (node (lf 9003074083391570215076) (lf 9150639020528540401750) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211601) (lf 7231871349203642138632) (lf 3211601) (lf 3211601))) (node (node (lf 2885984291) (lf 8265042150715703230492) (lf 1071964470836527172) (lf 2885984291)) (node (lf 44535120453701) (lf 105558217064506) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826572574823) (lf 1130494775330652172) (lf 69826572574823) (lf 69826572574823)) (node (lf 83572212318232) (lf 7674521151578461880332) (lf 83572212318232) (lf 83572212318232)))) (node (node (node (lf 2483134469) (lf 136348770959418) (lf 855765300040679444) (lf 2483134469)) (node (lf 130303739076749) (lf 131952938975276) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839151171) (lf 8412679173491640680512) (lf 5839151171) (lf 5839151171)) (node (lf 25233924214) (lf 1130534359494672422) (lf 25233924214) (lf 25233924214))) (node (node (lf 1204243) (lf 9150287705672744402968) (lf 6493992588950267789338) (lf 1204243)) (node (lf 12819292327) (lf 8412616116499787612212) (lf 12819292327) (lf 12819292327)) (node (lf 1576329145188302934) (lf 1117015860944044108) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 3211553) (lf 7010429355525432049672) (lf 3211553) (lf 3211553))) (node (node (lf 50031738724379) (lf 1035911485635477528) (lf 855775195645329446) (lf 50031738724379)) (node (lf 141300197630113) (lf 864791192469504054) (lf 141300197630113) (lf 141300197630113)) (node (lf 1108016365720846534) (lf 9150639028225121796196) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3375461) (lf 7231979435594699227144) (lf 3375461) (lf 3375461))) (node (node (lf 10773348927599370608674) (lf 8043744272225569259548) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 13490512009) (lf 1117002666804314170) (lf 13490512009) (lf 13490512009)) (node (lf 1974385) (lf 1103486372243030036) (lf 1974385) (lf 1974385)) (node (lf 819740903148535836) (lf 738667311682322444) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 1122439) (lf 1117002668079775816) (lf 6125039690877872898070) (lf 1122439)) (node (lf 909375) (lf 8855473077860397006892) (lf 909375) (lf 909375)) (node (lf 14967038151) (lf 9150620994035402981440) (lf 14967038151) (lf 14967038151)) (node (lf 69826438225983) (lf 1103492971191943216) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1220629) (lf 7084369463003828371480) (lf 6494001599448057430048) (lf 1220629)) (node (lf 1581237) (lf 126455917625396) (lf 1581237) (lf 1581237)) (node (lf 15101321425) (lf 128657491050586) (lf 15101321425) (lf 15101321425)) (node (lf 3473717) (lf 7674521149379438624776) (lf 3473717) (lf 3473717))) (node (node (lf 18143888187405) (lf 8855247889082935050268) (lf 8781505956480817807402) (lf 18143888187405)) (node (lf 8338874188302428700867) (lf 126456051843126) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13282196226605860044900) (lf 1103463281693196296) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375473) (lf 891787499989942280) (lf 3375473) (lf 3375473))) (node (node (lf 125906229502117) (lf 98967589650476) (lf 125906229502117) (lf 125906229502117)) (node (lf 981897982089117834) (lf 16643981370) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9445818464107209818288) (lf 1103489670912180246) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 864785695783780396) (lf 7453376395475658784780) (lf 864785695783780396) (lf 864785695783780396)))) (node (node (node (lf 1663115) (lf 15301927012) (lf 6494019608349008805910) (lf 1663115)) (node (lf 132504104607889) (lf 8412535051706494795828) (lf 132504104607889) (lf 132504104607889)) (node (lf 136354475983048) (lf 126457259802696) (lf 136354475983048) (lf 136354475983048)) (node (lf 3326211) (lf 1103496271069052996) (lf 3326211) (lf 3326211))) (node (node (lf 47830433718291) (lf 900803493458673688) (lf 7674728328156437577760) (lf 47830433718291)) (node (lf 12685058221) (lf 8855464075059188760628) (lf 12685058221) (lf 12685058221)) (node (lf 15369789603) (lf 131956831289446) (lf 15369789603) (lf 15369789603)) (node (lf 3522881) (lf 7010483398720960593928) (lf 3522881) (lf 3522881))) (node (node (lf 35736342732825) (lf 1008892084880883740) (lf 7674737351848366751806) (lf 35736342732825)) (node (lf 1468220762355195970) (lf 9150593966940080570422) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 9224444023324234498250) (lf 1130512367248523272) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3187075) (lf 7010429357724455305228) (lf 3187075) (lf 3187075))) (node (node (lf 11208532105) (lf 864785690750566444) (lf 11208532105) (lf 11208532105)) (node (lf 14966989007) (lf 125352782102586) (lf 14966989007) (lf 14966989007)) (node (lf 2023603) (lf 1103478676466827296) (lf 2023603) (lf 2023603)) (node (lf 1026919680415924276) (lf 675621314945531924) (lf 1026919680415924276) (lf 1026919680415924276)))))) (node (node (node (node (node (lf 286725) (lf 98965375664180) (lf 7010456383720266088468) (lf 286725)) (node (lf 11879620745) (lf 1026915279751823404) (lf 11879620745) (lf 11879620745)) (node (lf 14966972615) (lf 1080992560946430010) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 1103473179177041956) (lf 1859763) (lf 1859763))) (node (node (lf 1207006484530044932) (lf 1106046) (lf 7674638250666331865110) (lf 1207006484530044932)) (node (lf 3557187619) (lf 819754096684089396) (lf 3557187619) (lf 3557187619)) (node (lf 136354475868312) (lf 8486529204579442917448) (lf 136354475868312) (lf 136354475868312)) (node (lf 3383707) (lf 1103512763877933126) (lf 3383707) (lf 3383707))) (node (node (lf 1252047979033059346) (lf 963853888912982040) (lf 8191246169420499304480) (lf 1252047979033059346)) (node (lf 35738356244535) (lf 1035926878798266420) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772442787) (lf 15704506474) (lf 15772442787) (lf 15772442787)) (node (lf 3162439) (lf 8191075019440519381000) (lf 3162439) (lf 3162439))) (node (node (lf 1297089473536073752) (lf 7379562406379015110684) (lf 8781587032269226901566) (lf 1297089473536073752)) (node (lf 127007083520195) (lf 9150611981338590085174) (lf 127007083520195) (lf 127007083520195)) (node (lf 16175177963) (lf 1130525561388253192) (lf 16175177963) (lf 16175177963)) (node (lf 3408255) (lf 8191020978444014092300) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1597579) (lf 100064618856502) (lf 6272640663966070390804) (lf 1597579)) (node (lf 26941055131685) (lf 8486403088396713525292) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085524113) (lf 1116998268757835840) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986667575) (lf 1103489671985922086) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731940489) (lf 1080990363735162982) (lf 7674755344256643710998) (lf 9731940489)) (node (lf 12685058197) (lf 8265006135112823734324) (lf 12685058197) (lf 12685058197)) (node (lf 794715) (lf 15301640268) (lf 794715) (lf 794715)) (node (lf 3227927) (lf 6493884492663606050824) (lf 3227927) (lf 3227927))) (node (node (lf 10268893321) (lf 9150548914451132366872) (lf 8781505953182282924068) (lf 10268893321)) (node (lf 175926223028256) (lf 7379562420672666271798) (lf 175926223028256) (lf 175926223028256)) (node (lf 57731273252903) (lf 8855464095949909688410) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359063) (lf 747672311913824264) (lf 3359063) (lf 3359063))) (node (node (lf 11476983971) (lf 1116978477548535836) (lf 8781650087062056714310) (lf 11476983971)) (node (lf 57729259986953) (lf 1026926274868150330) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523735147) (lf 1130507969470382092) (lf 8523735147) (lf 8523735147)) (node (lf 10201686040) (lf 6272586616372495335436) (lf 10201686040) (lf 10201686040)))) (node (node (node (lf 9463472261) (lf 12886007872) (lf 7453376399873705295892) (lf 9463472261)) (node (lf 8707709974640019669132) (lf 8486484153190006341676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 8634058116775067467840) (lf 14430134419) (lf 14430134419)) (node (lf 2056411) (lf 1130514568553513002) (lf 2056411) (lf 2056411))) (node (node (lf 5570256915) (lf 94568200896536) (lf 6494019610548032061466) (lf 5570256915)) (node (lf 105015642742935) (lf 981883680853688372) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008928926708973774) (lf 136347898544204) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3227941) (lf 8191020976244990836744) (lf 3227941) (lf 3227941))) (node (node (lf 981870491076804746) (lf 774704902915325980) (lf 891803992664358950) (lf 981870491076804746)) (node (lf 5570601027) (lf 900819989488533558) (lf 5570601027) (lf 5570601027)) (node (lf 9076870067985174806694) (lf 8855491124144743727206) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359079) (lf 855758702970912776) (lf 3359079) (lf 3359079))) (node (node (lf 11611185315) (lf 1026906485403975708) (lf 11611185315) (lf 11611185315)) (node (lf 936859236700815496) (lf 126450682921018) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1657386792662138960) (lf 137998642249748) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 10470088732) (lf 7010528436916257636364) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 145137145552900) (lf 119856096297036) (lf 8191075027137100775446) (lf 145137145552900)) (node (lf 62126769446957) (lf 1053936879261270060) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798001593970114710) (lf 9150666030031676768320) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018081) (lf 1103489673596534846) (lf 17249018081) (lf 17249018081))) (node (node (lf 86321931657349) (lf 819738703521300504) (lf 8191102054232423186464) (lf 86321931657349)) (node (lf 2040001) (lf 8855401024664405458996) (lf 2040001) (lf 2040001)) (node (lf 15101206689) (lf 126458870415456) (lf 15101206689) (lf 15101206689)) (node (lf 3522871) (lf 6125012661583527231496) (lf 3522871) (lf 3522871))) (node (node (lf 103914654638235) (lf 7379517370382741323804) (lf 8191210149419573297200) (lf 103914654638235)) (node (lf 125907571876035) (lf 8043744286519220420662) (lf 125907571876035) (lf 125907571876035)) (node (lf 61030076801067) (lf 1103472077786349576) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391859) (lf 8191291192222633558024) (lf 3391859) (lf 3391859))) (node (node (lf 6912532515) (lf 819749694074175532) (lf 6912532515) (lf 6912532515)) (node (lf 44535388921925) (lf 1053962166686400570) (lf 44535388921925) (lf 44535388921925)) (node (lf 811059) (lf 1103478676064174106) (lf 811059) (lf 811059)) (node (lf 1053936880133685292) (lf 5682272796012252938260) (lf 1053936880133685292) (lf 1053936880133685292))))) (node (node (node (node (lf 1161964990027153412) (lf 864791193341919286) (lf 6493974571253223391252) (lf 1161964990027153412)) (node (lf 1400875) (lf 1116987273641410604) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 131949851967546) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 1130500274499485732) (lf 2007269) (lf 2007269))) (node (node (lf 95118293049477) (lf 1117010364392734806) (lf 7453340372176197894166) (lf 95118293049477)) (node (lf 12148170899) (lf 981883680853540916) (lf 12148170899) (lf 12148170899)) (node (lf 6107586635) (lf 1026930674659786824) (lf 6107586635) (lf 6107586635)) (node (lf 3260681) (lf 134704133898320) (lf 3260681) (lf 3260681))) (node (node (lf 7896026202252887867526) (lf 1116976278525280280) (lf 999887085186564128) (lf 7896026202252887867526)) (node (lf 69823350956087) (lf 1116991672091082804) (lf 69823350956087) (lf 69823350956087)) (node (lf 1603338648727339044) (lf 8486484176279750525014) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3293511) (lf 6493992579054663139336) (lf 3293511) (lf 3293511))) (node (node (lf 123705863938193) (lf 8043645193033766928412) (lf 891820485338775620) (lf 123705863938193)) (node (lf 127008023109831) (lf 1035927978309894198) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177901) (lf 1103463281961631756) (lf 16175177901) (lf 16175177901)) (node (lf 3539327) (lf 5903633720499123699724) (lf 3539327) (lf 3539327)))) (node (node (node (lf 7158066364012550996100) (lf 1105978) (lf 7010528441314304147476) (lf 7158066364012550996100)) (node (lf 1351106279510458404) (lf 94566456328236) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1008921229322158224) (lf 123158187999296) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16577781975) (lf 1130514568285077542) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715081) (lf 1117021359777448042) (lf 1071939182069088278) (lf 10805715081)) (node (lf 34638307581975) (lf 8855301945472603127860) (lf 34638307581975) (lf 34638307581975)) (node (lf 794653) (lf 16643981388) (lf 794653) (lf 794653)) (node (lf 3490073) (lf 7453115184498247565320) (lf 3490073) (lf 3490073))) (node (node (lf 10268876937) (lf 8486529178191163850776) (lf 8191246171619522560036) (lf 10268876937)) (node (lf 12953575601) (lf 8043645207327418089526) (lf 12953575601) (lf 12953575601)) (node (lf 131407143526599) (lf 1035951068054077536) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277151) (lf 7305676339897124077576) (lf 3277151) (lf 3277151))) (node (node (lf 15235113123) (lf 123155772080156) (lf 999913473465630800) (lf 15235113123)) (node (lf 57729796874249) (lf 1116998268757737530) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507192058063) (lf 134699570495500) (lf 132507192058063) (lf 132507192058063)) (node (lf 1035911486239457304) (lf 6272613637970259607564) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 10000375941) (lf 1116998270033264704) (lf 7674755343157132083220) (lf 10000375941)) (node (lf 516145) (lf 8855446056262632734764) (lf 516145) (lf 516145)) (node (lf 1761367) (lf 1008911878103760960) (lf 1761367) (lf 1761367)) (node (lf 2105589) (lf 138000118644778) (lf 2105589) (lf 2105589))) (node (node (lf 14161191059) (lf 98966247473176) (lf 7674728324857902694426) (lf 14161191059)) (node (lf 12953510069) (lf 1080962874132234292) (lf 12953510069) (lf 12953510069)) (node (lf 122610177982670) (lf 128657222615126) (lf 122610177982670) (lf 122610177982670)) (node (lf 3309863) (lf 6124994647185017716744) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 774704906270769180) (lf 7010555475006696325162) (lf 1286173)) (node (lf 14161584323) (lf 1080963973643862070) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642343) (lf 1080990362862747750) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309929) (lf 7674728314962298044424) (lf 3309929) (lf 3309929))) (node (node (lf 12148121765) (lf 9150666010240467468316) (lf 12148121765) (lf 12148121765)) (node (lf 1486237360156401730) (lf 14362001466) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 141303419363505) (lf 1103473178237517846) (lf 141303419363505) (lf 141303419363505)) (node (lf 1026906486276390940) (lf 7305703363693911605260) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 13490004101) (lf 136348502523980) (lf 6493992586751244533782) (lf 13490004101)) (node (lf 16174686381) (lf 819754092120686644) (lf 16174686381) (lf 16174686381)) (node (lf 16711868617) (lf 1008916274136842312) (lf 16711868617) (lf 16711868617)) (node (lf 17248821441) (lf 1130514569895690302) (lf 17248821441) (lf 17248821441))) (node (node (lf 702645114753925252) (lf 1116976278525132824) (lf 7010555469509138186272) (lf 702645114753925252)) (node (lf 32439015923739) (lf 8486484157588052852788) (lf 32439015923739) (lf 32439015923739)) (node (lf 1859683) (lf 15033417824) (lf 1859683) (lf 1859683)) (node (lf 3473723) (lf 7305604282303086018568) (lf 3473723) (lf 3473723))) (node (node (lf 103914654638221) (lf 8855256896282189807644) (lf 882802290967740464) (lf 103914654638221)) (node (lf 1026930679425286276) (lf 8412697182392592056374) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1630363545428901930) (lf 1103478674856214536) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3375481) (lf 5534689831825006821388) (lf 3375481) (lf 3375481))) (node (node (lf 12282290339) (lf 8043600165833586163756) (lf 12282290339) (lf 12282290339)) (node (lf 42336231399437) (lf 1053965465221333050) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056437) (lf 1130514567479771162) (lf 2056437) (lf 2056437)) (node (lf 819754097556504628) (lf 6272568606372032331796) (lf 819754097556504628) (lf 819754097556504628))))) (node (node (node (node (lf 1335429) (lf 12214919222) (lf 7453205263087864905748) (lf 1335429)) (node (lf 7181131819) (lf 105564659515436) (lf 7181131819) (lf 7181131819)) (node (lf 62128917192777) (lf 8265042170506912530496) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147495) (lf 134701181108260) (lf 8121147495) (lf 8121147495))) (node (node (lf 774704907479523466) (lf 1026943869403299936) (lf 7305793441184017317910) (lf 774704907479523466)) (node (lf 1482805) (lf 1053941275965210676) (lf 1482805) (lf 1482805)) (node (lf 122610245066955) (lf 8855491107652069310536) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 134706147213416) (lf 3244301) (lf 3244301))) (node (node (lf 18143619768341) (lf 126454038577176) (lf 765702103586127908) (lf 18143619768341)) (node (lf 12886466742) (lf 963870381587251254) (lf 12886466742) (lf 12886466742)) (node (lf 1099008066820260036) (lf 8855473100950141190230) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3244363) (lf 738665112659066888) (lf 3244363) (lf 3244363))) (node (node (lf 1008911880453062808) (lf 864776898818342940) (lf 936856481612562500) (lf 1008911880453062808)) (node (lf 8486466157489772093574) (lf 1080963974583681078) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129856929895) (lf 1103469879031496716) (lf 62129856929895) (lf 62129856929895)) (node (lf 774702708119928856) (lf 7231799293808627335180) (lf 774702708119928856) (lf 774702708119928856)))) (node (node (node (lf 2483101701) (lf 125353654517818) (lf 7674638249566820237332) (lf 2483101701)) (node (lf 130303739125901) (lf 125355869110316) (lf 130303739125901) (lf 130303739125901)) (node (lf 1080987069898621072) (lf 131954281152576) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2039929) (lf 1130525563401519142) (lf 2039929) (lf 2039929))) (node (node (lf 14027071633) (lf 136348771008632) (lf 7010483408616565243930) (lf 14027071633)) (node (lf 11437512780695877238806) (lf 109963242962996) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364451415) (lf 1008926169741606988) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277083) (lf 5903624711100845686792) (lf 3277083) (lf 3277083))) (node (node (lf 1319065) (lf 8634112137980363456536) (lf 7231979452087373643814) (lf 1319065)) (node (lf 106115557105825) (lf 8633941017687197483062) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805726941351) (lf 9150621013826612281444) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490145) (lf 7231916385199915925512) (lf 3490145) (lf 3490145))) (node (node (lf 55528894341157) (lf 131951865233436) (lf 55528894341157) (lf 55528894341157)) (node (lf 110514274869385) (lf 1008916274136809530) (lf 110514274869385) (lf 110514274869385)) (node (lf 131957436268750) (lf 1103473178103300116) (lf 131957436268750) (lf 131957436268750)) (node (lf 1116976279800709144) (lf 8191075021639542636556) (lf 1116976279800709144) (lf 1116976279800709144)))) (node (node (node (lf 13221666949) (lf 13422911560) (lf 1071938082557460500) (lf 13221666949)) (node (lf 909355) (lf 8855464070661142249516) (lf 909355) (lf 909355)) (node (lf 14967038163) (lf 1026926276613275712) (lf 14967038163) (lf 14967038163)) (node (lf 2007229) (lf 1130507971886301232) (lf 2007229) (lf 2007229))) (node (node (lf 12013756563) (lf 8855247886883911794712) (lf 6125057710773940551712) (lf 12013756563)) (node (lf 12953510041) (lf 119858847760436) (lf 12953510041) (lf 12953510041)) (node (lf 53332689952801) (lf 123159932829786) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375413) (lf 7231799291609604079624) (lf 3375413) (lf 3375413))) (node (node (lf 15944730714125) (lf 98966515908636) (lf 7305766430581369323562) (lf 15944730714125)) (node (lf 15235342531) (lf 119858981978166) (lf 15235342531) (lf 15235342531)) (node (lf 62129454227529) (lf 1117021358905032810) (lf 62129454227529) (lf 62129454227529)) (node (lf 3441003) (lf 7453376393276635529224) (lf 3441003) (lf 3441003))) (node (node (lf 15369412773) (lf 7084360466799689891884) (lf 15369412773) (lf 15369412773)) (node (lf 129206509461699) (lf 15435874362) (lf 129206509461699) (lf 129206509461699)) (node (lf 1153054011731837136) (lf 1103478675795738646) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 85771236130844) (lf 7674701295563557027852) (lf 85771236130844) (lf 85771236130844)))) (node (node (node (lf 1155211) (lf 14630871130) (lf 7674593214670058078230) (lf 1155211)) (node (lf 12953460881) (lf 100067638165556) (lf 12953460881) (lf 12953460881)) (node (lf 15101141145) (lf 119860189937736) (lf 15101141145) (lf 15101141145)) (node (lf 3227907) (lf 138001460822078) (lf 3227907) (lf 3227907))) (node (node (lf 810733705035423876) (lf 8412580072309605793816) (lf 7674701306558673305632) (lf 810733705035423876)) (node (lf 1414162721943142426) (lf 8486511179185817124916) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504023779) (lf 136354743648356) (lf 15504023779) (lf 15504023779)) (node (lf 3408193) (lf 693629116385280008) (lf 3408193) (lf 3408193))) (node (node (lf 846763051944411276) (lf 900805692213379100) (lf 7674728344649111994430) (lf 846763051944411276)) (node (lf 1630279) (lf 8412724203990356328502) (lf 1630279) (lf 1630279)) (node (lf 131407411962027) (lf 1103489669972656136) (lf 131407411962027) (lf 131407411962027)) (node (lf 3473785) (lf 6124985642184786214924) (lf 3473785) (lf 3473785))) (node (node (lf 1035927981061849222) (lf 8855256905078282829868) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436448781) (lf 1053967664244621370) (lf 5436448781) (lf 5436448781)) (node (lf 2056439) (lf 1103473178908606496) (lf 2056439) (lf 2056439)) (node (lf 12080701492) (lf 7305586274501646270484) (lf 12080701492) (lf 12080701492))))) (node (node (node (node (lf 1335431) (lf 1035927979182309430) (lf 6493992585651732906004) (lf 1335431)) (node (lf 128654404575370) (lf 8855301941074556616748) (lf 128654404575370) (lf 128654404575370)) (node (lf 123709085573321) (lf 963875879145537600) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523800663) (lf 1103478676869480486) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695889) (lf 1035953267681312868) (lf 882787997316579350) (lf 1695889)) (node (lf 169328347742228) (lf 7379562419573154644020) (lf 169328347742228) (lf 169328347742228)) (node (lf 1126021967331868826) (lf 1117002667207360584) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3195157) (lf 5903588682303826657288) (lf 3195157) (lf 3195157))) (node (node (lf 1261025489527685140) (lf 10201579544) (lf 7305766427282834440228) (lf 1261025489527685140)) (node (lf 1564854) (lf 1035927976698921014) (lf 1564854) (lf 1564854)) (node (lf 1099008066820014244) (lf 9150666042126304673878) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3244369) (lf 7305658325498614562824) (lf 3244369) (lf 3244369))) (node (node (lf 11208532131) (lf 8486403079600620503068) (lf 909835983359918150) (lf 11208532131)) (node (lf 57729259987013) (lf 12885426234) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584211047) (lf 1103475376589717516) (lf 7584211047) (lf 7584211047)) (node (lf 900803497418096664) (lf 675616916899020812) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 4630618117) (lf 9060728890) (lf 7305793440084505690132) (lf 4630618117)) (node (lf 6936768500368374268044) (lf 136350985551916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151123) (lf 963875881829974080) (lf 5839151123) (lf 5839151123)) (node (lf 25233924200) (lf 1103478677137915946) (lf 25233924200) (lf 25233924200))) (node (node (lf 1543675923) (lf 702645113209454616) (lf 6272640667264605274138) (lf 1543675923)) (node (lf 12819292311) (lf 8486403092794760036404) (lf 12819292311) (lf 12819292311)) (node (lf 123710025195735) (lf 123153758814284) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244321) (lf 7231790284410349322248) (lf 3244321) (lf 3244321))) (node (node (lf 1270064574820999186) (lf 9150638986443679940632) (lf 882796793409601574) (lf 1270064574820999186)) (node (lf 9445602264933595480224) (lf 900819986133090358) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1108016365720846502) (lf 1053967665586847844) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391845) (lf 7305766411889671651336) (lf 3391845) (lf 3391845))) (node (node (lf 10773348923200854310916) (lf 8412724189696705167388) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027399365) (lf 109959619084346) (lf 14027399365) (lf 14027399365)) (node (lf 62129856913489) (lf 1130507970007253012) (lf 62129856913489) (lf 62129856913489)) (node (lf 819740903416971292) (lf 7010510422517748121612) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 1237127) (lf 109960223506504) (lf 6493974572352735019030) (lf 1237127)) (node (lf 1450033) (lf 9150620983040286703660) (lf 1450033) (lf 1450033)) (node (lf 16577716439) (lf 1035933475868033088) (lf 16577716439) (lf 16577716439)) (node (lf 1720444884563640414) (lf 1103496269726875696) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 29139004497941) (lf 819738700165857304) (lf 7231871362397781671968) (lf 29139004497941)) (node (lf 16711688373) (lf 128654940913716) (lf 16711688373) (lf 16711688373)) (node (lf 17248821471) (lf 131956025983066) (lf 17248821471) (lf 17248821471)) (node (lf 3522869) (lf 8191029983444245594120) (lf 3522869) (lf 3522869))) (node (node (lf 2214830101) (lf 9150395794262824747036) (lf 7674728333653995716650) (lf 2214830101)) (node (lf 1613893) (lf 128655075131446) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040712) (lf 1103464381204840456) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408241) (lf 8781541966586139164680) (lf 3408241) (lf 3408241))) (node (node (lf 125905692565637) (lf 8043591158634331406380) (lf 125905692565637) (lf 125905692565637)) (node (lf 1053955576127045770) (lf 1032250) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1153054011731607728) (lf 134700241584150) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 11543863340) (lf 7674737324360576057356) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 1155085) (lf 15436144742) (lf 7010528442413815775254) (lf 1155085)) (node (lf 1080969475564863632) (lf 8486322028001467220020) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 123159665246360) (lf 128656283091016) (lf 123159665246360) (lf 123159665246360)) (node (lf 3449251) (lf 134703328591940) (lf 3449251) (lf 3449251))) (node (node (lf 47832447000599) (lf 109961363914776) (lf 8191237162221244547104) (lf 47832447000599)) (node (lf 12685058205) (lf 9150611980239078457396) (lf 12685058205) (lf 12685058205)) (node (lf 15772475619) (lf 136354877866086) (lf 15772475619) (lf 15772475619)) (node (lf 3547567) (lf 7231844327605877866504) (lf 3547567) (lf 3547567))) (node (node (lf 53328528777241) (lf 1026906483658801180) (lf 891817186803892286) (lf 53328528777241)) (node (lf 1468229558448218178) (lf 1008906380545622070) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 9224444023324234498218) (lf 1103492968507588616) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3219847) (lf 7231790286609372577804) (lf 3219847) (lf 3219847))) (node (node (lf 1450151) (lf 900814488306401324) (lf 1450151) (lf 1450151)) (node (lf 16040730831) (lf 1053968763756265530) (lf 16040730831) (lf 16040730831)) (node (lf 2056419) (lf 1103486373048336416) (lf 2056419) (lf 2056419)) (node (lf 1053941278180196404) (lf 6051225691885624573972) (lf 1053941278180196404) (lf 1053941278180196404)))))) (node (node (node (node (node (lf 548869) (lf 100064618299446) (lf 7305604288900155785236) (lf 548869)) (node (lf 1351817) (lf 1035922479140782124) (lf 1351817) (lf 1351817)) (node (lf 16040714439) (lf 1117021358502264890) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 1103475378200330276) (lf 1728691) (lf 1728691))) (node (node (lf 86321394720901) (lf 981902375571374166) (lf 792716004769005590) (lf 86321394720901)) (node (lf 3557187603) (lf 864790088797077556) (lf 3557187603) (lf 3557187603)) (node (lf 1794139) (lf 8634103157169387765832) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 1103496271471706186) (lf 3178761) (lf 3178761))) (node (node (lf 118209782145171) (lf 1008889885857775640) (lf 891800694129475616) (lf 118209782145171)) (node (lf 4362592315) (lf 1053941277307781172) (lf 4362592315) (lf 4362592315)) (node (lf 1876069) (lf 136355548954736) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 720650714149552136) (lf 3211591) (lf 3211591))) (node (node (lf 88521223381137) (lf 864776895462899740) (lf 1071961172301643838) (lf 88521223381137)) (node (lf 127007486189767) (lf 1026920779055136822) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906726117) (lf 134699302060040) (lf 15906726117) (lf 15906726117)) (node (lf 3441023) (lf 666609717644263436) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1335443) (lf 100064887291958) (lf 7305658332095684329492) (lf 1335443)) (node (lf 26941055131661) (lf 900814491930394668) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178546321) (lf 105561572606016) (lf 132505178546321) (lf 132505178546321)) (node (lf 16712130791) (lf 1103490771497566246) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715085) (lf 1117019160485757030) (lf 909809595080851478) (lf 10805715085)) (node (lf 12148056213) (lf 8412580087702768582708) (lf 12148056213) (lf 12148056213)) (node (lf 745549) (lf 15435874380) (lf 745549) (lf 745549)) (node (lf 3277079) (lf 7010393326728413020168) (lf 3277079) (lf 3277079))) (node (node (lf 1253527) (lf 8486484142194890063896) (lf 7305793448880598712356) (lf 1253527)) (node (lf 1441187619047604256) (lf 864791189114060854) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029808136231) (lf 8855491117547673960538) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424599) (lf 6494019600652427411464) (lf 3424599) (lf 3424599))) (node (node (lf 12013854883) (lf 85770363306012) (lf 1071965570348154950) (lf 12013854883)) (node (lf 57729796874309) (lf 1035933474257109050) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523735143) (lf 1103489670241091596) (lf 8523735143) (lf 8523735143)) (node (lf 1008889888475185176) (lf 6493947545257412608012) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 10000343173) (lf 12886040640) (lf 7674737328758622568468) (lf 10000343173)) (node (lf 8707709976289488437388) (lf 8634058105779951190060) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569923) (lf 8855419045659984740416) (lf 14698569923) (lf 14698569923)) (node (lf 2105595) (lf 1130517867088445482) (lf 2105595) (lf 2105595))) (node (node (lf 10134659219) (lf 9150359763266782461976) (lf 7010528444612839030810) (lf 10134659219)) (node (lf 135802505322663) (lf 1008905279020564532) (lf 135802505322663) (lf 135802505322663)) (node (lf 123160269373654) (lf 119861129461846) (lf 123160269373654) (lf 123160269373654)) (node (lf 3260709) (lf 666607518621007880) (lf 3260709) (lf 3260709))) (node (node (lf 119857237680266) (lf 94568469331996) (lf 8191264187117543702566) (lf 119857237680266)) (node (lf 5033746499) (lf 12214435894) (lf 5033746499) (lf 5033746499)) (node (lf 62129454243941) (lf 9150639029324633423974) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424615) (lf 8781505937789120135176) (lf 3424615) (lf 3424615))) (node (node (lf 12148056227) (lf 9150620974244193681436) (lf 12148056227) (lf 12148056227)) (node (lf 1663051) (lf 128649974612026) (lf 1663051) (lf 1663051)) (node (lf 1657386792662138928) (lf 1130488178931875862) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 10470121500) (lf 7305676342096147333132) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1188989885655097348) (lf 123154631229516) (lf 720658410730946582) (lf 1188989885655097348)) (node (lf 1369155863667154988) (lf 9150666019036560490540) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 15101255881) (lf 1080969472141819968) (lf 15101255881) (lf 15101255881)) (node (lf 17249018049) (lf 1130511271360757822) (lf 17249018049) (lf 17249018049))) (node (node (lf 99516339658901) (lf 864774695634288664) (lf 747685506053357600) (lf 99516339658901)) (node (lf 2039961) (lf 963869284760207412) (lf 2039961) (lf 2039961)) (node (lf 17248821409) (lf 128657893703776) (lf 17248821409) (lf 17248821409)) (node (lf 3359035) (lf 6272586614173472079880) (lf 3359035) (lf 3359035))) (node (node (lf 86322065875085) (lf 819740899189112860) (lf 855780693203468336) (lf 86322065875085)) (node (lf 125907571875973) (lf 8486466144289054965814) (lf 125907571875973) (lf 125907571875973)) (node (lf 61030076604459) (lf 1103473177297993736) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424627) (lf 936823496263729160) (lf 3424627) (lf 3424627))) (node (node (lf 56628540137507) (lf 7084369473998944649260) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436448843) (lf 1080983764853276730) (lf 5436448843) (lf 5436448843)) (node (lf 679987) (lf 1130500273828397082) (lf 679987) (lf 679987)) (node (lf 1116987274648551468) (lf 5903633724897170210836) (lf 1116987274648551468) (lf 1116987274648551468))))) (node (node (node (node (lf 1106053) (lf 900819990092513334) (lf 7010483405318030360596) (lf 1106053)) (node (lf 3959791659) (lf 94566456180780) (lf 3959791659) (lf 3959791659)) (node (lf 53331750395977) (lf 136347898544186) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007221) (lf 1103489671851704356) (lf 2007221) (lf 2007221))) (node (node (lf 6346382602072256233604) (lf 1117010364661170262) (lf 7674701301061115166742) (lf 6346382602072256233604)) (node (lf 12282388643) (lf 1008905279020417076) (lf 12282388643) (lf 12282388643)) (node (lf 6107521051) (lf 8855473093253559795784) (lf 6107521051) (lf 6107521051)) (node (lf 3293449) (lf 1103512764549021776) (lf 3293449) (lf 3293449))) (node (node (lf 963870386017198214) (lf 119856968712216) (lf 7010510435711887654948) (lf 963870386017198214)) (node (lf 8523358271) (lf 900819985864540214) (lf 8523358271) (lf 8523358271)) (node (lf 1603336999258325028) (lf 8486529212276024311894) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342663) (lf 7010501413119470108680) (lf 3342663) (lf 3342663))) (node (node (lf 123708011454621) (lf 8265006121918684200988) (lf 7674755369545411149892) (lf 123708011454621)) (node (lf 7896134315035445444742) (lf 9150639002936354357302) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906676909) (lf 1130484879725854732) (lf 15906676909) (lf 15906676909)) (node (lf 702645113813434392) (lf 6051207673089068548108) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 1089541) (lf 1138746) (lf 7305676346494193844244) (lf 1089541)) (node (lf 97318390292645) (lf 117659287601196) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080978823360086160) (lf 125357211287616) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16577781943) (lf 1103496269055787046) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879456905) (lf 128651921178730) (lf 6051252716781923729434) (lf 11879456905)) (node (lf 11437260579116744491030) (lf 9150449850652492824628) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 630813) (lf 1032268) (lf 630813) (lf 630813)) (node (lf 3162395) (lf 7674476113383164837896) (lf 3162395) (lf 3162395))) (node (node (lf 1253525) (lf 8855464059666025971736) (lf 891802893152731172) (lf 1253525)) (node (lf 12953575585) (lf 8265006136212335362102) (lf 12953575585) (lf 12953575585)) (node (lf 131407143526567) (lf 1117015861346893920) (lf 131407143526567) (lf 131407143526567)) (node (lf 3318163) (lf 7453250292487068925960) (lf 3318163) (lf 3318163))) (node (node (lf 8338730055520019054755) (lf 125354795368476) (lf 1071971067906293840) (lf 8338730055520019054755)) (node (lf 12101532530700077023240) (lf 105561572507706) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 131407411994831) (lf 1103464382010146836) (lf 131407411994831) (lf 131407411994831)) (node (lf 1053925885017407512) (lf 7010483400919983849484) (lf 1053925885017407512) (lf 1053925885017407512)))) (node (node (node (lf 11074117765) (lf 105562445430848) (lf 909808495569223700) (lf 11074117765)) (node (lf 909361) (lf 1008900882987483180) (lf 909361) (lf 909361)) (node (lf 52232641372183) (lf 8486529200181396406336) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105581) (lf 1103512761998884906) (lf 2105581) (lf 2105581))) (node (node (lf 10403111059) (lf 8264952076524132401176) (lf 882790196339834906) (lf 10403111059)) (node (lf 1499317) (lf 1116991671688069172) (lf 1499317) (lf 1499317)) (node (lf 1843297) (lf 131955757547606) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 6272568599774962565128) (lf 3391789) (lf 3391789))) (node (node (lf 18143888236565) (lf 7084360458003596869660) (lf 7305703380186586021930) (lf 18143888236565)) (node (lf 15235326147) (lf 1116992771199696950) (lf 15235326147) (lf 15235326147)) (node (lf 62129454243913) (lf 1117019159881777254) (lf 62129454243913) (lf 62129454243913)) (node (lf 3342697) (lf 8191237149027105013768) (lf 3342697) (lf 3342697))) (node (node (lf 11611185285) (lf 1080949680932519964) (lf 11611185285) (lf 11611185285)) (node (lf 1486246156249423938) (lf 14630469690) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 132507191877809) (lf 1130494776001740822) (lf 132507191877809) (lf 132507191877809)) (node (lf 1053928084040663068) (lf 792710507210866700) (lf 1053928084040663068) (lf 1053928084040663068)))) (node (node (node (lf 13490069641) (lf 136348770959436) (lf 7010501420816051503126) (lf 13490069641)) (node (lf 106114751766673) (lf 7084369478396991160372) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430052505) (lf 1035937872303718472) (lf 14430052505) (lf 14430052505)) (node (lf 1157561459784024256) (lf 1130517868430622782) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 810733705035423890) (lf 83571339903000) (lf 792721502327144480) (lf 810733705035423890)) (node (lf 1414164371814629418) (lf 8855419039062914973748) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6913040483) (lf 126459138850916) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 7453178234893030866952) (lf 3522875) (lf 3522875))) (node (node (lf 720662262378037388) (lf 9150404801462079504412) (lf 7674737344151785357360) (lf 720662262378037388)) (node (lf 1026930679425286276) (lf 8634058111277509328950) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1630361895557480490) (lf 1130500272620437512) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3408249) (lf 5682263784414951669772) (lf 3408249) (lf 3408249))) (node (node (lf 15503515811) (lf 8412535047308448284716) (lf 15503515811) (lf 15503515811)) (node (lf 5167996941) (lf 1117015860944044090) (lf 5167996941) (lf 5167996941)) (node (lf 2007267) (lf 1130517866014703642) (lf 2007267) (lf 2007267)) (node (lf 98965375107124) (lf 6493929535256949604372) (lf 98965375107124) (lf 98965375107124))))) (node (node (node (node (lf 1597573) (lf 963870384875814966) (lf 8191075026037589147668) (lf 1597573)) (node (lf 58827831861283) (lf 8043645201829859950636) (lf 58827831861283) (lf 58827831861283)) (node (lf 1513262256791060552) (lf 8412616123096857378880) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 8121147479) (lf 137999715991588) (lf 8121147479) (lf 8121147479))) (node (node (lf 774704907278172292) (lf 1035951068658057312) (lf 7453367393773962166294) (lf 774704907278172292)) (node (lf 169328347856932) (lf 1080962874132086836) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610245066907) (lf 9150639012831959007304) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260685) (lf 5460866824533992112136) (lf 3260685) (lf 3260685))) (node (node (lf 13745439023113) (lf 128653061865496) (lf 7010555471708161441828) (lf 13745439023113)) (node (lf 12886466742) (lf 981884780365168694) (lf 12886466742) (lf 12886466742)) (node (lf 1099008066820260004) (lf 9150621006130030886998) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3342667) (lf 6272640657369000624136) (lf 3342667) (lf 3342667))) (node (node (lf 1008911880453030032) (lf 900805692481929244) (lf 8781587035567761784900) (lf 1008911880453030032)) (node (lf 8486466157489704943750) (lf 1116992771602710582) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826572574827) (lf 1103472078054785036) (lf 69826572574827) (lf 69826572574827)) (node (lf 810731505138958360) (lf 7305586270103599759372) (lf 810731505138958360) (lf 810731505138958360)))) (node (node (node (lf 4630585349) (lf 126453166161978) (lf 7231979442191768993812) (lf 4630585349)) (node (lf 97318390243469) (lf 126455380754476) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 136352327729216) (lf 1728595) (lf 1728595)) (node (lf 206716307161192) (lf 134701315325990) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14027202705) (lf 702645108646051864) (lf 7305631313796454940698) (lf 14027202705)) (node (lf 11437512784544503480342) (lf 8043681235024925491252) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1576312652513886294) (lf 1026940568519524428) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3326235) (lf 6124985639985762959368) (lf 3326235) (lf 3326235))) (node (node (lf 1253513) (lf 8855473066865280729112) (lf 7305766428382346068006) (lf 1253513)) (node (lf 12953460897) (lf 8855301946572114755638) (lf 12953460897) (lf 12953460897)) (node (lf 131407143297191) (lf 1035953267077333092) (lf 131407143297191) (lf 131407143297191)) (node (lf 3514795) (lf 7305703361494888349704) (lf 3514795) (lf 3514795))) (node (node (lf 55528894275589) (lf 136349911810076) (lf 55528894275589) (lf 55528894275589)) (node (lf 14027399367) (lf 1035937872303685690) (lf 14027399367) (lf 14027399367)) (node (lf 131957436235982) (lf 1130496974890811412) (lf 131957436235982) (lf 131957436235982)) (node (lf 774704907143184412) (lf 7010501415318493364236) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 13221798021) (lf 1008916276754251848) (lf 6272586621870053474326) (lf 13221798021)) (node (lf 516135) (lf 9150611975841031946284) (lf 516135) (lf 516135)) (node (lf 14430134471) (lf 8634112159970596012096) (lf 14430134471) (lf 14430134471)) (node (lf 1941693) (lf 1103489672657010736) (lf 1941693) (lf 1941693))) (node (node (lf 14161240211) (lf 810731504266543128) (lf 7010501426313609642016) (lf 14161240211)) (node (lf 1499289) (lf 123157382692916) (lf 1499289) (lf 1499289)) (node (lf 6510223393) (lf 125358956118106) (lf 6510223393) (lf 6510223393)) (node (lf 3391797) (lf 7305586267904576503816) (lf 3391797) (lf 3391797))) (node (node (lf 1946378261) (lf 8264952078723155656732) (lf 7453340383171314171946) (lf 1946378261)) (node (lf 14161633475) (lf 123157516910646) (lf 14161633475) (lf 14161633475)) (node (lf 66527500738633) (lf 1117024657439916144) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457387) (lf 7674737322161552801800) (lf 3457387) (lf 3457387))) (node (node (lf 15369281669) (lf 7379508371979579588652) (lf 15369281669) (lf 15369281669)) (node (lf 129207314800843) (lf 15704342586) (lf 129207314800843) (lf 129207314800843)) (node (lf 1153054011731837104) (lf 1130500273559961622) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 819749699509993516) (lf 855760901994168332) (lf 819749699509993516) (lf 819749699509993516)))) (node (node (node (lf 1269899) (lf 15033491552) (lf 8191102048734865047574) (lf 1269899)) (node (lf 16174817457) (lf 7896026217641687826484) (lf 16174817457) (lf 16174817457)) (node (lf 16711950489) (lf 123158724870216) (lf 16711950489) (lf 16711950489)) (node (lf 3260675) (lf 1130534361105285182) (lf 3260675) (lf 3260675))) (node (node (lf 1237015) (lf 9150449835259330035736) (lf 855771897110446112) (lf 1237015)) (node (lf 12953559213) (lf 8855446060660679245876) (lf 12953559213) (lf 12953559213)) (node (lf 15772459235) (lf 15301853284) (lf 15772459235) (lf 15772459235)) (node (lf 3440961) (lf 6125039683181291503624) (lf 3440961) (lf 3440961))) (node (node (lf 846764701413179532) (lf 85767007715356) (lf 882809987549134910) (lf 846764701413179532)) (node (lf 56630687899719) (lf 8486511180285328752694) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411765419) (lf 1130511267736879112) (lf 131407411765419) (lf 131407411765419)) (node (lf 3506553) (lf 6272559594774731063308) (lf 3506553) (lf 3506553))) (node (node (lf 11879637157) (lf 9150404810258172526636) (lf 11879637157) (lf 11879637157)) (node (lf 14027448523) (lf 1080989262411497530) (lf 14027448523) (lf 14027448523)) (node (lf 2023651) (lf 1130494776672829472) (lf 2023651) (lf 2023651)) (node (lf 12080734260) (lf 7674521155976508391444) (lf 12080734260) (lf 12080734260))))) (node (node (node (node (lf 1597575) (lf 1053942377691824182) (lf 7305649324896429572116) (lf 1597575)) (node (lf 1053936882281627786) (lf 9150449846254446313516) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 132505178595529) (lf 981890277923455040) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523800631) (lf 1130500274633703462) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695883) (lf 1117018060974129252) (lf 7453376400973216923670) (lf 1695883)) (node (lf 12148170917) (lf 864790089602433076) (lf 12148170917) (lf 12148170917)) (node (lf 1126021967331803290) (lf 14362001484) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3277077) (lf 6051162634893771505672) (lf 3277077) (lf 3277077))) (node (node (lf 1261021641035644936) (lf 8043744270026546003992) (lf 7453340379872779288612) (lf 1261021641035644936)) (node (lf 1581121) (lf 1053942375476838454) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 8412724223781565628506) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 7453232278088559411208) (lf 3342673) (lf 3342673))) (node (node (lf 11476967587) (lf 900805695837372444) (lf 8191291226307494019142) (lf 11476967587)) (node (lf 40136939708425) (lf 963875879145439290) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523751535) (lf 1130496974353940492) (lf 8523751535) (lf 8523751535)) (node (lf 83571944030232) (lf 5903651734897633214476) (lf 83571944030232) (lf 83571944030232)))) (node (node (node (lf 2483200005) (lf 9329164346) (lf 7453367392674450538516) (lf 2483200005)) (node (lf 8707709976289488486564) (lf 11543756844) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12470404365078690807826) (lf 8265123235300205346880) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2040055) (lf 1130500274902138922) (lf 2040055) (lf 2040055))) (node (node (lf 5570207763) (lf 6715389545532692463640) (lf 7010510430214329516058) (lf 5570207763)) (node (lf 12282290327) (lf 9150485879449511854132) (lf 12282290327) (lf 12282290327)) (node (lf 123710025195727) (lf 126452293746764) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277089) (lf 7305577260705321746440) (lf 3277089) (lf 3277089))) (node (node (lf 1270064576834265106) (lf 9150666008041444212760) (lf 7453376409769309945894) (lf 1270064576834265106)) (node (lf 1597507) (lf 109963377180726) (lf 1597507) (lf 1597507)) (node (lf 1071983720075411622) (lf 9150666049822886068324) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3424613) (lf 7453340364479616499720) (lf 3424613) (lf 3424613))) (node (node (lf 10773348927598900822020) (lf 9150593952646429409308) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114912455598217) (lf 622650) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856913457) (lf 1103489670777962516) (lf 62129856913457) (lf 62129856913457)) (node (lf 85771235573788) (lf 7305658327697637818380) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 1368199) (lf 1105996) (lf 7010483406417541988374) (lf 1368199)) (node (lf 4362477613) (lf 1035922480751755308) (lf 4362477613) (lf 4362477613)) (node (lf 14967038103) (lf 8855491103254022799424) (lf 14967038103) (lf 14967038103)) (node (lf 1720444884563640382) (lf 1103503966308384816) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 83417800140907063963435012) (lf 100065759117336) (lf 7305658338692754096160) (lf 83417800140907063963435012)) (node (lf 1482905) (lf 131953475846196) (lf 1482905) (lf 1482905)) (node (lf 15101321377) (lf 136354072559706) (lf 15101321377) (lf 15101321377)) (node (lf 3359031) (lf 675614717875765256) (lf 3359031) (lf 3359031))) (node (node (lf 1946329101) (lf 810733703289798684) (lf 7674737340853250474026) (lf 1946329101)) (node (lf 55530505183301) (lf 131953610063926) (lf 55530505183301) (lf 55530505183301)) (node (lf 13282196226605860044872) (lf 1130485978969063432) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3441009) (lf 7674755336560062316552) (lf 3441009) (lf 3441009))) (node (node (lf 125906229436549) (lf 8412526040109193527340) (lf 125906229436549) (lf 125906229436549)) (node (lf 1053962173398212746) (lf 117656200593466) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1153054011597390000) (lf 1130493676758532122) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 963864887586111532) (lf 891789699013197836) (lf 963864887586111532) (lf 963864887586111532)))) (node (node (node (lf 42334217805837) (lf 16107233392) (lf 7453250300183650320406) (lf 42334217805837)) (node (lf 1466419) (lf 8633895980591412068404) (lf 1466419) (lf 1466419)) (node (lf 136354475983000) (lf 131954818023496) (lf 136354475983000) (lf 136354475983000)) (node (lf 3482023) (lf 1130514570432561222) (lf 3482023) (lf 3482023))) (node (node (lf 1252030384833749010) (lf 8043681219631762702360) (lf 882793494874718240) (lf 1252030384833749010)) (node (lf 12684992669) (lf 1026919679543509044) (lf 12684992669) (lf 12684992669)) (node (lf 15504007363) (lf 15436071014) (lf 15504007363) (lf 15504007363)) (node (lf 3178821) (lf 7305631303900850290696) (lf 3178821) (lf 3178821))) (node (node (lf 53330676293661) (lf 1035913683047759900) (lf 7674755366246876266558) (lf 53330676293661)) (node (lf 12027736550504451858498) (lf 8486529194683838267446) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 9224444023324234301610) (lf 1130514566271811592) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3416479) (lf 7305577262904345001996) (lf 3416479) (lf 3416479))) (node (node (lf 11879637129) (lf 94563100737580) (lf 11879637129) (lf 11879637129)) (node (lf 13893198023) (lf 1080990361923141690) (lf 13893198023) (lf 13893198023)) (node (lf 2056403) (lf 1103489671583268896) (lf 2056403) (lf 2056403)) (node (lf 1080962875944468532) (lf 6125012668180596998164) (lf 1080962875944468532) (lf 1080962875944468532)))))) (node (node (node (node (node (lf 548883) (lf 100064886734902) (lf 6125039689778361270292) (lf 548883)) (node (lf 1450121) (lf 1053936877918699564) (lf 1450121) (lf 1450121)) (node (lf 16040845519) (lf 128651317035066) (lf 16040845519) (lf 16040845519)) (node (lf 9224480056518695862450) (lf 1130496975964553252) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 95117487743109) (lf 1035945571099918422) (lf 7231979443291280621590) (lf 95117487743109)) (node (lf 3959873587) (lf 900818886352912436) (lf 3959873587) (lf 3959873587)) (node (lf 6376087627) (lf 8855464086054305038408) (lf 6376087627) (lf 6376087627)) (node (lf 3211529) (lf 1130525565817438282) (lf 3211529) (lf 3211529))) (node (node (lf 819738705199775878) (lf 1035911484024651800) (lf 909815092638990368) (lf 819738705199775878)) (node (lf 69823350956091) (lf 9150666023434607001652) (lf 69823350956091) (lf 69823350956091)) (node (lf 57731139018789) (lf 16107159664) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227975) (lf 6125057697579801018376) (lf 3227975) (lf 3227975))) (node (node (lf 123705863938201) (lf 105563585773596) (lf 7674737355146901635140) (lf 123705863938201)) (node (lf 127008023060679) (lf 8855473083357955145782) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726061) (lf 137997836943368) (lf 15906726061) (lf 15906726061)) (node (lf 3473791) (lf 8781316788803793485836) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1597587) (lf 105562444922938) (lf 8191102047635353419796) (lf 1597587)) (node (lf 24741897609229) (lf 11543347244) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353681) (lf 117660629778496) (lf 132506252353681) (lf 132506252353681)) (node (lf 16712130775) (lf 1130512369261789222) (lf 16712130775) (lf 16712130775))) (node (node (lf 11879456909) (lf 1117019160754192486) (lf 936831192845123606) (lf 11879456909)) (node (lf 9002857884217955877012) (lf 8486367063997741006900) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 745501) (lf 15704342604) (lf 745501) (lf 745501)) (node (lf 3326231) (lf 7231754255613330292744) (lf 3326231) (lf 3326231))) (node (node (lf 88520954912905) (lf 9150566928849641881624) (lf 7674728330355460833316) (lf 88520954912905)) (node (lf 1441187619047604256) (lf 105565330604086) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 108203214782563847118798918) (lf 9150666044325327929434) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490135) (lf 7010528434717234380808) (lf 3490135) (lf 3490135))) (node (node (lf 15235080355) (lf 117658213859356) (lf 936859780147445834) (lf 15235080355)) (node (lf 44535120437257) (lf 1053947873035026490) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192090855) (lf 1103490769752735756) (lf 132507192090855) (lf 132507192090855)) (node (lf 1026904286984699928) (lf 7010456379322219577356) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 11074084997) (lf 1035933476740448320) (lf 8191246162823429537812) (lf 11074084997)) (node (lf 401451) (lf 8855419034664868462636) (lf 401451) (lf 401451)) (node (lf 14698569875) (lf 981890280339488832) (lf 14698569875) (lf 14698569875)) (node (lf 2056429) (lf 1130525563669954602) (lf 2056429) (lf 2056429))) (node (node (lf 10403094675) (lf 774702707247513624) (lf 7010555466210603302938) (lf 10403094675)) (node (lf 135801968320663) (lf 1026919677798481972) (lf 135801968320663) (lf 135801968320663)) (node (lf 123160269373646) (lf 125358687682646) (lf 123160269373646) (lf 123160269373646)) (node (lf 3309861) (lf 5682272789415183171592) (lf 3309861) (lf 3309861))) (node (node (lf 981870491076804746) (lf 8486276978811053899804) (lf 8191291208715307974694) (lf 981870491076804746)) (node (lf 13356277955) (lf 981884780365316150) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 1053968765098475622) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457383) (lf 7305793433487435923464) (lf 3457383) (lf 3457383))) (node (node (lf 15369281699) (lf 1035913684658733084) (lf 15369281699) (lf 15369281699)) (node (lf 58829979623499) (lf 136347495530554) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657386792661942320) (lf 1103469879702585366) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 963856091493089308) (lf 765688909446594572) (lf 963856091493089308) (lf 963856091493089308)))) (node (node (node (lf 145140366778372) (lf 128652189450316) (lf 6125057705276382412822) (lf 145140366778372)) (node (lf 12953460909) (lf 1080958477025542188) (lf 12953460909) (lf 12953460909)) (node (lf 16711950551) (lf 1116998269160849472) (lf 16711950551) (lf 16711950551)) (node (lf 17248952545) (lf 1103490773108179006) (lf 17248952545) (lf 17248952545))) (node (node (lf 99516339626117) (lf 83567984459800) (lf 8781397864592202580000) (lf 99516339626117)) (node (lf 1116998272919437464) (lf 8265123228703135580212) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 141302345375905) (lf 131956428636256) (lf 141302345375905) (lf 141302345375905)) (node (lf 3391803) (lf 7010456377123196321800) (lf 3391803) (lf 3391803))) (node (node (lf 103914386186389) (lf 100066027552796) (lf 8781505959779352690736) (lf 103914386186389)) (node (lf 125357748953282) (lf 9150548930943806783542) (lf 125357748953282) (lf 125357748953282)) (node (lf 1630363545429098570) (lf 1130494775062216712) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3473779) (lf 999873891047030792) (lf 3473779) (lf 3473779))) (node (node (lf 6912663591) (lf 7379517379178834346028) (lf 6912663591) (lf 6912663591)) (node (lf 44535388921869) (lf 119855223881786) (lf 44535388921869) (lf 44535388921869)) (node (lf 1666396739890462770) (lf 1130507970409906202) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1116987274916986924) (lf 6051207677487115059220) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 1138821) (lf 100064618446902) (lf 7231844334202947633172) (lf 1138821)) (node (lf 7181017131) (lf 7379562415175108132908) (lf 7181017131) (lf 7181017131)) (node (lf 62127843418185) (lf 900825483691229248) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023543) (lf 1103490771363348516) (lf 2023543) (lf 2023543))) (node (node (lf 702640716170477700) (lf 117656804900950) (lf 855766399552307222) (lf 702640716170477700)) (node (lf 12282388627) (lf 1026919677798334516) (lf 12282388627) (lf 12282388627)) (node (lf 52232909905947) (lf 9150620998433449492552) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326217) (lf 134705073422430) (lf 3326217) (lf 3326217))) (node (node (lf 963870385950048390) (lf 123155503644696) (lf 7010528450110397169700) (lf 963870385950048390)) (node (lf 69823216705591) (lf 100060658876470) (lf 69823216705591) (lf 69823216705591)) (node (lf 1603338648727093284) (lf 8855464093750886432854) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3490121) (lf 7231862342004387381256) (lf 3490121) (lf 3490121))) (node (node (lf 864779649611399312) (lf 8412580074508629049372) (lf 909834883848290372) (lf 864779649611399312)) (node (lf 8486430125394151096454) (lf 1053942376819408950) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080994218402152620) (lf 1103464381473275916) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 702645114081869848) (lf 6272568601973985820684) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 872488965) (lf 117656804573242) (lf 7674611227969055965204) (lf 872488965)) (node (lf 97318390292621) (lf 119858310889516) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069898670224) (lf 126456722931776) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577650871) (lf 1130517866820010022) (lf 16577650871) (lf 16577650871))) (node (node (lf 14026940553) (lf 128652189614186) (lf 6272613645666841002010) (lf 14026940553)) (node (lf 11437512784544503578662) (lf 864790092957876276) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826911) (lf 1035945568885194828) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 5534689829625983565832) (lf 3195163) (lf 3195163))) (node (node (lf 10805780617) (lf 9150611964845915668504) (lf 999889284209819684) (lf 10805780617)) (node (lf 12953559217) (lf 8412580088802280210486) (lf 12953559217) (lf 12953559217)) (node (lf 127008828350631) (lf 8634112179761805312100) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342687) (lf 8191120055436793167880) (lf 3342687) (lf 3342687))) (node (node (lf 1351717) (lf 126454307012636) (lf 1071978764487688286) (lf 1351717)) (node (lf 114912455614661) (lf 109956263641146) (lf 114912455614661) (lf 114912455614661)) (node (lf 131957436268774) (lf 1103469879568367636) (lf 131957436268774) (lf 131957436268774)) (node (lf 1080947482513244184) (lf 7305631306099873546252) (lf 1080947482513244184) (lf 1080947482513244184)))) (node (node (node (lf 13221601413) (lf 109960491532360) (lf 936830093333495828) (lf 13221601413)) (node (lf 352295) (lf 8486529189186280128556) (lf 352295) (lf 352295)) (node (lf 12618104422856248672278) (lf 8634103152771341254720) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105533) (lf 1130534359763107882) (lf 2105533) (lf 2105533))) (node (node (lf 12013723795) (lf 8412526029114077249560) (lf 7674737332057157451802) (lf 12013723795)) (node (lf 16711606453) (lf 98964502839348) (lf 16711606453) (lf 16711606453)) (node (lf 6510338129) (lf 136353804124246) (lf 6510338129) (lf 6510338129)) (node (lf 3440941) (lf 6493929528659879837704) (lf 3440941) (lf 3440941))) (node (node (lf 18143888236557) (lf 7379508363183486566428) (lf 792726999885283370) (lf 18143888236557)) (node (lf 13624729795) (lf 100064014467126) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755017) (lf 9150666053121420951658) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359083) (lf 882780300735184904) (lf 3359083) (lf 3359083))) (node (node (lf 15369347237) (lf 1116978477951549468) (lf 15369347237) (lf 15369347237)) (node (lf 1486246157188948034) (lf 15033172026) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 132507057660081) (lf 1103475377260806166) (lf 132507057660081) (lf 132507057660081)) (node (lf 1116978478555529244) (lf 7231979437793722482700) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 13490135177) (lf 14362402902) (lf 738672809240461334) (lf 13490135177)) (node (lf 132504104607917) (lf 7379517383576880857140) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711868569) (lf 109959619117128) (lf 16711868569) (lf 16711868569)) (node (lf 3162371) (lf 1130525565012131902) (lf 3162371) (lf 3162371))) (node (node (lf 810731505810817156) (lf 105563317338136) (lf 7231979448788838760480) (lf 810731505810817156)) (node (lf 1414164371814629402) (lf 981883683269722164) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7181475939) (lf 128658162139236) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 7674539163777948139528) (lf 3350935) (lf 3350935))) (node (node (lf 846764701413228692) (lf 819740902544556060) (lf 891809490222497840) (lf 846764701413228692)) (node (lf 125357547602052) (lf 8855419040162426601526) (lf 125357547602052) (lf 125357547602052)) (node (lf 131407546245323) (lf 1103486371437723656) (lf 131407546245323) (lf 131407546245323)) (node (lf 3424633) (lf 5903624713299868942348) (lf 3424633) (lf 3424633))) (node (node (lf 15503646887) (lf 8486322023603420708908) (lf 15503646887) (lf 15503646887)) (node (lf 5436448837) (lf 123153758814266) (lf 5436448837) (lf 5436448837)) (node (lf 2007251) (lf 137999044902938) (lf 2007251) (lf 2007251)) (node (lf 900818890580885556) (lf 7010438369321756573716) (lf 900818890580885556) (lf 900818890580885556))))) (node (node (node (node (lf 1138823) (lf 1008906381149601846) (lf 720657311219318804) (lf 1138823)) (node (lf 129204227498147) (lf 8412580083304722071596) (lf 129204227498147) (lf 129204227498147)) (node (lf 1513271052884082760) (lf 900825487046672448) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 8121147447) (lf 1103512761596231716) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187979) (lf 1117015861950873696) (lf 7674728322658879438870) (lf 1187979)) (node (lf 169328347856916) (lf 1116991671687921716) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610245001371) (lf 1053952272424058952) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293453) (lf 5534653800828964536328) (lf 3293453) (lf 3293453))) (node (node (lf 18143619768329) (lf 131951596797976) (lf 7305703376888051138596) (lf 18143619768329)) (node (lf 1573055) (lf 1008906378532044854) (lf 1573055) (lf 1573055)) (node (lf 1099004218327990436) (lf 1035945570495938646) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3178833) (lf 7010510420318724866056) (lf 3178833) (lf 3178833))) (node (node (lf 2617548835) (lf 109961632350236) (lf 999906876395864132) (lf 2617548835)) (node (lf 1646665) (lf 900825483422728250) (lf 1646665) (lf 1646665)) (node (lf 7584211051) (lf 1130493675819008012) (lf 7584211051) (lf 7584211051)) (node (lf 819738704393715736) (lf 7453160222693544607756) (lf 819738704393715736) (lf 819738704393715736)))) (node (node (node (lf 1409392645) (lf 131950724382778) (lf 7674701299961603538964) (lf 1409392645)) (node (lf 130304007577741) (lf 128654404042796) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107619411) (lf 12885934144) (lf 6107619411) (lf 6107619411)) (node (lf 206716307161192) (lf 1103512761730449446) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 7674638256168252833928) (lf 85772107743256) (lf 6272631660065350516762) (lf 7674638256168252833928)) (node (lf 12282388631) (lf 8265042163909842763828) (lf 12282388631) (lf 12282388631)) (node (lf 1576329145255452758) (lf 1026943867054456908) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3178785) (lf 6493920521460625080328) (lf 3178785) (lf 3178785))) (node (node (lf 1269787) (lf 9150620972045170425880) (lf 7453340380972290916390) (lf 1269787)) (node (lf 17248559281) (lf 9150449851752004452406) (lf 17248559281) (lf 17248559281)) (node (lf 135805189808295) (lf 8855491123045232099428) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539297) (lf 792708308187611144) (lf 3539297) (lf 3539297))) (node (node (lf 10773132750418740527108) (lf 10470015004) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 114912455614601) (lf 1080973869248479290) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407344877774) (lf 1103478675661520916) (lf 131407344877774) (lf 131407344877774)) (node (lf 810733704162213916) (lf 7305649320498383061004) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 7231862348606289805445) (lf 1117002667811340360) (lf 6051252714582900473878) (lf 7231862348606289805445)) (node (lf 909351) (lf 1026915281496997932) (lf 909351) (lf 909351)) (node (lf 14430134423) (lf 8855473088855513284672) (lf 14430134423) (lf 14430134423)) (node (lf 1153058959936815292) (lf 1103490772168654896) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 7748434236364146507923) (lf 819738698957897752) (lf 738678306798600224) (lf 7748434236364146507923)) (node (lf 2039991) (lf 125356405981236) (lf 2039991) (lf 2039991)) (node (lf 1585320401457250336) (lf 126458467762266) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424565) (lf 7453160220494521352200) (lf 3424565) (lf 3424565))) (node (node (lf 1946378253) (lf 8486313007608072929308) (lf 855777394668585002) (lf 1946378253)) (node (lf 15235375299) (lf 125356540198966) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642313) (lf 1103458883646619656) (lf 66528037642313) (lf 66528037642313)) (node (lf 3285391) (lf 8191246156226359771144) (lf 3285391) (lf 3285391))) (node (node (lf 99517413499013) (lf 810742496027377708) (lf 99517413499013) (lf 99517413499013)) (node (lf 129207314768067) (lf 16107044922) (lf 129207314768067) (lf 129207314768067)) (node (lf 1085498367919390896) (lf 1130507970141470742) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 94567328596012) (lf 882782499758440460) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 1400971) (lf 15033524320) (lf 747680008495218710) (lf 1400971)) (node (lf 16174686353) (lf 8043600170231632674868) (lf 16174686353) (lf 16174686353)) (node (lf 16711753881) (lf 125357748158536) (lf 16711753881) (lf 16711753881)) (node (lf 3318163) (lf 1103490773510832196) (lf 3318163) (lf 3318163))) (node (node (lf 30238247673875) (lf 864774699795087384) (lf 7305793446681575456800) (lf 30238247673875)) (node (lf 12953559197) (lf 8486529193584326639668) (lf 12953559197) (lf 12953559197)) (node (lf 15369789635) (lf 128658296356966) (lf 15369789635) (lf 15369789635)) (node (lf 3473729) (lf 6493974564656153624584) (lf 3473729) (lf 3473729))) (node (node (lf 1318945) (lf 10469457948) (lf 8781532989073698357310) (lf 1318945)) (node (lf 56630687883331) (lf 8855446061760190873654) (lf 56630687883331) (lf 56630687883331)) (node (lf 129207851638955) (lf 1103490769484300296) (lf 129207851638955) (lf 129207851638955)) (node (lf 3539321) (lf 6493920523659648335884) (lf 3539321) (lf 3539321))) (node (node (lf 1368229) (lf 819749698637578284) (lf 1368229) (lf 1368229)) (node (lf 14027448519) (lf 1117018059967332410) (lf 14027448519) (lf 14027448519)) (node (lf 2023635) (lf 1103475377931894816) (lf 2023635) (lf 2023635)) (node (lf 963869285364187188) (lf 8191029990041315360788) (lf 963869285364187188) (lf 963869285364187188))))) (node (node (node (node (lf 1204363) (lf 1080963975456096310) (lf 7453223277486374420500) (lf 1204363)) (node (lf 128654337392778) (lf 864785694911365164) (lf 128654337392778) (lf 128654337392778)) (node (lf 132506252353743) (lf 1008911876090331200) (lf 132506252353743) (lf 132506252353743)) (node (lf 7986798679) (lf 1103486373450989606) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695879) (lf 1117018061242564708) (lf 7674737329858134196246) (lf 1695879)) (node (lf 12148170901) (lf 105565196386356) (lf 12148170901) (lf 12148170901)) (node (lf 1126020317460381850) (lf 14630469708) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162391) (lf 6124949611188743929864) (lf 3162391) (lf 3162391))) (node (node (lf 10805780631) (lf 8486466127796380549144) (lf 7674701308757696561188) (lf 10805780631)) (node (lf 35738356162593) (lf 1080963973643714614) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616135) (lf 8486529214475047567450) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277139) (lf 7674593206973476683784) (lf 3277139) (lf 3277139))) (node (node (lf 12013838499) (lf 10469605404) (lf 936857581124190278) (lf 12013838499)) (node (lf 57729796874311) (lf 981890277923356730) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826438324327) (lf 1103478675124649996) (lf 69826438324327) (lf 69826438324327)) (node (lf 83572212465688) (lf 6051225687487578062860) (lf 83572212465688) (lf 83572212465688)))) (node (node (node (lf 4630683653) (lf 900825487650652224) (lf 7674728321559367811092) (lf 4630683653)) (node (lf 8707655931444491223180) (lf 963864886713696300) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698602707) (lf 8412697187890150195264) (lf 14698602707) (lf 14698602707)) (node (lf 2105593) (lf 1130507971483648042) (lf 2105593) (lf 2105593))) (node (node (lf 1812127763) (lf 774702702684110872) (lf 7305658335394219212826) (lf 1812127763)) (node (lf 16577388695) (lf 900818889976905780) (lf 16577388695) (lf 16577388695)) (node (lf 123710025162959) (lf 1117021358502264908) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178789) (lf 7453151213295266594824) (lf 3178789) (lf 3178789))) (node (node (lf 120407060603027) (lf 1116976278928293912) (lf 7674737338654227218470) (lf 120407060603027)) (node (lf 4765294659) (lf 8486403093894271664182) (lf 4765294659) (lf 4765294659)) (node (lf 1108012517094375590) (lf 1080989263351119972) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457381) (lf 7674701293364533772296) (lf 3457381) (lf 3457381))) (node (node (lf 88255274414894044026257412) (lf 1008892086894460956) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490495625) (lf 119852807847994) (lf 13490495625) (lf 13490495625)) (node (lf 62129856716849) (lf 1103496267847827476) (lf 62129856716849) (lf 62129856716849)) (node (lf 85770967285788) (lf 8191102043237306908684) (lf 85770967285788) (lf 85770967285788)))) (node (node (node (lf 1630343) (lf 1138764) (lf 7231844335302459260950) (lf 1630343)) (node (lf 7583703085) (lf 8855491092258906521644) (lf 7583703085) (lf 7583703085)) (node (lf 16577650887) (lf 9150639008433912496192) (lf 16577650887) (lf 16577650887)) (node (lf 1720444884563509310) (lf 134701986414640) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10182728842672787832836) (lf 8412535036313332006936) (lf 7453232291282698944544) (lf 10182728842672787832836)) (node (lf 2039989) (lf 136351522422836) (lf 2039989) (lf 2039989)) (node (lf 123710025113761) (lf 14630764634) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408183) (lf 8781325793804024987656) (lf 3408183) (lf 3408183))) (node (node (lf 88521223397525) (lf 819740897981153308) (lf 891806191687614506) (lf 88521223397525)) (node (lf 11953832472922519257092) (lf 136351656640566) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13282196226605860028488) (lf 1130488177992351752) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3457393) (lf 8191264170624869285896) (lf 3457393) (lf 3457393))) (node (node (lf 8412526040113556504708) (lf 8855247897879028072492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1053962173196812426) (lf 1008926169741606970) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 974947) (lf 1130494776270176282) (lf 974947) (lf 974947)) (node (lf 1026915282369413164) (lf 909804097522712588) (lf 1026915282369413164) (lf 1026915282369413164)))) (node (node (node (lf 1206988891270258692) (lf 16644104312) (lf 7674611229068567592982) (lf 1206988891270258692)) (node (lf 3691421747) (lf 8855256909476329340980) (lf 3691421747) (lf 3691421747)) (node (lf 136353804779672) (lf 136352864600136) (lf 136353804779672) (lf 136353804779672)) (node (lf 3514795) (lf 1103496271203270726) (lf 3514795) (lf 3514795))) (node (node (lf 1252047977019793426) (lf 8633977029991542095896) (lf 7453376406470775062560) (lf 1252047977019793426)) (node (lf 864795044384964764) (lf 8855473082258443518004) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15504007331) (lf 131957099724906) (lf 15504007331) (lf 15504007331)) (node (lf 3195205) (lf 7453205256490795139080) (lf 3195205) (lf 3195205))) (node (node (lf 53330676293657) (lf 1116978477548388380) (lf 909831585313407038) (lf 53330676293657)) (node (lf 1468229559387750471) (lf 8634103147273783115830) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 9224435015574619766954) (lf 1103496267042521096) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3359103) (lf 7453151215494289850380) (lf 3359103) (lf 3359103))) (node (node (lf 1368201) (lf 11543199788) (lf 1368201) (lf 1368201)) (node (lf 14966972619) (lf 1117019159478976570) (lf 14966972619) (lf 14966972619)) (node (lf 2056371) (lf 1103492970118201376) (lf 2056371) (lf 2056371)) (node (lf 1116991672695062580) (lf 6272586620770541846548) (lf 1116991672695062580) (lf 1116991672695062580)))))))
set_option maxRecDepth 524288 in
private def p34042 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1924323864100ee01cc12087e298bb29447034a7d83ee08f2530c32b062929464568a51065622b418b8a5194fa19045308de718ba09ac1338b8f14a20c1c6a885eb0bf6191c320820105ae37bc28a8d530aa234ea528ca6114a237ba62eca611bce29f43208a63060e0c3c50c82d113e1298653e85ff0be619043af81fb059229845c7826718ab298c18789f0971f19045c78303061e31825c7c641171e0c1c5994a618ebe17fc2f981fb059219047398a5116b629f412d828714be0bba528c6410bf617ac10086470a2a29440fd85f31432313c1358c5d0a8a375462a4a5f864248143724a5184ce0b8c13a8a5f14a215445304a7d8c82281c135826718062e9c18b8a7d0ebe190460191d90bd617fc2fd85f30c8e07ec10082c90a2a2c745f9830b1ce615145fd8dd58a76365e29f8a93880a16ca53ed1d90bd617ec32386411bce0c2c58e820105ae37bc28a8c050aa22fca456d2251b2e22b48ec85eb0bf6191c3208a7d1bce08046ee851517e606cc54982d9059a2e9c6d0c30b163929f63af91d90bd617fc2fd85f30c8e19040fd82010592145458e8bf314fa2e9c17182d904ea30145498e15180529f61108a7d061638fc1278e209b2f22b48ec85eb0bfe17ec2f986470c824894703875f1b2e394c6d08ba706162c7416482cd03ee2a4c705851503662fca6d0c22114fa38f43af8dd51ca61924322864105a20cec58e8da1055607dc70e4d97844229f432086490c8a09745d382d105c60b6419d8b1d180a2a4c13f92351b2e06bc9375263a41a0a52703cde5244a092c6f34b058c3612c432f48ada44a22b46f38221160937161408294960b29f41068e3e94fb01d43209262915b0884320820d14fa0aa4143830f060622bc4568c61160a378410e80250346377c15582e1020e3712582c641115e088493882d9160a381c931c21d004a486a703c5eb0bf6191c32092731c0d29f693186e50f021b4c93c9267060e29f2933c20d0602499c3af927694fb17ac2fd86470c8229f416882cd15520a540d7851524e929f62f585fb0c8e19045998a7d052a06bc9355279841a0c0493c5263a4c60c0410682f3050e49e614092770ebe499c183864114fa190455482cd166549de1108641244e378293ac2d1059a2aa40d98c4ea4e706cc28a8d3a9c2b06cc2a88e149b43082c19a92351b2e36841138e0aa4e306bc32082e305b2354c582926f852a49b636d86fb0eee46e2935c1b30a2a2dfa934c2950db61bec3bb8638a4cf17ac2ff85fb0be6191c3208b8f05920b5c16681f703de354c58285151a8e184c69d81b309da49962a391c8a4c70834178526180ea190c01780311b4636ec0638165028d29f616882d914f935f6143830f05dd1dfe3c0877f2425357e6be8d5ea4bf17742d9525d8a7e16da92dc3fb0141496602d82bb020d3676097832d0156063a6cbd2591b2e367292cc229044a381a92bc6bb0d131da434452558f021b92929d20d0c6d365e1118d96824f01140934e7d9c56149473e52518ef61a42048c0730121493e8de8738938301cc0268091815202424a3c94712ae06cc4e0524d8c8230042ca8bfaa497010c0228172a4930aec18d52478ed21c1a365c6cb0e5a1c2a922c2571c39490e1a2844d07014906012821ea47f02cc27181948ebf01d43af46d180f20fd405046a38ed21a8a33bc6770da148f60398090a4770ae418d469f8ef21a7a359c7570d6548e632081a3043d48de1d7836aa4570cac15c8314811f01cc04746c9a4561b2291ac161028948ce19583168d5f1dec35752318482091403b819d043d48be3bc87028d6f1adc0c041458c8601d40a2522d8d3e48ae3bc8684a4531ae434dc77b0d35489e03b821aa44b0c5c168831aa447063427452218f061d463be87508ebf190c3af521f85760cb418a521d80ea1d7e06681488cfb19f43af51bfa37e18d290dc643238701d40a446e38c22470a340c6810dc547ee8fd86e4a43306940d38606a42f480c341c6830efd485613b85d4a427184432f51f7a3ee1b92908c281241f18e414b920d8eda1b563be86d48cf71dbc33d920b8dea0c82341c6830ed618e2904c2fb0cad481e3088638a40b1a0c37852038c3a197a900c6830de20c8a8ffc6f10dbb1e0436e46d78dae0c8c33d86f4a3fb1dfc8fdc7810da547e613f82968ecb03ec15846ab8eca179a33fc67f0d5547de3c0876aa3eb19ec37082b08e471e0439151f38ee21b5a13cc279014147c61af800b0dfa1de433751ef8cb6170c219c77f0f021d62214c429013610ca8f6c61d06160aba8f5c011004e0da2118c19d046208628e9c34f23a547a617a8656824f0164055812700e1479e38486a58eae1a920d0c09d013e00aa0cfc19f0342181a8f2c05f07fa0e328f1c1330905478602c80b302620f0403851df8ba6477620380a08893032c22451db8156016409883bf00e1137e26f83f9086147663208c06a3af02c413d51d58e061de438b51d380f20ff41ec44e789ce195a6becd7d0922360a8e8c3f700be0ebc1a3838ea39f016405783bd00e1473617b8656a397068c10c51c98c6e142c8e3c76d0e771df439d51c58a6a46ca211c0cb01aa05ba20dc41b084602828e1c637238319748dfc76b237b1e043bf51bb8c2a18e20a1c0d5028546e630b8638a36f098c2e451b5850e0c0c17651b3834607ca8d8c2630455) (ReplayFast.packedGroup 6 0xd14713421b971e0f74324864304e23664138821b07ba218c1e486410fc616ca1e4c64104e216cc10d83dd0bfe17cc91c805f04f22cac164875f0791218e321807500e601e46c888631bd51f8e13b925c84e307ec04e86430c821f8c0a48025043e09c23f1c3dd079309546ef421b971e0f7432486430436379c7368075028a052400c80c719660f743c48de70c8601d40a480c71b76045493087e30802101c2028e6b1cde0f247344d999bda01d40a281490032031c659cd990141086e1288b8f07ba1924321821b1c2a39146f08075028a05240638cb324ba366605380b102e932ce1ee8de10ebe374432180750292031c6da811500621f8c2008407080a36647238cb307930f24713c3a1089a38660328df586f237a69178684971f0fec5c7421b8c8237a491c85b300be086c12a8e189bd3027412a8df499670f7432186411bd232cc7204df587ba190c3208ddf196638626ccc3dd0c8619046f58e43196749040a44b718d5e1c12595cb7116550f769128cb307ba389c6fa4cb3a44a0f746cc8e15196638f2713ce1524ed36661ee8d991ca537d61ee8d991b9b38846d1c2491ca536661ee8e1c99670f749354bc39c7238f2431c3e710c50f760fd923307ba2f0c7368cb3188e2e3e3208b8e99670f745e18e6d07f6311a5e1c3dd1966311c32085b30b9a2f0a659cc4707ba0fec5e1c2551c5d1c4638286998ef61c421eec3dd0d32392c623470d80ee028234cc3dd080e311a1eec3dd0d321c347108e6900be311c32085b30436093c71f470d8d321c34623471981620282383c0b10e0d1c3632092390b66017c10d827184aa094470c421b8c8201dc10d827101411a661ee86991cd21014623469987ba1a646234707866a063a34cc40504aa389a1eec37307ba48e462343dd8d32388462383dd080239ac1a28707250a148c73947078e0a1dec38883cb07ce093c6d191d91c7d1a66623809f013a190438386990896094412a8e331c32113410f8dcd004a04840844699880202741d0864104a2095493f8e19068a476410d83791b32088438683e70d324a1a383c40108160f74321864509d2094412a927f1c6638646fa91d909a636641f38cb287bb48941ee44c58c8a191c320925e87bb1c1c7438643098a132c1ee92728e0f3a1c32184c5098e0f745e18707247649c2383c71907ba1c1c1b984c524712f0e3218e87098a131c26684cb08960f741d091d51c2a2f0c73a923b04a638fa8eac7190c863a1c26284c7099a132c22583dd0e0e0e845e1471983f61c6273ec2c306352f0e32085b30b6e16e428e8bc29c57190c32083e180f20f825e1c37f23aa106238cc3dd06e6131491c8e7504ae4a22262c3dd1d0e100c26292251cd113161ee8e8707f213149128e6c898b0f7474384071cea094c1ee84c51c2a48ec71f44c59d0e101c26283dd0e0f39d41269244898b0f742628e15245638fa262c3dd1d0e101c73a83ff080602742fd85f30a8613145e187190e0e476412b8e188e330f9c38c4bc38c82390c73e8e6b0436493418b826f17f91c663208bc517921a462cf8bc2898b0f7474381390d22131438391d9246638fa383c3dd1d0e101c73a82571b311a461ee8e87080e39d41ff82571c551316017834507ce020434986910ed21dec38387190989497602e80a0a47317ec2f9864124b9393e1d384149c9717ec2f986410b6e392c29f43dd84a20f72381c4cd0831131632183a106f2131420a43dd9d0e190c320870300f20ffc1ee470384b21c0a725c64308061164265471787f2132a381ce870e06393c03b92390602311a381c6430c82101c26384cd2502385493385b31c8216e49458e4b0e060e8c3bc87170832092c93e4e1d8496095470e528b8c86101c265844b0c8249fc1a283810a3a16da940c643080e132c2fd85f30c8216dc748c4590a7d3a1e94084891d0e094c7484e87a50212247488e8700f2391c91c82571c654a269198e209ceb489473a5287805e020a940c6430c824a04743c489091a3a1a942c34525070e841bd527f9c8601dc91c927ea50301e420083dca4ff0954715527d9c7a1734722527b822e03fa91ac251246949e6344871aa4cf19049335277a4d638e61258e3e988f311c12b82591c41311e71c82551ce92f9e13a833a8ec71df43b185e696e3190c5b8830306162f9a595c6431656311c1878b9ea4eb0d1c1b4527388b239a2938c4d91cd9131622584cd098949be0198062a4d709441238e52a4cf14d42db523584b2393a902c4d308312dc63218b71060e2c52358c6a30d611c063b48700a4031bbc38651d980e61904117821a9c2b01dc91c4e0b98aa0ca2703c07f00ca37be34486929bbb486c06381749baf0c1c1904da18f061b9e3be86e698bb1c7434cc6ef0d3131563b786f4971f17342d94a7d8c2218da372d2010dc91dbe3b8876e8f13379c3af8dd68e4f1c9c39a878894a3044c14b48ad85020a5a3f1c8ad14a2489462e87e314fa190c3208149004a087c72982471c7d29f63af87e30c92190c32286470c8229f45c78c551bba0cec0a49235004a087c1204b8f8fc619242ff85f30c8e0b2491c81f705a208f46f74a7d8fc619242ff85f30c8e0c746f78b8f059248e453e4b8f863a19045c78da123b137961258de49bbb19046ee4def8c82281c5318307143137765c78ba698ab190462a8a068fc7)) (q (ReplayFast.packedGroup 6 0x37bc03f52e5a47a162c21752e381a6470a970c347009e4b7e91e858d06dd19c63388686a5bb015401552db815604c403852d9813616ca96bc45925ab100c1c952c787fa4b1a11bc237014e48f2969d1f30de94566108859522b108e611c8169054d485e1879216a5a346f432d52cf89da142a966c6ef0e71179e2f385c481e710fc24d40ed81e6004407652cb8b2a1972964c5830cad4b1e1a7838ea58b142437d8752a587198432b43718b1217721b3c367002a0dc2960c04f257f0d241b452bd8db60a5295dc30705e14ae60ec82a6a56f164432d52b58c5e118a959c66904ea1752958c6670cad4abe13f830b05614ab630085150a2601541a58368a55712bc24d52a98b2a15aa953c4f50af14a9627b8512a5471db431c52a18cd2195a94ed29d052d4a7e27c84f700554a762f08638a5374a5c274529998aa0c8a94bc18b01414a5627a8514a5270a0417952918ede1d4a947c76f0c714a36277856ca5170d1c1d8838ca51302a4943c04f011d4a061a283a324ff0dec93ecde900cd0f7605983dca4ef113492191e7020549ce01a83a900cd49c627d8578a4d700d41ce837b1bd20192260c4c124cf10fc24c5261819a05020a1c4950285497e27d85b29c9701fc7258180a4bb034c0a05257887e12ec24c4e458b0a3912926c68500cd4916027923ca46b11841da810b246a38ba920c3f9099148e601980669c8716d472185b29b9b140c6e6452b8a5614c43035235856e0afc916c35306a2181a915c133032947fe0278339869a0da2199c3390666195a8f2c3f7071d476e1fc83c1086147661da83928d971b2c0f451d588060e528e7c04b24790cbe1978656a39700bc1d383f100ca37bc04051c58d1e1c7420c51b3a3fe0c82809c00d011d1ade34f86b69f6313d428945d18ba2173c32b4235814e013411a923c9d0f0bf42c582429ce716d42d98e6f89f615fa736c33f06f139ae2d480a08bcf19f42f34e6980aa0da2729c05b24b5392e92886b89c8f101c2da4e4589ea15fa365c6cb06fd390e27d853e9c83495c0c04e3f88060e3271ec4a9030138e614082ec9c670fc40404e2f87ee0e32713c2950daa1bcc1904e2181fe1a9433a4e1d87ee10aa70ac44d020537b601281de8d6303fc358813a9bd711740864de781be086c33a419f833e077a344c68900cd357e2028347071d1e06306860905cd1df62c3823c847f1014050423b847e195411d477b814a48f23bcc69f1bcd1dc634480628ed30d1c1b64767809602523b0c0a908591d5e91680628eab1be4191434d869a0d2c303474f80c648b46f3474d8dba1b4a3a2c0510e891d2e059842a8e8b0a9407744c580be131239ec1451abd1aae3b886aa8e6b1dc43a247258ee21c92370c7710dc11aa63b886a88df71dc439e46cd8efa1b32339c7690ce51b0e3b486c28cdf1de433746f98df61be2376c6fb0dd91b6e37d86da8e671cd4399470f8e6a1c3a3a3c7610ea91d0e3b087468e7f1d8439f472f8f021d3a377c7810e8510f6377843c8e5b1bbc3a6472b8dde1cba38ec6ef0e391c86396874a8d8f1cb436346798eae19e238fc7570e551af63ab86bc8ce31dec33846ff8ef61bfa360c77b0d81179e3b385e6887b1c8421e46798e3e10f2005c679001519d633a800a8ce719cc00546718ce2002a337c66f0015379e05f80fc846301dc11844df8166137a1ecc07907b1025603980948a2b182c28a42a78c1a0a9a6f2c05d23890f6e03c83da87bf01e41ef457b8c8215ea0f9c05d03e5087e03b821e843301dc10c4de180ee472a10ec0770439126e321849a8aff19042bf449d8c86127224fc643093d12663218498871f017c1c7410d80b60432087c05b021d01c602c8070811b01cc046409380e6024a085c05b0215042602d81088a27182c289451b8c16146a28bc60b0a2d146630585188afb19042be45818c8216022bcc6410af1050e03a8142828301d40a0414780ea051a250c64309410e4602f83908727017c1c9438d80be0e326efc34f23c9374602491da9b0f01748d94d83828a360a6bcc1451af135d60a28d749adb05146b64d67828a359a6aec1451ab935c60a28d70823f05146c3410780b6047c0834dcd8a0200aa6ddc0c51b6b016c0834da385ea08f26cccd99029e05347bf4d999f62054c8094d918086028c0474d6989ba0642659c4e303250e5602f8394988f131c264843f093d2f0e059842c8e2b1bbc38a4b2ba46609c2356c7790d5909c61388b2a971f08a401c807e96572cac0ff8e1d1b992cae0a28d71049635b24b8c0bb022603f2431c02706dd1f8e014836e84e309c40a287e304e238540fe814504a235a23f1c1fd1ae11e2602491ce84e31e241388dcc8f1309c470e475f8806150a34ec043014648f2262c0b507ee02821eec3f9014109c60a28271040e051412a8d668793257c185897084e3081c6b8421b8eae1a720a2d225028a086c1e482711c410f2610d81451b4509c670a83c8828b05143af8e152469052621085dc828b0f7410d86490c8609c403a81450292006406384c5014202cc05481748ebf086c70e4271843609c21eec21b0c86190404e82710292009410f83c9a4d62f0a138c3dd1bc9086e0fd8c4707ba19243218b8f0436379c7368075028a052400c80c719660f743c48de70c8601d40a480c71b7604549308401080e10147358e6f1cd2) (ReplayFast.packedGroup 6 0x20227fbc05b00b23fdc76d81131d853fde02d901502323fda404c09f099241d4088805b0032003418c8809267e405408c91af1fed4cfe02d80591db60aac7a04f0380b601647819063202b044404c8019001a045408b82e3032a40548d7c2df01dd41d6088809900ba016c02c8019001a3c8483a8115022e409c87180ef05b606528d1d1af234214848d151af8a4614948d7533d85ca1e8299dc30b24064ce619088558df21e2a404c81702fe202241fc8550f3605fc41f4ff5822e04647fa5109a1f20ea48845337a13e0e8c8535335a1621e82999c7a110ea05fc421533180be0174995c4f30a7d4ca6345870907420de400280648aef15d42bb8538a64b034c064816e8d131054051c6890e35010e02180a300e11c061f183cb06be1c043895323880a0e3a98fc4fb0b014b162d684fb0a714afe04d85b6a57b0d241ec4495892a470a09ec491027949b605f81028bb7014c1b745d78bae19342ed46b1817e053408986b0a3d305fc8e7d2990c75431617e817102ea031c8e150c3880215c41ab83daa177336c2528ca8a17304dc1e2849c8e5f1cbc36950b795ae26b406d8910a1631f0c06d87f2a15b1db439d8508a103184c31a507d8cd647a282ac4ef0a11408e21f8499258e118a800c35d0aaa14227fdc65502e2473c0b74231846239127f1c4f30a253f0628a851300aa4afa7d2c4ef258a159a7d1c59309e2159a7d0c36306ca00aa431c01110c53e7e18583229f3b013c04a4e6f80f201dc7374f8984b6171237dc6fb0eb9219e95e8740906701cc03b858d03b2090a40fc07300ee099c40ec1cb0475206620785c28ffb01e403a849c8ff71fec7cc83e31f251fee1f383eb212d1fae256885e8f9b46f432e47ad8b12195a3cac5910cb90a662d385d484830b8c440879505321f6c13387cd05ea01cc03b82410476161c2c681af0fd6207c16c87ad0ff91fae0d782d90fd618e43b6873b0daa37143fd931f0ff11fae2ef86170fd620646e285510fdb142c3e9c73f0db10a663ca82e3110201cc03b88070fae185c3e6883705321db431b855104ce20cc3e4c1cf04750a663ca87d705c6220440382990f7a1b543e447cd85ea01cc03b826f215d1f2617082d90f321fb413f80db052d0a6699181af0f92036415287ed04fe49b414c47c985ea1e5e039807502e51e5617188810f2a1e5c40347a985ee01cc03a932a8f2f0b8416c87990fda09fc3cb87bd01b649b414b47978fda09fc039807505ee46e43b686d526520a5a3cad32505b20b84110931100f201cc00f800f00ee008403a80e90f2a0cd419687a90f9208443cb87cd1f4a42e40fb81df1f42391403e88668f9b007c00780e900e60ba47f28f79044a40c23cbc211044201e4039800f00ee00843f58797103a036c7228ffb03be206417481b322291f261968335003e003c074807300ee1f243f5879701b63dd403e88108f93007c00780e900e601dc03a87c91f823f947ba82291fc640ac80c82ab03ee408a3e4cfa320aa430c86282ab045242ec0fb90b68f5301cc03b80750f761edc14387a90f920bcc7d190c30dd208a48f98dc48f93088403c800f00ee00841088fa50f9a42e472281de8f531e3c04b819100f201dc3e987c701f61f2410882e90f9a39143d447c9812e01e403b807520fa35a424e908109221f223e9c07900ee495c3e987c9061e1ea472287cd042212348aa47a98f6e0884039800f00ee00840ef87cb03664454887479585c20b6417188810f2a1ea43dd47ada4da37123d4c7b71fca49b44564795803e0b8400782d901d20884988807900e601dc01080751f5608448568ffb20023e247ce81130f5a1e5472281df0f5206cc7cf50ad85c20b6400f800f01d23eac03982e906363eb2800c225044e0564858820121593fee03980751eda0894113900104023fea997c30f0dc53e9e7ea822722413e867c48fa105563e9a7e0c07300ee3f040a990289f93089c1118fc8a65b1db436a8dc49f4b01cc03a822704463e9288acfb5044a44527ffc4ef0a153eae03b8fff1f56053c0a990089f573ffc03980771eea05347d5532b831a05c2994c0d902e53f8e9948fe3065a3fba7f2c7c50f46036c3fa4fe39fc63dac0a78fe4a6533fac1748fe2a64f188c3b2532585ee01cc00f800f00ea0b8416c80ef02e542e6039807700ea3e7c85b822521714c8e17b807300ee01d411d833502e14c8633e85c2a15f162c12046eb8e8e1baa7ffc07300ee01d47d190af02b23ffa98fc4ef0aa2142a859cfad21654c4600f81251b693eb6988900d02a63eb2989c6e70dbd47d68fa8784a1674c4c859531d85621a043bb531b80f201d498cc43f093d48263069208a62f01cc03a818702e14c56039807502e14c4e80181591f4d4c460a6814f1ef106a60d481ab0c0d4c3e04882fd011d0f3e1a283810e220f3a986c4dd09914c2e0cb866ea60f012c983530987c60fc47e85307814e08bc91e53058c321972981c405072508b61169301833a0862175c2eb0ec5011e0238070991b15542a88c8c990f152c2a78547190d1dfe3bf876aa5ff13bc8e452fd8aa2143c8e3d1c70c6d4bee277850ca5f30f9c1f18f7aa5ef129465352f58b8a4bce33e8772a5e34a648dc52ef87b21602976c0b3014a3e0215ac3a124fa0dfa156c2ad0bc20ad2975c02f07ce0202974c05101dd4b9e29a81f29bdf))) (q (q (ReplayFast.packedGroup 6 0xe5c00c800d025a03bc152888f0a460b7c23f87d30a2e229402f805d0c5614fa447c895066e01647a78541095e05dc2fe864d09d221861cb809f013210b42c488788bfb15042fe8895066e461c99980590cae1384442888b089a2182445c05b00b23b4c1cc8ed8910b0e7c9a848618a8212bc43087d3112a0cdc99985fd230e195c2708885003204b400680ef054a146443c80591e9d218644a8337266615042fe9093230e195c333863f111e222c30886390ee619f4430488580b247bc76048619112155c430840f04ae170a2fec4af013e017c02d8059003a00642fe85f30c863574715921b08c6113439e8884a667016400c800d0c1a3564937c12d01dd462e02d80591da60e6c76e5187a30e01641cd918aa30f01648c38ec4a3173aec8c3c12d1011424e19b889500be017402c8f1b1e320e6c791503b822e1e9e7208062866f1e9c1d483372076017c824503b8f4e00d41d483a7066e0e5c02f805b0032003409690a1233e3c0c3d784cd220a045c031868b0d7a06040a580ea8f5f138c78147a7866e225402f87a70f57461c1d5918a8f4f0e5c781805f112a0cdc81d812d00b6424c00c800d09c643dc08b926f0f4e46bc3d847a78a9e155c2aa87ab0f5e1e9c998c5891fc549be44a833700be462a2e8c7730c750cde1d183a1073a051444a8397013e026402e9041232639ec89d812d085a09248b588090ba10cbe19b832ea4bf08448da47d380be016c30085f508c51cae2cc830b260912de353872b096d143e3e9850ea343027c04c926b0859462604c9188a33b02641cb9189813e10b2895c77f14f944960a08eeaa1f70264006930f0122411e2c586569adb0c4c79d4b2b80b22cac6b65045a4a647e2449c01d001a182c1b64541a08a0e5c02f8059003a00342a0889309b23d5c7b3839b06d23d32449c5411126411c1cb90fb073201649a98f4ea203202432b50fb8a82224c82390f980b23d92756cf5d07d63ab243cc85d06ba21e2823c39700b20e7c1cd93531e95224e2a0839700be016400e800d1eaa224c1d283691e8d224e02c854100be3d622a0d04511261504823839d07520e9c02f90f909b2468287cc05f00b60064006919d213e04b426e80ef01d64404152814b022e42648945047912604b444990450a8243ec26c84dd21f2411c1cb805f0032003407780eb054a052c9a9912b07424264892512ba132449a87cc39700be0074006836921ee0e8487c50fb872e0074006912b23120e841b4919109c643ea8c4c05f003a00341b49188a257411c02f8019001a497c09680ef01d60a940a590992255497e1cb83a326a6465a84cce4124dd411e1cb801d001a0da402f805b208e0e848c4909309ba497a823d0472322425c26e811721f1411e26c84e32132045c87d5045a692224a44bc76d0daa47e2449d33300be224c82291ef112b0e5c9a948938a824ccc02f9047013e412426c82cf112e153c2aa889511264cc42645333872e027c04c933307420e8c827905109b210aa9a9c01d001a0da2999c0591d8601649a98059216a4cca9a9c4d926674ccc7604541872e027c04c8059099a1ac42a0935308563b02452c89b11494d4e2669348a6a30e6c7a54f519ed20e6c7a8534d89e6145244dc54f0aaa226a387c70f0ee94d261cb82cf26911506167839726921ac41cb809f013215041d1842b209d4d0636a829a8a831ac41cb809f0132017c9a0453d8a8217d429e534188564112915c099245542d61cb8f02a027026480946b18d623ea61cb82cf08f1054e7d490b502a63eba7d4c159029a3ea292fc11721ed1ac63588111072e0b3c24146b1a6821ac49a6925f08960eac02f805b214241240998031017644143ab927aa66318ac998534f8c22196a9a6c12d0f414d06358805900be017478d825504923cec9198f34a2130cb412a8f3a8d6310341cb82cf013e44249a6844b0906044435884c6a4d70074006858906d51ac61cf83a100b20b3c1cb93491d8a4d1488486b1268204cc9355349825a120a358c48501761ac407f8ef30d42125c34c93491ec14d361cb84788e231c441e5534b860e484a99ec09f003a4cf29a4c345079522763f287ff036622729a3c6d505293b8627685089d633b847598e95029e3ac2770d3471d36054c770534782b2053474c53438366143a99ec58307b5418e36b88ac859f0b8c167933d20c611ac42880990222065400c800d26864d049a28113235e4cce02f80591d8a0e7c75e5063a0c64cf443780fb05ae204a831c2e301324cf408881952666027c02d9062a4ff0024001927ea0c71324831534580be016c02c8edd073e3b529a1c05f00b60eac1d090a1022e44129a0c05f00b23c141cf8efca67f1624289533786c21bfc343526b8f4a497e206879ca3df017c8f783a1074e40ea8f7c05f00b23af41cc8ebaa213017c02c910923420eac7ab510987420e7c7b350758b1a195a713c27f1c4d405619f926a9fef219c9674f018a7e497c2a0483f8c3216648f748098032003407582fb01dd0b3e99e82cf10123c0c1718111003a00341b48f01107e4424428483f8222017c02d8117266e20fa780c05f00b23c047b28f551e960e6c41f4191832a0bdc0c84f03813e026421548098222026416d42cfa67a044404f809908d613241678f0305b70b8c0ca42cf813e13240888019001a3fdc07782db059e) (ReplayFast.packedGroup 6 0x44aa823d1f925a60ca2809c55522553fde30492c29fb7199c274426d84da09127ebc59319f91dfe3bf86389f9316543714897912e46e27d4c7470f0e19727c9c59926091fbe00d87ee9ea3073c28d4f33839e1452787c1cf0489214600d88509e07068c10f4edf876a14f276cc2e508f52fa65f4859f17dd3b261878d7d1d83368432e4ebb8a8a3fda715c61d242d381e0929234828b151c0a2470186821c026f7cfc9222908e617e823890f3102c43c4885874622126b3c0a925c932362a38c8c8293199c0a44541805e381a01bc0370a81323e2a292ce99130c2c9014b2b80b22cac02e82491acd321e2c292a690670be44194c8384b60cea452c76f0c6d227694886389137180c29f489589ea161428a48938b924bcc31d488f8152024a30fc61f0c2a186c6a6488b8aa615342ab8d3290f30e843c848618a8a154c2a88c8e902f32246438c828b9f00bc2e7449581aa12523e9c607069a1ebe27f802a8f5718448df865a8f4f0d1c71746bb86820f8c1e545fd834608722e7cdef00c513861ff8497098d0cde0669258865f0bf433390468337066c0f942db8b3219743c286e10e6a0abc2f18528828b184c27690ad0c6d006e16d805b00b2051400d8397013e0264197833708563b6219bc14526890cbe02d83a1074642d485342db828a006c19b839705b60cbc1ce83a30b9e17f4270805b00b2357432b91a1213517f602d88931bb1173e1d184e300b641941ce83970b9e026402d800d261e4d4c7c945cf823200c426681590f4d0cbe16d805b00b205146ae801b1ab6173c24086bb1d2e016c02c81451aba0b6c6ad801b0b9e12042718ec9099a0cdc01b8159065e088417e82f92162392a197c059028a016c02e8ecb1ab6357404c82491d9e095c197827b0b9a3b7a2e7c3972342462a16dc397003605149a9805b11160e741d09096828b006c2e7839d07420e8c44a9193072e1ebc2e7801b07460e7444a8397013e026402e8145086244ec124916b04ae17348cc4145866e173c08a801b07460e74018889501760e5c26684d921fa051416d45cf866e006c44a85cf022617f23abc5ef0bd2118a2fec39700b217f420587af0eae0e6c77d45cf8b9e1e823abc0591eca1ebc78246838d06196a2e7c8950b9d1a8e23184788b9f006c35185cf00ba01643ab839b00b23cdc1cd805d00b20924791477185aa0c4a3abcf1904923cca35dc099001a4c3a2e7c6a300361f4c02c919d0b9a3d4402e805f0a7a173c172805900ba09ac10082dd0a361aec12b8f228d7701641cd889b113a3c3a351c8950d46006c1d1839d026643f2351c77100360e8c1ce8337072e027c04c842b0062044405d801d001a133426c814506d20b6e05d87ab0d461aec0c081591fad05160a282db0eae1eae167919685b7224c16d477180360e8c1d0839d072e1dc23d2c03120751dc69a9919289a717dc30282c885b7468404f8099001a10ac216930f25610b3e22680fe80370e5c19b82cf05b61ebc00d805f00ba134c8a1824922dd134e02f805d075644fc124916c8037134c3b8801a89a70cd41cb805f0f5e134c3c8c7ab074e0ea48cf44d381320074006926b04f616341b5401b89a60cd402f80591af2026402d801b026648ac0c784e309ca195c17e821904021e941d5909f22523f6c3c8915c8f4b017c02d90a1225a457c7ee8791822a089c3c8416b82d6195a3b8c39700be224c74086b1875239da269c3970132017c006808f046e48f417e84d30c16224c43c8e7689a70cd402f80591af2195c272922a85b70b3c16d805f072e4d4c87b83a922090b6e16d84d3059e0eac3588337006240ec3b844d3899a134a3b8c05f00b6428216dc6b105b60b3c19b805b00be427c05d811900620e5c031903b0d0a133434f927b089611ec17284788d630b6c19b805f0032052c0a686b10282433a358c33702960b3c1d5815900be404c7ee42db872e027c04c842b059e0cdc08c803105b61dc435d42db899a0b3c19b811900be00640c0814b05b605040a9448189c2195a16dc14b20250b3e02f8059066e0b3c2408efd0d62133402c805f00b63b5405d811301fe1a8c35d82da8d63016402f805b1daa0cdc16784811dfa02ec08980ff0d461aec1cb8f031eaa134c16dc2db0301134e26986b08d73093c78d454182b20202240c4812456016402f805d22123c6a240c4e309010b3e1678481872e007400683690fa50b6e00c814b029a4492167c2cf099a016402f805b1daa35dc6bc8337072e027c00e800d09c63bf408984e1233a0da487d8f471d5200fc430887902b2144c0c084f50d720f6c9288f5307d60202167d0b500b2017c7aa8337059e04cc77e82db09a6017402f80591e36016c76a82d505c20c6440b82ab1e750b6e2258fa8859f112c02c805f00b63b541cb809909020b3c7818f550a820b6c77e45418226134c3d24337872e027c04c85410856225419b87d380be01642fe87d31e8d17f64428f4f07323d922a0c337112a017c02c85410bfa3d1c77e84e30fa73d541d28f588bfb01642fe8efb09c622147a745fd80b20e6c2fe84e31e0917f61cd839921f115068498337112a017c02c93330a823d1c75e8f5900b2017c1d28f5509c204b46bc83972202017c02c91890b9e092479a45418a8212bc0bb8895066e17f432684e900b21f4c4308eba8fa7424c44a8541095e)) (q (ReplayFast.packedGroup 6 0x2a4922456d878a15b2a39c347072151c62778566a8df15246a4546da7e218d2641cfc9284a0c04641546b8842175a649c1b3192544ee0d985d1a276178c2e854698c5a14eaa33c30b06415196185867b2371518e00780ef0f2d51863c2919ca8bf29940d98b06a8bb1874185945ca5ef4bdc66c545d8b2a098c9ea4b678c3618745b3545b90aa1972a2cc30b26924672a2bc20b2881515604d84caa7634ec466e540d89522d1291ac62b0c0e1ebe27e87ae8e4f13fca06444f8e4e113a3e9c62b0fa51dfe308877e8ba317442854b05960a48d43c2486790ce4beaa29c1c503a200aaa28c62d03de13f41c1853ea89f12a4656544d8b2214f2a25c27f0c3a1aaaa24cc5d0829174639f85d0a74b185c9d247cd84ee10942eb47598f9a1d629c8c30b0b2a4e4299cc2632671511e09b816e9bdb01446f6544582fe24c2a21cc8923fa4dfa53ac61b0c3a29d27d4cfa9288313bc2b4543fa5a60a5aa1ec27b041150ee02f823ea87312a465154378a924b3aa1acb57122203ec6635433a45a0e52a18c16f02e250be02580eea85b026c26451c1a38218e2a15c0d1021550a60598194a84f074c28b54258b2a4f4a0eec0e703ba0a9aa11c77b2843013c0b9541f8b2a4672a0ec1f70a7d506e13185c4a8330d9428b541789522b02674cce9095232aaa0ac3ff07b5504e2548ca6a823165413193d2a7a34f44979916ca81f13cca0353ff8c564ffaa06c1ed0a7d502e33786fd06c150262798516a80f0e1c9a954058c5a4ffaa01c589269950062c4851aa7ff0e1c29f477b82de1dec0b953fd8b2a170a9fdc01300520da29fcc049041131d663484a918e94fde0ea851a85b7187416d53f583c24fce13f8617055d1e6e00d879aa7e3184430b861317154fbe27c81c70a314fb61ff93dea7d713c42c985689603155c2a68b00959716cc29c4ac589522b2a561cac315894fa62ca87aaa7cf48f40ba4ac38952128c5615315812e065498a53e58c2e1854594490392420f1c48153e382de05cc0528194a7c3098c190522981be48a40c053df86920f6a9eec611241d4d3e2ca934ea2df45bc1ed53db83120cea9ecc62d03de13cc29d53d78b123fda9ead3390cb94c863b9840f0aae4c829e9d2f514f94f462cc854b0b854f3e29f853b279b10141c653cba33a0c2c99c53478446171269bc3570a25324e308934687bf0d241ef4c85992615442ab8c84992734dc2aa8c92a793098c0d98e26a68f29f48e4876d0bc64d1a9a1c1b30aa24bf49a185e110cd4f1e6da8462a25316442ea4cb58952128c65a4ae781b605e48944ac5958a12945734c3d84fe483a60ec4a9169d2b365668c1f094a30f2566c4a3095230724adc95b095a2b3265dc05306d522962a788a526f132e627c81c70a2932de3158606937f07b427f81ac937b1fb414d49a3937e268c25489bc937f12b42558cb893770fd420085d693430c2c8dc922b0ed613448de9202931b26ec25484ab134126164c28c1f095a26324c2c4a9095626124ddccb7095a26ea4d2c9a5197612b44df49a5895212ac4d247358ea61cd4294495192a2255656284ad12a9254625484ab12a145be2c4916ea443167c9bc922126094df62c4937ca78b12944cf4cd3968a12945a949ab99a6128c25389aa99a7334c25589a8a78719ec31b53c198524efe2528c18a77b164412d85d8a777335c2528ca4a773337c2528caca76f33542528ca2a76b0c2c71353b3a38e41529d8c4a519554eb69d684a5094632829d7cca50952338a9d6cc9f0952334a9d5cad3094a2b029d4c05506d94e9e2cf86190cb54e9613f8763254528fe4fb8a3f01f6231a9d1c5e90bda14e29d0c4ad144d4e7e56084ad12a54e76390870aa73712c432d46ef8dde1daa9ccc1b324cb13b43099264a72f09dc2ee539595f6152458053938c2629ea9c8d33923394e3e3169362a71b06cc931d26323714e2e13f9268a71309dc050535fa6be2aba9c3c4ad19454e1613a8148a707096c2eb538183664dfe13f8294a6fb19842e9537ba69a14f40fa85d6a6f313c42cf8566a6ef07ec2ea53758842174a9b9c40101414dc69b7899f095226aa9b7c4ab095a32829b6c9b5095a32aa9b5cc19095a261a9b4cca7095a26c29b3c26b04794d9612d823ca6b709fc9ad50818a8e42029b1c1ef0a7d4d861359344a6bf167c5535129861644a29aec0a9011d4d6e29082aea6b30fd420085d8a6af0fd41ed535584d617729a9c62b0a714d461a783fd07b54d263aa878aa68b073c11e530f8c221864699526384fe498a972c6250a854b0e456829704fe2c62856d0ad0c714a9e13585d6992b15442a98c94a4d71ba491ac611251d215e00d8856a4570c2c9785217804e0054077520d82ee0c8a8fdc6090cc6195a8f7c441005546fe7058638a34309ac122519d8c3a0c2c32e5199816605c28c5d1fb1c7146261838a7d23ee38e28c3c8ad241a29f28b7c3570692144a44ec613113a3e8a8b6c54b210145ae8fe865ca2bf155c31a515d8b32152c3715143816610c289dd2630c7544a636b91f8a24b15442e25115880216ca452c611114a1d4a884c4f321f544063a8875b0b853c3e1338f0ea1fb18642cc865aa1ef43dc67f50fb8c4a14e287cc205040e091287bc59919ed433e54d830b14dd42d62ca859f19f142c62ca859f15fd42b69a0876ca13f110c30350938602) (q (ReplayFast.packedGroup 6 0x1a9493d800700023862a85c5a707b5541e02991eb01d5540e0228070a9fb144c65c8fa0a9c30be432b54af80a60da2a56c0b324b5529e94c8636a9230a04a47c0db241d50fea1f94d0a7df16dc2e9426d811209b2937c04f00a605b20cec60b0b12067417d81d30a2a0b6416e85fb0c064ac40ee931510a252e28ffc30727a93b3e03a8079093d377603a8079188e1ff20cec5890c16067417e81cf04d6146c28a82450bf6180c2fa91fe9377146c28a84f706d118c61838a8688b704640898ece83d707ac0d6419d8b1253740ce93310c623774a6e8589033a4fdc998863124de182c28d85130bf626eca70864f08b652b4974526fa47a0244a76445b8b120674998863129ba4ab49f793f70a36144c27b82d5035e116c6eec6670baa17745d3c41f0b6d26ee17b866925625382318c589033a080428d445baa0e4eb45548ba729fa0684264419da3d60674029926e833b116c0ce86670b121774271845b29ba067433385890bba51d48f586308fa714cc303469185ee06340ba463182da470c26c89ba88b747ac3189501033a09d413b92450d2219242c492ad0c16080428a86030bea0ce4007800d0fa6116c94b8163097a126a3e9c25b291e05dc9dc93b1240e1ddc37c8329278118c616a86308d23199c2c4860b17d6195a318c2010c61191618388d68c6309dc9228275033a47ac2c4860b0a2a17ec30185f50672003c006805305ce061c0b691c308b7028420f84bd1fb506768f594dd0b12182c0ce85cb08b63774a70864f0c8a026c95f85d728ea1d2c318817502e206bc06c91c3137612bca278ce918ea184434890ad0a9e5442322c589033a172c22d94dd29c2193c3058ddd248a18c416a819525d118c62c485cb29c2193c322860b1bba145430185f50672014c0ba82d52959116e0ce85cb04ee5374922845a8b9716249a684f303de54240ea927488b7080413b827523d61624956860b0a2a17ec30185f50672003c006805305aa116c2e585b7218652bc24c950288b70284a81949329e2542a0ced1eb0b124ab430594911bba0c54a8781af03aa14440e3950706d23f041488023033a09c422d87d3294e26ec9d6445b8b125244a8785111f820674956860b1bba0c5413891eb038e0a443038631275a116c4dd5511a82e2bcaa87c60b0b124d3428a85fb0c0617d427c8339009252ce0f982089bbb0bdc33494b30bba06240548ddca9230804a48550d89820282a48d4dd04ee491413a8589255a182c9a685150bf6180c2fa833900a6524486185cb295e12649d6549185ce4eb4a85864f2921542ea5785d309320fd421555098c5a14faa83c7ef10ae006c931880c839313e40e48514aa0b169c10f52e982ea05c406392e8a95b524c3a594acaa07524ca47550180a603baa7fc28f238553f698d8aa9005552bea5785d3080e16daa69d4d318cd53ee22f922ca9f313e4a774d1788820d6230fc61f1a2d53ce17d817502e20384a79516b860e45ac6e252bb84224aea5efc4bb01e51cbe3978568977f088c19044a389462f7c2528bc08947128c2548bbea9ef169c2bd54f5844638e284fc62b213d53ce03a802aa52b3784a73419d833a4a52a78c64f02e953be2c4851481c7038c02b54eda57e175aa6dcdef22963f0c114910ea89f513c675516f80f2536a4ddc589255a12644dd916e93c70c2c18389e2a9d712a460c54e986062a0aa73c53d28fe377aa43c13f290d37766ee8656a9cb3f0464354dda9ba4a52a71c21105d95386a5992bf0ba938ce02a8512807700ec71954df819a36d2a6ec58909ea3f040ce4ddd9bba05c2a6dc34900554a562c49294a9b302ec07f54d784de09121aac35507b11b5e36b8294a9ab180424f448f8dce1d8c24782eea97f52fc53452af8c3a4abaa69cc0d06062e52a68c3070645067627a85890afe0674a5d54cf87ae321a554c447027e2e9ca0a849e8d231a445544ba78932126c1ed813f03411d369bf874d255d2aa631d86830eda2aa436a8dc5174d52ce2ee94b30ba94c76308931d240d533601982b4a9970844a4654998c5a52c4303535fa9324d7aa64c3071619531e1818c06a98b0d1ca5a54c3986a0c1c5ec54c181a2181aa5fcd5304223032a5ec62f213d52ee10c857ea973145430184f709f20a9ca5bc0e1005552d6144828b005552c614694b0a9670fec21554b1851e00aaa57c3f9085552b62db85d6a9573b742268f58a9532fac95851c18c224702a53c4c9080e0fe42eb46838c221a0a9afcbab061e2cda5f5c31704e12f16183865f1b420bc2348c7ab22560c1c34884a917892fa6599859f16612e9e5d3859f17492aa69af8aa8978b2fa45f546918d222f12602cc050b3e2ffa221c62f08860a3c30354a5a38605caa51cbdb1b8a2b82589c30706162c4aa4bd19d292e1972a50c30705d9527e18188eca93b18c4303549b97360c3c59354998616525e1838b20a92b1b843c240c98192032c3034b678c222d9aa49c09b032952460998174830b0614050548fa38605b2a46cdc5060e462a799c4f50b0e3ccaa45d32d14f952261838f92a18b4a5c05080892189521e223849a9a2f184c68b4a8594da0c3c54249bd836626f2a42c59506161b8aa41c73b20a9520600f9462a8ff18ac29d450f8a1e0a5255acab5094a2ac2a3ec4ef200151ee3088617172551e62a3855115fd51de2528acea8eb) (ReplayFast.packedGroup 6 0x4c4409e80770972094479744b980f201dc25c82511e5912e628e825124861c2438f86a5089a01dc03a8ee5017e12449368793061e12e209ec51d00f201dc03a8f3d1dce3c9c3578ed1027a3d02357c0791e7a01cc7528023001e1abc238836d09b2221479c87dd87d6213a357c079013a09c403a8c46827b02fc226849124860f3c38286af042604f21c0c07711660e0441c81ef1ada212c1838b711e4d0e06459851d0942208403b8d6d10960c2c793838110021f740d782471c4d1f761c080771e4e01cc78687df047620e40fd87dc870301e479e834500ee3c9c0398ea510420a4c16e93110f663b4407d83810e0a1b041278f1703ee07ec7868def007206640db4d6d85a209023eec7dd16e3093c78b47dd80ea0ba412a8ee28f2701dc03a8ee51d9a3cbc9218b7102791ae67508f0904523c92250cd6d0d721e4c767889100ea3bac03b8f2b094220e43ee8f3585d23cea3c9c5f70c0214fc91d87928fbb20e418b81390f521f423c9c0751dd601dc7958f3b05d220e235cc0771e5601cc17182e50d7207ec0fb87dd1e6a08ec78882230f251ae603b86b91e551f7600f82d705ca36d476a82df00ee3cac04b807303f607dc79a823b1e22088c3ea80fb0fba119caee81951df935b601095db05c60b5c0f98d6d1e35577600f800f022603bc75e4d6d84aa35b2aedc0731d5201e47a995651e8e0fac43655658046003c1b74f578046003c210836f078512864598d79013a01e403a8899188e01d477580791eae55942588891111a10fc2504f5b9eb6148478d55d98052009c148550583de09ac2c5820905aa010c122823b0c9e17742ea80af2a0a004c0384ff78b163fdaaebc97709562f3aaeac141093d574e5e684a712ed57463218be292f312a42568978ab9f01dc03c8e44811f090c053808eab9b0be40e5823c8df7154c37d545b860e516ca6855cb8c3603ec18583210e4a1bd2ae4c3072a5a5342a3ccd8528f23a2aae3c6091a0956ce1d083a72b654d8e2f685e9070e4d8aae2c64b0ca21772ad9d5b31d0151e61d08e80a4a751e457b854b15f107a60cb81e88dfb185c929937e8cdf178c14a443d81520fd4216435f849238d2005c3430cde002c37e843d094a0d7aae1c3671cf557062568900ab7f0d241b755b39cf60154ad955bd84ae092473055bb86ce39daadcc0b1048956de3058366ab6b185ca53476980921da2ad9c60b0ed156c61b38d72ab5f192c32883f923bd56b663b855118f956ae30586092b492f9e329864b17cd56a62a5892cab4f0364329860d0f2e3f92ad2ccf31a0a151467d55a389523292ad0d43919c15676305959d2b3f152c2a88cecab3b182cacdccf10a8e33e2261c5ef013a3b3c26155998c5a0b22179c28104220bcaacbc5872b2b13ec2bd5365860646d4190820b26c9564e2c681d9269956463198482ab1f073cac6c58d0a29562e2c485d2ab13082403782e682d7182c0b5858d2489561e32a8170ab0b190c32b444f8c36113c32f5229817648a2ac1c61127655606187828705d955fe2ca8568aafb101c2d954f789f653daabdc0c70196126a41fc545107d55e62d39270aaef194c0b755758c561c9c394802a974b316c5d2830f16614cde01a834107d64cdc0335573844e0fac513557187ee0e4a52fd1b50606297aab7c35d0a111c96370872505621794228500590aa3e7a0a7c14f1ef93ff67fe8f72829f40440a790049ffb3ff40a79006a5e74bcc2e447df913e1f9c0d988008d8f1f2c3ef82271f551a5e363869680cb00cc032556d817e03faab5c0bf027555a617b8170aacf06a410c55659eae12447a95051a0a211348245563890a051a3d3c0b508590ebe1d787a6aac30d141bd53df87ea4f7a7f6c3c509310dae008836a9d6f0a1c177445b9fda116c75b436b804e0daaaafc029004e0a441a6555d85fa161c8fd40cd819a0422aadc04501dd55660558194869f0ff41a78394a7db0d5c24f849b27da145aa9cc5852a711aee2e186bb28e1368e2c58da2aaaf0314085555584aa0acaaa9c1af24c5554602a81deaa9f08042eb541586164702394c4fd071214fa1abc6010936127c1ab9414896b12d409d86af0e5155362cc854b265d1bee207835d0b861bec284554b87ca171aaa4c595276651c41f185c2aa8f07bcaa2c62d2a8713ec29d5359a6b216a42bc551787ae1262927c2750cd2500c2ee85d50a2a0fec27a85b6991f3e4c9278c8e8e8f13bc39f87472a2e142aaa0c2f504de19a419d5101a202159aa9fc05522dd1d3630e874ca3eb18748fa9202aa7b0d141bc41aba44e08640d58578aa7715d42d94fed8232045c7f6553989ea15eaa96d52d0de554d630b9535271554de30a9210860b0c1419053dd85024f72a9ac1af041154ce0f38528aa6315d41ed552f86021dfaa96c6e72a4954ae319847c8f7f12a43df552989561f0aa93c27f291d549614082eeaa47027c2b785b0aa4304dc6be551f873a464aa8ec87510bb12a442e52f3a5e618da985c11306453c1608a81131e094936019930b2499546e225847c8ce319c40335519850e0c0c1575517a88206bc105823caa2b162c334826f0ba9544e02f805d00b618b4a848603059154460d4821e9e1f0bd4787550f82265362a7bc58329ed077617d81dca44719ac91153298b1a3d420e4c58d039149ee1d3803500c9386608b93290742))))) (q (q (q (ReplayFast.packedGroup 6 0xe0416e806f00c2025c039807503a60a9444f85450a9222c442c8f57032a05b47d687d08d5f0e0410682df114d08361c082df0a3a0e04037807300ee20e41668821041a14f43c782410fce1abc42583030f3222ac10887931f851e6603c8077263d1e4e017807900ee455494091528f1f01cc03b81cb07db07ec11d42158bf2180c29c420d80de0e04166882110721474149807900e601dc1068221103e0be40e5883310960c4c11d8243113e0c0c1358587116222ac43685530f261e3c10a83ec8f27227c0398fb52aca141c7e7478f805e019c34386c1036e446c940911c841b208441c809700ee09043f386af10960c0c3c788b104f6098c106914a8f1f164403b94f7115622cc10895811b42467238fc02f0abe019c363c72d0d1d1ae61088a5e897301cc03b90ae870301bc1c0888088d739cc2be4381803e0b5c1728db508d60b8c04b800f062612e4074818f1fca01d41c08251200512e600f82e500e6003c03a84b88ce3432429190bc88d70b94039801f001e01d423584b9897203bc0b644b985c612e2263c281287d12e6011800f012e065491f847106d2214c250c3a30f2111ae1718097031e3f94007801f01d201e4039807508d6053c6cc87a305c62114039802102f23dbc01782d72502147429181f3200d11ae007801f01d20b8c3de801f05ae36d4189838105d211aa1c0c0771f5640241c08fea88d701cc7d6900d1fde0e0608b878e82a71484291945b022e422209ec07900e601dc03a9131217a3eec89b9071226a44340cc802f017e0e8c1a2867080df1284037813d02a60904279958f012e09ec100940282a704f403795cf00e601dc01081f3040e054c12086af04020e0425c84c70d72089c3ea87d708d61f6235ccf110a463c1a263cf2b0a463c521c0c6af00ee20d440d884711421f8410883031e4d054e037858d027a081cae780731e1e09ac18983810d8e211a0a7c153029d12e675485231d3d04f6357813c84271ae41098e9d04463a8a109c225044e3c2a09ec06f2b9e01dc120813d09722084455884b10720c0c1098f2688d711ac18185231e2d12e6037813d0482008438f84c703e6211c413846b0a4612e478b471f80de04f4ae7809d098e16dc1c086c70cc216242ea438180de573c04e85b7004207cc1c08f5a8d8f02742db88a31152206c450859506163d12263d5cf013a44240bd85890b6511ae03b80751e563cd477543818a460e020bdc4f30c4a14fc0fb934c827b05ec363846b098e0c1c09e820500e601dca6d413d827a1f6a263c825098e04f43f444c78606573c457807300ee08448da8fc322961ba411491f3221e4dfc0e9880288d704f436387d7098e162441b8263100e4c4404b8073001e01dc172820500e211ac3cc883101f641ac83c82271f211b1e12088270482573c424880b027a1f6410888410d8e0c3c426471183fe14fa363c07900e601dc7e183ed87da4552263c097001e0b941028071077e146a0bdcd6d098e208209ec07300ee1f22037c13d00de05ec41082070d5e0904263c84b0d8e01cc03b8205098d1b1e18188388d5f090418944c78476536c3f3448d8bf2226a0bdc2e505be05ec00f820705c61234aad800f012e01c4039807502da55640a486550f2d123603b820700e6081411d82e303fe003c04b807108d6063c7f2800f003e03a46da848d0f761f2c3db87b50f1e1f1c0d980fb1fcd123603980751f56093c7fe417b812e01cc00f800f00ee01d409a807105c6081c10282df08e20f041df823b2ab2556c0b68fe50d5e123426388691082219440887c10f3e1fc42e0817b208d1abe039807502da01e480f903d0a0e1b1c7bf44c780e64be4246c07300ee40848178f812ae640fa037c2d7113e01bc4588545114e18b40f7848c80df04f444f88b300f201dc357858329ee15f445385910a92186442c806f0f66131c4258711113205fca2d88388e23081c0a444c784ea19a426346af827a22cc45586af0e2220e418382cd1072081403980770e3e09ac11d471f80ee1f9c3ef8211221d1c4618e83168d5f0b4442544c78782177225cc07700ea3c541748ee2827b04f4250c2d7110104f609e84a10702148c454881b00ee0c6c12088470616093c7934381804207cc03b80751e2a3b8c18d8f1704820ba44138807061620f209ec13d070218b418d448d813a3c021c0c6af098e0e0407a813d094212e4300846306360b5c03c8075112222342268f5f091a3bc225cc53f097204f2357c13d00f201d424f85f70c0214fc25cc1ef06350e0628e84a100f201cc011800f09721c7c74b8ed7098e12141c0834507360fac388837a898f128404e8023001e131c26586af08ca13641b6888510b11c7e09e845d013a01e400f8075021e132c16194d52a1112e625c9249027912e628e84a100f2008c00780751d8e3b6c76b8491068a12e41e58713248e0dec1cb839b06da3b4a25cc0791dae01cc74b8023001e0fac1c0c36f1da504f6250807707020b5c988813d0e3e12e41288ecc8e3f0b5c988813d013a09c403c80750e3e1e4c623807700f23cb40398ea10046003c238836d09b21f74794479380f201cc011800f00ea0ba474c8eed0f2611c41b684d91dd21f7644287dc8f2701d403c809d188d1c7e04e827100f201d46238023001e11c41b684d9110a20a2357c09d098e119c26544b985ae) (ReplayFast.packedGroup 6 0x3dac2268e15058f479ca9e42c3804a21a42d881f31b1a362c06882c705863de4a8888588b63001c28e84011efe101c7c184051efa21a405c8025043e3dd41288f79063639f415492771ed5001e4348019003e0094050821f1eea091c7bb85b1000e211a2d8c2770b6114b629687d290d33dcc432c2491eee09549198f7890bf07ec7b9485984a23dd2429c033109f07d47b8484d802a01c2425c3991cd908b61168f74908313ec2ba853a8e070ae47bc46c988c211fa1cac11703fe3a52162c1fb1eed069e202839480cb094c7c382471eee001c032410f874601740378345034e14746c381f303363dd40128f71048e00cc7bb80670d0a48bc1bc844b021e3dac226806523ba3e0a0d3d2810066211a0c1c1ff1ee6081c1248f76800f026c04b80071d2a21040c140078a6a3df47c280330746019c34280070307091c7bb400781623dbc05a8f8101361a7c91780330a3a36346c581a71efa0e8415a928300ce112c003868b0d7a09441298f791f0e14b429982c51ed6045c22680fd1f060aa418c84c9063a13340c142c58586043c160c0cf2981069e29a82531f0d0406364806680cb02b474a80b11ede093c7b981170066026c6c68d8b00ca3df40d381f30552018c34282510d3e3de408082c1058a112ca19406581623dbc0568e95022e02d47c0809b07423864226806508963e0c347871d04a63e1c72385b90e0613220d3c24f1ee606940d38029013636346c5845f0729212691782b91bca361c7be851d06fe0e8c7c2484783ee3dc2420c059015a028241ec34d25b920de15e8f6a88bb11740664835873e3e12416c0ab25da3a544169238905320a41bd48318b821062416c3a107323a546e88f7a90534e742ad4827a7be3dea412c12529bd208603785bb0b7a3e042628f76903f1374231481b85fa02240ba48118b1609acae6480b985a0c1c5e84807974a30041818b8a90072e14629830317f120064008b2f061e2e8a400c30b060e2c623e2cba506161f1222fc45f08aa181a3fac7f513ca27e41878a1e8feb278c4fb830314191fc60c8949f11ed06460c888e28fd74d7ca6947e9a3722e123f1cdc9044e363a3f0c7e1044e088c7c847e19f1a089483547dd9186251406d89d88fb74be481f4417882e412c1f58f80882f0fc41f18f7e8147028c20b46c5822e040210dc21b0d891f667498e810a4a38d23ebc05506dd1e4602787558c1656fa20bc3e3082d1cde30580130fc51cc639885210a463a0a398ce370a3e3892322d479073e0eac6bb447b8c4a114e2d395428323191446c41678c121984320858302ce195a0bec3a30e3d059e3c8840b095e160c33084d902ce064422982d705c60b9416f847b08ba11643eb87d90eaa1cc40be8911185a05fc39b4731921e30ac56a8b550616322413f91f50f061e2c36a86f914a20c8a0bec17d11de30bc398854918211cc6593861d0fb6135c88290e50e62149496847db862a526c81c8113211d05f639b817f02fa237446588b728860bf40d988c28e6f135c3988737237a1be4644832916b2096c30c92b70ba91d566408b61186e33f467a891b19d605fc2a484d720ca439439b82ab0ea91f6644a81cf29b91f5e2d384fb25c9189e183830b162d114e33086270b064ddc3c884d90c82169c3eb84531db11f5e30492190fab0b5c0f9419189b202cc099819082cf0b5c0b3442b815e540a0b3c5830cc2189c0968641054603b40b3879109b211ec22983f90c121f540098011052210ac30347d58b061984313812d0c820a8c07681670f2213641fc860901de0324215cc470ae2485421546278f22136431347d1861653223e5cb6117b60c0c61b47c997ba2da41818c3a8f8f05e4a2c46278c4e49023c8c7910b0619842e985a90bba214442993888f8b0c1c58d479190a2160c33087910f8e477c3308583272d1e4633085830ba6169c96b87910f8a22143da9193073a3d923dac3a107323d3a3c8c7b510a2160c33085d30b5217743e28f590f224e243e3c00f0046573c1b647c58b06198410385dc8f6b160c33085dd040e160c33085dd0f6a3d541d28f47040222541b347c19f820d9a3dac79106ce19842c185dd0f67080444a46af895a3292072d403296501be03786af0f660bec072879680df01e403a87b501b21e7c98c882d0fea01bca9b88708f6b1ed43e088770952217a3e0c6af030e1eca3dac07300ea1ed23dec26314bd1abe35780168f7746e48fb91b48f6f074ca01401780e601d400b87b582da1ece3f587c48f4701cc03b8e868703003c01083808d5f1abc3cfc873094a217a357c0970d5e01d403c8d6909391abe3fe84dd0d5d1e4e8028c888d5f007c04b819505ee518c1658240802f005c0398023003e003c01080eb29e603ba338c01700e6008c007802129e50e0613581de80df01bc440420d8c8602746ee406f8702083403780970ce2003c171809d00460e34237819500e601d40b6801f235d19c61c0809d004601bc1c6820d00f201d498c89aa87030b8c16f8477041a025c039801f001e01d40ca80ef02da4dbc3e24313844e089480d420d80de0274011888108ce11c41c6415384d6175209ec5871cdd01be1c082cd070201bc16f883880df0e04120806f05be212a037c20d004207cc1c0931100de01d418e83130d5e0b7c41083030c4219c416e87b30f2604f40a988b28f27)) (q (ReplayFast.packedGroup 6 0x6cc75d4d539aa635242cf8d4e9aa716542cc8d449a6335346aa85931aa533ae278859f0a513266a8683d5014113fe27d84ff043d323610f823a990f11f4210847e988f16d42bc48998eb2170a3f0c8990fc23e3a5eec0b103292e96aec922c96e3014c8f580ee84a316141284b29861e282a58bc2870ec527e633e86d88cdf06cc39d86d50cde142a4f1c4eb0bbe1e542bd490f860e481c3bf877709a2243a079c30701e61dfa487c6f929a103ce25784d101e604dcae448e5a65a481a2b6c5e30ad9236613c8669030522be63e835d195122a62038e4710b216da453c0db130d228e33081528a1f0a0428748a180be531244fcf4b07ce3d2244dc7fb21290db6029921706d9226603d87e120d208a483c4891a45a0e32446c013004a03aa215c0e701c21eba093c4710c4a198c2158043024e01140388467013602b40ff82df01da485caad93cf071a031c27d853d2b0e177496c43eb87e20fac8be488b935e244c06d8ad89103029404948778b2a5102439cbb302fe2e5a438c303061e305a116cdf5045921b60b8804b02dd21a693e953c90cb08449f546eb819647ba2b4c5690dd60bb20ecd29f03b21462430c04b26b9217e916839090b3199c3f848538c1a52d41388606909f2c4c594484988024af2423c5830b0e09ea032c0651116211c2aa854f1a61211e4458d3d0a0a222ca3748378aa21b8a41ac12b085520c62c58ffa905b4a7c28b48278b1607348d048218606205e0bc95b48fe3190496447d3a9fa32e494f8fa127ed1de69bf91fd23391d3e334858b04de177239ac2f9296a0a9a38ac4f328311c2e0bc91ce8e070bf40b746b589fa0e2429c46b3870e4caa34ac9b301b62b7233bc9a901b62b4a2d8c07900ba4dca087c10f1f9a3ee41118fc68aef4de4278873485d304dc174849f078a48822b9c2f90516038495c45718c1a53822b7c5930a9a170a28cc58d0a3114de2c89538851f0a3ca2785f7275a2f3c903876d0dce0f2a297c30f050e03ec98e43cb9afa0c3c09b92ab0efd0e56108958086ff481c185877723821be42c882c7a7060c82162c2dd08f90b0e2c39597047a16447c4428f8c5a2d5212cc58d039e4d320d1c2f7254106460c887f106160c3c472418385ee0cea040c3e7092204ec35a86b30e2a1a541e580050101043e087914f044e4462087c229044a444a068c5cd04f502de048801526ad019640b8c8d10c23262003c5af0b6a10042bf400190ca3dcc0fd8007055221947b982591ed6060c74a80d11ede045c0008f77016e0934123828f1f0e3dd47be8f851b0e043c28e85331efe40542bb8826800f21947b982591ed6060c74a80d11ede045c000800700ca3ddc123828f1eea3df47c281a3074601a416186850ef23db2032c8651ee609647b58001058a3dd4032884e858b21947b982591ed6060c74a80d11ede045c000800703460b0c7b688530e9d0b0e0a0881b0431034600080b11eee092c7bc82471eea09347c382491ee609647b581831d2a0a3c7be82c30d0a2124225844d01a23e0a161c00101623ddc1478f7d04923dcc4168846851f092c7bc82471eea09347c382491ee60ae46f2425984b2217c12a92491ef109667bb8259000e049415e8db484cb0d1c1c64101806a0e9c03340018202000412cc2491ee500060008f8100ba3e14080806f01420fec12c400180ba040412d81831d2a3e1403783ab014209941478f7d049a3e1c1628407080207cc7c18f7f055220dc22682c32a7a0004900868f045909967c2810104ca3df429a825884cb14740c18e95075604042e0824d1f0e101c20085ad1f063dfc942870b248e480433b871b0d1e20c49028069099a3dbc0888195063a091c1328f75044217f2080c1011eed08b61d08066820304047c241e9a38a019a080c85f020201bc29085231f0e50ec7be410183063a54116805f1efa0e8c02e8f73058e0aa41008f7103d200cc08042c7845a298402e8f7304aa3de2116c85f045a095c7c3422d80de060c74a80a1080a10047be8f7f250200cc7b881f51ee6093c116428f851e3dda162c1a3048e3dd2147c40504b309347c3425189ea14620fcc1210211040e2c3824481ff02d492d40d1880e4c3205cc3ff092e0f62051c52f0a6e181a003c0251b1a362c43482511f0e09640f980071ed6033c068852c800f007c00c800704a23e1c012886904b207cc2d680a11f0a14740518f7d017207e408181ff1d2a0e8c07f80fb022e0dfc7b7920103ee1a3c4168f7081ff0b3c07f8f830896132426e84d903f602da081ce1501fa040c7c1844b099213741ca8f6e83f3007c00c800704a23e1c012886904b207cc2d680a11f0a14740518f7d004e004435386a524021a2c147839f06f600141a2833f00ce3dfc7bd8e950ade0dbc0fc934c851f3e0497680af1ede3a5408b83a300d1096643481fb1eee092c38140a3800e21a46c68d8b01463dfc12c82511f0d0966013802525ce14d42b8828f058d09461628868814721a40518703051e001c43480271b1a362c12c82511f0e3dd429a8573058f52f40d340a3878a001c43480270022007c01292e71f0e321c7c2824d1eee208426281f503fa3e047b88e95075600cc051836f1ef5001e43480071f0e0b1612682c485870b1c081400790d202e4012800707f6101420384011f023df47c18f7f0b6207cc15488350586) (q (ReplayFast.packedGroup 6 0x19ec765880f0036026482c811b032a48fc01884cd0f7e41ca365c79b10f519ee3f78377101e006c04c805f00b619ec406819520c2092482d820120ae065c42b91bb23721b2a42bce0b108520363f7867b0f36210c1bb885108ca221c402c615049246fa33dc84306ee21443cd817f10ea119412a8249110e19ec8dd47ef86ee210c30986390eee1be412a90848f7f019c347871d0832152c75143779106214207cc85101f2119443a84ab10a203e423287bf10e903e63e1880f0f42214404c880f031e217443a847110861e6c02f805d00b605e443d887f10de03e482c90610a46419207cc79b10f6184c4078019001a03ac04c818f0036017c02e805901f603e440982cd0fe64cd48568eb3200e40441bb924c8f37017c02e88050a7a164484a885705ae0b7c3f7801b101a210c407879b10b6294613f861d061646743c1878528b21b543708a5105614256402888390ba21d4238887e904705e4978480580ba017c29e85911086220c18095131046505418388049047208c421488380ba017c29e85912382220a842c249064141e607d908e89af05fc26b507583a62252838c3e51f492efe1818bbf236941ae17e823ca0d3184c2c98e18907716349b2479d85fa16348fd478d8f3a12b43c6480f907654723dcc7b9095a203a41dc47310a1208e41183031075412e33390478b1615c281fc5930b85408e27685450a1140861058810a03f014ca10501b8c2a185c40a47b58f6a3d94a8f919e9eb334c48c24879aace15fa3dac8790f6a3d6280bc4a9175d405607d874ca013164c7e3cfc70b8515968c2917f0aca455a802c23b01e6040c7814de58ca2192c2e94c959bca11e2642cf030479124e604855317710ffe6428d39192a353a1aac49307fe0d525b4c61516d131761f3841518ba020a801c58b02913ff61c182149f2f4194847831f2109111e3218607088b111c222489b830e1c0a222c44500551fee3fd889b1f2e0fc48514fef895a32a27f5c6130b263f041238e189fcf109c2ec4fe5a9563d9a281c5870a06085c2bd4fcf80ce3c1c01880009f9b1004a9840d7888e035a4c3c0330d110f261e4898713013f1e1f185669f8345b494893ea9f570f547d54fbba34645227dcc4ad19593ed622380ea86270c4c0004fb19a9a35542a28d409f5b296c532854514a93eae25e849c9aa700c408c80629a63354c69841db8b1a076c0e48fa09f234d247c94f8f8bf2180c29d4f8d835e37127c4c54909da55ba0f5c2170a0607aa7c3c21703593db613581cf112a0bf43278655039e3d441b881c91ed91b9618186e51ef53e163e88bba898f0c1c62a40f3898e03cc17e89aa9f0754b41914f79839e09aca0081c9112a0dc47b6d289191931561918c5514f9076e0ed85129ed7246c4db80db15c13d5e105959683b74a7c0ed851a898f11a426343c9930e0f22752c1c3039a00aa4c3cf7913260c3c4b046778cee2432263c0f305fa0be423389871eae131c4a989b5116e574c30886390eda1b544568f6d1e96122433b44c79eae261c23382f901e60bf426388cb02f22b7c7528a88898f3dac0bc80db098e574a7b5cf8317823dac7b6813912193e0e48c93dd11d13d5e0798f57094e337a66ec4a719b93dfe19186f30dea1b543b7929c9eef05e494c4f5785fa03cc535d3c51351261e23382f5186e0bd417c82fd130e23bc54f8b9b1eae30d2079c2fd1eee03cc23482f908ca2f7c93084bb24ae0bd421f86530c920b9c31792b5204629ac30384fb26a12f0648c89b501b62b7a535c0f305fa49745ef49a5861625e61838a6a92ab53a454c40f3934a3dfc07982f505fa2612079c0f305fa0be44a840f385fa255425580f292ab10fc4aa849b095e3d2c17e897917813e065eb854b17a503ce25480f312e9255617e8f7713460bf417c82f5026e2694aeb8985121e3db44aa4f7f9eee0bf44d149a585fa26927bed139049e455a7bdc3031d6d3de6183830312dd3dde23382fd26e13dd68de93049ee7405c78290649ee32bcc25589569edf18642cf945a9edb49ac7a04f6b92ee036c4744f5b83fe0b227abc611292105360a694d09e970c1c3bf480382822f7a400c80110053d0618395249e7b17e42ff86052a213cd6244912a9e5f0c3c9014b698c2e18445b44f2d96ce188c5ca4ceb8c3233aa794c17f1d493c9630d939a8f6b0e7c3da4f1785ee4f6a78ac589249d3c3e2c1935895530094554426d85ee09b2786c3ab2471217e2f6885e8d6b18ac35a40d1816a0342785c6412ab93c26ace95aa9b4709bc6d14f07805e019a394c62b0e513c06200953a9de34cf4a914eed80ba1c3230fc6330c3d3b4e2c58ed29dd70f0441a4ee78c825742772c5851f61365e2c195788be719042f985fb1b2e16ba771c2fb29713b6e2c194ba9db316aca854aa980222aa230fc6110c3d3b4e17a94d69d9b16349b0423f847e15e2763c41d0b1216ac1c2937a90bf17d430185fb10bd3aee1a392369d4b534462a92069d4709842cd85c49d4316449ec4e9d86063a1a74cc6e1055d1eb630587ac9d2f0bf47fb4e9589e655f429c4e87850e4c9a42ac61b060e375c42a865e9ce711d40844e19a5ea18da70ac0d9288d362e1cc8d8a9beb4ba41224def8b32186444c4de5830e13a26eec60b20e9172e2e593309b4354646ccc24f236936360e3882c9b1713b42a485269ad3) (ReplayFast.packedGroup 6 0x11427fdcdc525a6375a7dfccf105a230b467a8bd11f7b0c1c7914fa1897a126491183d107aa4d5a06bc13f01ad3e1607a95989eaf0c1c8e04f23a40e1ddc37c91c11e4316f41904f1f8f5e002278ec1ef28093c6e25886829e3346749de94669de3445468b4cb78dd632da771c44110853ace08992289d5b06bc3bc4ea79c5631fa3a5c2750e96175a752c5a7256539ae37381511d6d38ae5d7871a9b9b07842c8947e975f31d46e68baf167a32045d882e1061e0a1c266814b1c56481c98e84af0eda488c3738c8708960b6447d8c69156603dc73595249d470f1492b4e9f87ae15e2735c4a50969382e105858b05fa4d9a6e6cbb1167a32046088d8da3721db43bb86e70df2560464cc2471bad31ae2d19414982708447d44c0f9eae38e25d9c66b031a060a5d7cc7f1762320459e8c7d2b5a16749974b43849e4fca59dc783259510f621e81749657187418782870c721db43b586e70dba0bb412782ae90e316b405047d18fa221c45914b0d806640ea438c7d110e22e5a55bc5ad258a0ff493847d19f0a0c0c3e88b42835306a410e49e789562ada4ccc4ad16752656108928c91b3236425684ab18d523664cc84a91329228e4b984ad175d227e13480a09123026c0c74889845a1602006c00d1d5a0f8c1f88eaa910f12549114883a38655a243fd017176521f660784a9182521ee55b84a9156102b6056807090eb537c9f1486fabb22242435d2651575217613980a0888f029c04940098012111a222c0090889216e0048ea483b700240ed423f801208fa42bc0091931214e0049388905b0024416473580121cd20ecc00903b11bae00486ea90a3002494d47af80121eba421c009246910ae004842a907b0024429482f80122362415c0091cd51b4600486d0902b002441e4813801254fa07fc00901fd203e0049498901b002494f4809801256ba402c0092ae91ffe00494ac8fa700243e94185801206123fbc0092a191fce0048ee28fdf00248b747e5801253ca3e7c00929691f0e00494b08f7f002486247b98012514a3d8c0091f411c36004870c8e33002438c47a180124a5a1eec00907b91e6e00491dc84f3002413c478d8012477a050c0090141106e004841a80570024015471b932e12b463446ff85c211fa365c17901b6418a2cdc66f0eb514de8288ff8892f0aec086448f85ae279a20ac2d716190f662c588a286ef465c8c7849121990d86053827a858300242229517005508b60048dcc83e3082c29b41bd8b0e195a084c0091b1903e600480e7296d03a63339374813307c4a344081a642457a02cc0c5021100661608108801b227c7534009801a0b8c004400d80120034407801900b20b6407740598012020417b805904ce026400693e7001202040c6951c81030204a94887508ca2142046c55122750206407878d011a0024168901b01021ee43e195270fe502360068019101e0204074809900b20024133808d0f621f943e787ff01b6000403e886a80b3020402c409f8cd20dc2040c2d9001101663f9805900120b44409405d8cd6063418d818280b321fc02e80592a69017e140848e80b7045c0898d58803b04dc7bd401b8b26506a004c009101e1e82004c8512a3a11943cd8081110e00241bb801b0eda1b5402f805b0226007416681e71029007600e87f68103016c02f811306ee03ec04095371055020640982cd0fe5017e421837700122014428951d08ca21ba00ec8ad105d006e31c91bb0c26221a004c05b06ee18cc407801b1086026402f805d00b2007443a819502fe437477a8115200e0204870800921b600d419f951b045900264078099032a017402c8ef500be43741bb863300360064a8090e508fa1d14149844b21a600cc78682b5045a1a1c2a380090d8206f2040c80f0132065402e80591dea017c86e887506ee21443cd801b0776439486d8035067e020434386ff10f6151c25483608103203c04c819500ba21441dd90db21ca01649398ef4803b016c1bb88510f36203c02f805d08ca007491f84d90842020408b90dd0f7e438a040c05f00ba016478d8f231e421134443854b1111007602d885108ca017c02e80590102045c78d86cb00b2017402d8081022e203c00c81131d6a003407788091e3e4ccc0bb80f9099a2cac04f8099003a3c8426d8657082a3c741ed83d90b0e125c7fd441580ba017c02c8f1b0036166c20a871b248e54f407d82cd102519ee2a590688b37026402e8059003a00341f183e71e324b7c74f408180b603e426683770f36203c00d88431656017400c80810f7e1fbc08a867b21c2401c8718df310121d1426d865721a600cc03386850d1e48bc38e8419101a166c86f480d813e026402e801d1de20f6c87388470b7e43622cdd5610c26152c130859b1c3119ee266814b013e017400e84dd228e409c0af816921823efc05f802f1e0e1a2434283e70d5a19ec8a247ef80ba016477a84dd1e411efe02d885108ca1b2e226886e8103052c04f805f00ba016400e913f1e36437408a84dd204a45040af8169217e3ef405f8f0701021a1489e86ad0cf70f64242813a80b7017402d80590cf63b2c00d88430f7e203c00c885102fe21d408c8fe90e8a419c01980670d1e1c741bb86cb0fde41cc20c854b20ed1fbe02e805b084241dc2a5887c8f7f0ddc42186cb0c2618e43ba867f0ee619f402e805b00b2)))) (q (q (ReplayFast.packedGroup 6 0x2ff42a78bb6902753fc164448785fa3772221ca210a9e28d2028c0912b0d0136026805102e909de279932b068e4f3a082c2b90411017e09b82f28033041402f844310f2204c0888277112a074c56e8ae10a962b6402f889503aa3b9427a86410c1601bc31681ef27b24cac2c8834723821f0c18080192b3109de43c810500be121c2a58557059a2b6413b8ab2890f21e40828486902721e402f8813112a074c16a88ca902704144098a930a960b544894a9385aa245a43cc10500be21e42a58a93112a06bc6718cfd11ca3e02671c05f1d8e2a4e43c854b020a2a4c67e8f810a963ef4851456b84220bcc85c856a95272a4c0888443020a017c319827708fd2a4e43c85570a96110c02f8f1b1526244c6718c78952716145498ee49e3721e42a5901b19fa33dc2ca84431e35338e65284a919c53c6e2a589130aae31e46648f1b19c711cc671501b8aae041402f827705aa23ea7dfd1c1277109de0f7827690f3041402f8879112a06bc68388e517ad3b1e772858508862a4e31681ef156e4a2c9954879820a204c6838cff216a47041688c33060e2f5a409c10500be18b40f793d915264caa317c66b239917ce2228498890f0b3456e4443890e155c2a5862f00be0414221846518f1121e317805f0be604142218cf90c2618e43b6876b0ea246f46838cff26f24e9c1e2848724ae336a317c10500be110c317854b275d18be0828ce68be718bc305806f0c8213d42c288951dca3efcac78cb91fda204c1a58878888718bc30584f303de4f6499587290be60e2c2218ec70b0a16ca7f6c1d5038e00aa763c06f269a32e40ea802a857f12bc7f6427789e618b4995853b070a16ca00cc2bf0031041602f8589203604140a48277084203a403787d31d8e119423982d104b620ac85ec61f004e199c9f78407217a13a45548177217f46fc9e050bd831e13a2763c2771d8e0282842c2fb25612e9e19984e88d5f2ac42e5c4ad129d0416319805f033a406c3338f7900be537402f85892036199c082958b0c6606742e592ad0b6e100485e467f8e36153c357410580be406c2e58ba703aa19fc168860b00de18bc8428105101a4cfc5f58ed9856e0ce25d3c05f2036172c3338589112a3b641b88ba70ba93b6602f85890a2a406c319819d0b96225495686671db2562c9f790c3217b101c24c90bc9db309dc80d806f1db142f638d854f277542162c4841f255a136495a838f23a24a9280dc63305aa11f402f901b0b1201bc3e9802726e23efc83bcaa927593efe305864109ea110a734d2891cd116a62d492bc9cd34a1c05394ec95eb162499f8e690a291f363348301065644a48e041a78b160bf4a544095a40e1ddc37c876d0dce0c1c47294f51bad017e8428af519ea3efc83b82d100be01bc676809519de160c0a480e904ee20aa04ac59f10164702049cf9d0d3a024c04a83c30f9a00540d350afa70e26b257ac05f0a8e421483b8465215e33f42a38cc915ea2f4a857c05f0a8e428e1688c2ea12b1abc4d75085a10a42542a78c76a12b017c8428cec982b31342a78c14a10b155402f854718f141de83b8ce120ee017c2a38ce2a0ef50e402f85472b4541ce008923ca0cf153c69a4f1790da48f4ab441ab835615f213cc6690b2216ac8e0827901420c0478b506380de028282bc5830b4e174a801c41d084a028276cc41f0141205607c817481331ebc04c802a80bf0b4440a82cd20ae017c40a80f598221554616405fa0063b648318fbf01ea2054903876d0c5a07bc29e8611071651fc275872908a6419c180877f07b6495c83485551762017c639506997a2017c66a506783de3e3c29e84612b31418e7df80f503de14f41c587290c5a114c1ed90629db33efc80180f5102a07bc39485911db24704183880b0aaa2ec276cced920c7495c9dc5059a40e1ddc37c832309a313443bf501b85aa5642801c2d5102a564278ec05527f120567df80f50c5a07bc1c393631e3a4164393848d0bf63efc03780a110a601b421282090786218c40a4f7f950e155454740f581ea19fe16a819f8c6611fa07ac0f5059a4e7c7df82d120360b3407a8ae1062e067a07ac0f51f7e0b4480d811b08e619fc61b8611185a284c47781b3114e42b233fc0f51f7e0b4480d81ef20b21084333806f10a212bc61b952f033d03d6168831701e90b1e37c82c6823709ac80140f581ea18447df81ef203611cc90387750cfe067c7bf88310236269a7bfcfbf203611cc0f780f5033e481c3ba867f0c2220c408d8af512ed20c6ae088b6833f07bc82c84730842199c03788510f4212bc34185911f1e03a43e69599019a20c207acfbf03de416480d847300de067c07a872380da02820cfccd10c2a246c4db817901b646fc1258f7e81eb33447df901b00de10840f790590f4218b42398271059a18548dd876b0e4603d48319003029257141048655033e0134974506380de07bc42990598b560e1429e50579566155456b5051895230927c2cc810aaa33d208dc0db291e05e408d827d1f09406e16a952a9f7f406c7df855520a215442328c7ca0a33efc813c55119cf339c2548ca8a04b12f4050501b85a23efc80d85511999406e7df8551186615446838bd715eb46ec3bb86f90ed646f430a83071bae093432e4ac5958a2bd280bc46500c91146300853a81eb18b421a86010c0a5424164837301ea) (ReplayFast.packedGroup 6 0x16ac34184af10a10b1600c805f08e6296213cd44f04f2259c02f8633275a0b1400c862b070e2ebc2c8868308da12bc6394627a81a2d5213cc01904f2017c037944f275a481c3b6876b0dce46f462b862723821dfc2c884af08a2400c0fd85d68c4f513c5b28659182a50343138b2c98af006413c8c5700bd31ce21f9487278d315e2368a598c660b9a13cc96700be01bca27827914b1114629e935108a130566448a4e97e309d402e4baf8c560e1c393853d03ee0bec03786b5042a03e41534b65a9362c4c7928626965f0e0c07c4a5984ea01bc80185d688a312642fb8450905f026c0c4831b105d259e4b3805f00321acc9b8842126d60dfc4dbcfb9136d293e5098b9b072a30c24b3c2d9149e500c0d78966949f4e7c00c86b3149e26b49c68944949f006435984ad144e4e34651496780321acc4b3926312a5259e256926315811ace5a284ad12cd025631586b280bf025402f8f47012a017c2ab854f19f119fe2cf941480bf293c33f805f003218cc0378a59175d293e38d867f80be01bc33f8a4f14b316240e987f329de180c0ee4a4f812a313a4d7c2f90b1620440e5826b1b0e091410482dd008521e630a861716c919fe2a780950cfe26ba221c58b04d63db47a881cf1cd2091202fc0950886017c7a346b985fa163435c405f8886017c319819d19c5017e221805f10f2199c7bc8ce290f32364221c0950aae153c67c805f012a110c17e858b0a9e1554676826b039e1ae6122808b1375110e02f858b012a00643198c4f1eda09ac7a881cf1d9a09146c392890412027c597405f80be02547a38443003218cc02f819d1c55110e38d805f80be153c04a8ad880bf153c2ab8c73012a110c7aa86170d7221e452c8d43176e315c0c682f700bd1ae67aa86330d7206742a78555012a293c6978bf1176e30527aac54f012a00645ac4c7398e631d27a3cc790a9631f2639c09518e6313c2a78557012a33e4794c633033931ce2a780951ee2110e04a854f00322d6463984429d8f1b9c37c8bbe8887025467b8c2f08862edc5e94c73912e0b844454c4f8a9e15546764c3d8b5602825d1c0a700b9017e908863901b21db40b786e700bd2dfe31c91f72b01277e2548b4a910b2b6c4ef8a95072a2c22250c4a1110a3d1c1d28f54965f04d41734a17942e313c1ca8ba28dff2cbc5b98b8511be3ca458c46b984ea130630b86390ed61b745d9830127e607849318c3d035e0364104869d0d2103d6308865c812b03d412c809500322dfc59e8c7b144231f42608c1104c61ae45d844c185b22dfc00c8b3d1566554c5bf8a2100322cf463d80f5281213046088bb71761130663a871b09820d246348633094a1bfc6394b7f812a155c5bf801916ba33fc51c82d91d8e30ca5bfc0950aae00645ae8cff16fe30cc78dca391d8f2edc5eb4b7f812a155c56e801916ba185c07a8b7f1d8e06bc9c54ec7a812339c2608349195218cc2528cdb0dff495c37f4b7f812a155c4d9cfef13652bd680f9423053e0ce2260c369295e013c34843f581da000204ac0f504b203d4a0181d301ea500c26081af00320fd45b486390eda1b54373809489572d542558966812b0254a518adb13b229cc1ca8a8887eb130407a933109e60064315860b062a09c41fa4095a4c62c9c58889e9012a2d82529c2710f59130607a93310cd20064a01827506e24f7c0e981af0982334c93193aa8983500c2c48cb926620154319806f033a111499891eb2ba90fd6aaf8af481eb006431980f51d4e15545bf419f86163ea207acf1b033e162c1fa801909822d5c7c28cc701ea09ac1859415160a16447bf8ce089833ef47c2419f9e3631dc1fa819f05ba0fd4319847f1e36130400c8a531d8e34ee6298d3b14ae2fe45dbc2110f75294e5db8b8489830fd431986fe87eb13041fa80f314a641a40e58f1b1916155c69f858b203541a600c86331d4e3c6c2ab906900322e045958bf4a0d3294c26083f501e6162c0e5901b84d6204412280431e0608227bfc6670ba9294e16e84c19f0a294c1fa80190c663c6c2608ea716ff155c67844c18982481c3b686d50ed61b74308891115ae549c4d68b7f1efe03d27dec58b00de54543a787cd0ffe55027bfd1f9255e044c9154b7f80de09e4a8a4a539f0a3c6c26092070eee1be45299415049a519a529cf1b05c230b2260c01916ad0fd600c83f509823c6c52b8d3b170a2fe410882d914a513061fa8f1b05b2006440085a309822cac6358ba28b472dfc2d191c094a71eec62944c196562fca1facf8507ea00643198f7f1d4e0c0400c8f1b2382164435a92070eda1b9c52982750bae4d5c26092070ed61b743bf84af238216443b686110c562d5c9f981e10a761804275849920d13dfe00c83149e37006431985551c550fd600c863307ea3a9a671c0190e9718cc71543f59e3600642aa83f50e962b6c53c8c6b15491d2e00c8b57240e1dac36e80191002338c8e043f58aaa155c6788019240e1db437383f509832b6c53c89dd072a3dfa1fac01916ae09fc33482750c2201bc90790b71766060c13c85d70e960fd426093ac9e3700643198ea71d8f155400c92070ed61b74170880123822edc6718b2b1efd338e12b93f2976f2c645978a79012a27b2529c5570aaa006431983ff1702294c1ca8bf4954701340488174953b16ac1c5853c95272a8c2548a9c90f3)) (q (ReplayFast.packedGroup 6 0x18d43b9867d0b2e506a671c1d9046e1c52644cb2728222d82642c34b078530f62779425048e55fa61dc30f1d0d305666580fb12292fc602f86b326d24daca4289b68e231c441e14bad89562614aeb88978c2e1d3e31b876d0ed61b9c36e8da08ad707b491381ac8983063434880c72ad109e65fe854717e90726a4a92ca819755f49e3405f97e2152c065801916b22fc406581c900be09e400c84c108ca09645a88b5b14e62d144f491bb094a1db43b58b530dce1d448de8b610b2a4d3c257856b1621130600c80cb17e2152c5ac806f0032017c5f880cb0392564c27981d317d20254a13934d05b21acc1b18655054e03e40f681ad16d22d8410586390eda1dcc3a8867d16b62d144f48b270b2a4aa4131954a84f3006406586268393032c13c85aa8197032c5f885512b42017c23984c10196185c5f8855100be18e43b58ad7122209fc0e48465198d072636e81c8898313040658bf10aa25682260c05f08e62fc406586170aa2017c16c86390ed61b74616891108ca331c74e8bd0846f1654a0a40cb8982017c11b80cb058a09649b881d50c2e18e444b92630eda03640d786e7269a19543bd81370e9e20b6a098ce48e9f1d3c2548a2705e62ef23a7ca3105e62f3a260c05f046e096403782dd05b22eb404acbe903a64d3432a82a70c8e0754279860b012a07b465b423797e2152c9d780cb80be11cc06541d99a062f6c61b925f1479032e02f80cb0e9e0764232882d03aa096493181af269a2eb444b80d90d2208dc260482d80be032c2328ad111962b842978a8883b3017c23980cb17e2152c02f8ad908ca244c13f86170c721dac36e8cc9039303ecaaa93268197032c02f81d300de2fa417d82a701c2077441687b103920b6416e81d903da02545d6c61717e2006431c876d0ed61b9c36e8715175a0c2c79141d997e209e402f84650c2e18e43b586dd0a96332461789131d3a3e02065c06f00be2fa40e982dd17e2152c84a81d5269a195415380eb0196031c9f695d3165626da0e4c1c90ae61ec40ec4bf1982a017c2398bf096ef34fc2a38d4a93bf277c5bb4c25897631ca5f8c27917e2339a60ac27919cd2fc602f846504f200645ae8917199a341c2978bd697d3180c144828b0f62509a5bac0fb255d2dce68785471a2522de1c183c28e9f4e7c3a78b730a9642523a7c74f00be4dc413c80190d6611cc13f861724c618e40d7876b0dba2dd445b899f094a26a4a0484650762269c07d82b303c24cac29e85f7222a55f424c4b758c2e549c4184715949e30da0eac1d50e292dce13c89b294d729ac25684a7894e327a598c0191702151c5c34ad58eee1be4190936a94ff09fc58f48df9262237c18588f2904f2c244698ae3152a14bc53f474f84f21c8e8578551136516ae00c8b5d0aa22d5a1dec3fb0b6509e613c87230e9e16ac1de8b7505fa162c00c826b0396075c40885d7058e082c2c893f10c721db43bb86e70ea21be45988b73104e151ca208d46904f2fe49b28c528e47017c2d583bd04f2006413581cb1022361c1e082088b5709e402f8723083a16ac953472384f20ef45ba82fd0b16017c037826b03961c8c4034805870e20121dec27916ea0bf42c5805f003218cc13583bd104e022491843bd84d6162c12c81cf1ea23b345f48d870e9e0ef4104482784f22dd402f811b04d60bf42c580190c66209c3a785d70b222fc45f481af16622b54581854715f92fce5528547154d2fc613c826b104e175c0378c3c95ab006456a8bf10db61ddc31c86170c262df25f8cdc526fe2c625f4d5891b0e08f2413c05f083a418a0ebc2fd0116209a043c1d7010e0912221c25908852dd602f827902364dc2598cbf12381201e64282088f8b1f144034a178a8e4252487cb5719de28cc92f8c2c9153185c9c948798c2621e2163c06f121d09e61638b750b1209e402f806f11521084239866701d205249f792bf04b6101c2329223217a1f4a487c1d30fe522a61638b750b12017c03787d308db009c83b42c784f20b1c5ba805f184a22a45b9801908da151c52e8d4718b62edc60048a988420bdc91182752b8a22a42eb42c796ea243c02f8421142e199c13c8bf1058e481c8e0877f0eda1ddc2c884af0dce1be42eb84e904b605dc1938a4e858f09e400c920723821ddc2c882c717d1285e9118275095e54bc5d9490f9876006413c93f1182a2fc4487920723821db43b586e70dba2cc450b8ced0a42167ca8c8bf2966309e456ac547275d243e00c86ff15aa151c598890f1635305613c82d91829315e1e085d695ab006456a4c15991230541878c56991300643134c57a75e151c5e84c3b80be11cc612c279275e151cad04c1580324fc490391c10ed6189c9d782c50dba4d6a5f8c0191002151c3e24b7580be09e49b8866708422dd41b8858901d211cc95f825b00de1f4c13a846521792dd613c90950a8e42ba5b9c019170a151c5c54ad596ea151c5b9446d9a762e120d1c5890c16068a162d41715a909e602f801904f211cc2328b69058a0b642368639175f1db43b586e70dba2eb65b087cb16ca28f4681925f17b52d9659c8c3b175a3a1c47b4967984a0c0c5e4446d8032017c4b38279058a0b64210846516d201bc31c846d0eee175c37c825b10a21dfc19084af278207ec2284851a9360dfc1838b10858b00644b3827917e20b12236c6670b22) (q (ReplayFast.packedGroup 6 0x51f4652856f1952162c9b28ce48e0331e433f8c808cf3017c00582390e8e1e7c33c8911106647a41818bd08cf30e5c8dc87730cfa08e430b879f00be4bfc9d980410cf211949d693af19ce121444e8701207d19e633c87728e8f185c6168c2f09de18d43b687730e761d4433e9055183251f46088679201230ca33cc1cb05f209ac408858b0e8e361c2c88c570411002e02f86170c6a1db436a879f001619e456b8c7723f242dc65184a9276e338419292570c560f1467a88a519d919e622586170c6a1db439d8fff20aa1d4436a87ad0ceb010427791f903624e941a180bd0cea19e4245947104a64a32005c00b287220ce2328ce080170e5c30b86350eda1b5439d844b09de41547ff800b08ca0b12005c04123f206c49d280bd00151e7e419879f16b520ce3cf8ccb0f3e296402f823910f218d43b586dd122a30c474e8bd48fcb20cc2c685150c061fca3cfc6330f3e11fa3d6c7e515651e7e3cf8a5904722bd43598b5909e2017c43c86350ee619f43b687510f5a2d7400d89e90ae62d5c5a2900927651eb643c82fb00be18d43b68751168a2fa44f484a50c4e2d4c33386430f5a2d5c9d983e9132a2c425f4c11b09522d525d7c59516c12bd657a879f23721dcc33e876d0ea21cec02f8a5904722ebc6668cc909e2006c7e0867b145a082c12d95cd193a16348049055198d2ebe52c879f15ea2f2c5db87bb204228b257aca5904722bd4489861723721dcc3a18bad80be168257ac79f23721dac36e8e9d14b208e402f8bd323721dcc3a186170b411e7e319847f0f3e2c9a3f9c1dd0fe51e7e3cf8af5185e017c7f58c3295eb54ac52c8af503a61624a7785fb26d62c76306908495eb54ac2108c2711de03ec616805f27ca4ecc08690a707de30622b9c8330ae6076a049c88f01252bc62c98fa307ca170a466c4a915e1232646684a91191168627885a12a652aa62568b248adf164c6c5856e810f0be40434a638cce3f9a527c6151e5927c62f88f3c90130e5c404480181362002450c027155115de2cf85768e4b188c39248158c2e549a404c3ab2b6505ae052816a9003027440447e5a8fa2b023cfca5904730b7411c435986b217dc29f478f83da06b22b5d17b1e860e748ba4243843e090a192d25726a2309211cc2d9047215ac23283250c560e1c393878f043e20423c7c2cd00be32244284239864a0b345b482390ad6072c17c805f0c6611f431a811b0eda1dac3a891bd10a2205415380e70f1e01d4010802300e601e404e879f093a4c343f2478f864a0b3408d8851102a1e3c0e582f9054e03840738259114227c4015880107720e1444f82089003082c02f87270a7a17dc2c88fcd2afa12649dc93c10dc64674400944116b527c6014821e9143072c17c811b059a214440a82a708561e3c0d680f9070614fc29e85f7222a0d623c7c1cb05f20a9c0f6878f03fe03e41c1841b078520560e582f90c1a0a241458f3d053e1e5c40a848d07060ee4015808b00ad205614f86030c0a072c0fd881d01161cd41c18359222a08521a3c7a102dd08e6192856b0c6608e408d847c84730c942b5825903960be41a382a700a60dbc1a483830696017c1668b690c6611f41dd83bf047214f4104859104b63864abe8499217508e60e582f9054e0b34428805f1e0607ecae6881d0c9a08e40b284e9093e12bc9dc93c122563d2c3d5830b163e165458e4347859a214417c860d1e7a0a7c3cb834725b2164430185f904fa181402f8b690c6e1dac36e83b1091a2b2c0f085b1080e12649dc93c10f561b8c58991ed060e12cc58a45a386ba24022b5c32504b20be40e5856b06ce0b34319860d10a211fc3158815054e039c0708a630f3e10ac2d1802b03da1c9ca3f881f871616ca40ac1cb05f218343018f3d053e1e5c2d187cf0116015c103881c8b470e2477886b48ad7162c1358807008609121a3c6030bf214ec29c81fb1142022c40e432585ba0b6419281d3059a18cca0184f3284e15ac428847f269a195432394030c1a18ac57a807529be168c1a583471d2a118a2d1d3fb23d652bc1b482a7009e1814a5288152b22207c9a892568ad70c940e99403059a017c2d18b690c6e2ebc428856b00ea01dc0398079012e1e7c24e827b095e043c3fa912a8ad713cca13836303a64d3432a8be9054e15ac07c485197e226ca2d1c1d328060254a07809d0b650dfe767879e864b0b3416e82d913e22eb42d18633190e2da4333805f0c6a1db43bb86e70df22ebc42886e30b220dfc89585d7095e096c2748177064a2c9a1bfc37f149d168e23286331c56017c1b38ce316c2168c53e876d0e762d1402f835d20aa2d6a671c31500be185c31a876d0dce07646718a4f06162cac8ba8ce586ba2ef2671cb2b17a12eb602f8633175a11f4319848300be0e1c644c62b275a513c21f8c731a5e12bc10a85910f55005e04b8195002d27c616689f098c309746eb49f185b227c4599cc3316ba3c6c67f49ab88ca26aa4f8c2cd13e1298e321931b087e210a4f8c2d900be298c53e87770df231846448b1d166627c22d1c8010b45318602f8a6314fa1db46718ce494c72d8402f86170c6a1db43bb8ce30df2298c6878c60991332244f44d2f8c860bec98a860d0c0e13f421582a710ea035c3dc4b339666344e1318dd69a1f098c1909467298d33966818b2b17a9338e3738ce28b2f) (ReplayFast.packedGroup 6 0x169c0744cdd97ee34f46288d41291234ca660d59b1a0932c63e5949b060e0c2c5884ca3801634c46a68c59233a2e22644c35d195531ae272857098af34246828b67259634025bbcb771f6130ae2a2893c984b19042808ba92939301e1cc9174925b0e7c1cd9172913724b444d4c03972203ec68d4bfb998232c45a68a291986308c13195ca97e34dac3e5830b0d652fa6005936c925b155c2aa892c90cb086443241aba6464b1c0d54bb7a9ee13ec6cb85a725292ebe87585c121e52eb66a085951a712dde5bb854b0aa234d25d4c8710a790ff61fe85809673470c3bd4b35850e1bae108859f0ad11ad6375862b114e032c35a4b339a964b3c69f4af58b8a33c2554d3f10c712966315853d08c6101c72142ef85de302a4f3c0150c0617e43028d1708c613843bd499586ba289a4c7c35d1941263652a855314c9124e2498bf692a339bc453479fa34a1e7c7b447dbaa0e1282192d22517650ad615385f9064a4b8a017c2130fc21f6c01782b5022a0c4c816494589223d82494cf73121f046408b8ff8913b227476e48a78c8213ec45349098c8218ac27d845f0a7d24162c185dc914f427c771802a8fb71f6c08a80012066089481747db9f3241fc1129082882f105c3ed903c8d2f3c4c79b82231e6106fe01c8229171e1a5c0df48a59e0a3b7244ed0a7074e426a206c40d1252103c482489b927a154c49748999246249c259893e881b10342098908912f377c9e685809113429c84d83f11f350f4e438927107a60282432c42d07f61b4404e888890a3001c2bd457d8af615f403c822c9067009c00a80ea8f6b163c240402f806200bc00044a189421ed23d6c1f7279d1e7e1d091ac8ddf165444c4679842228ea33accdd1369165e26284e880a7014c65d802701d515be3218ddc894f1bbc31b4439894e267a11bd3a1128905364c78139187d00767a0814d1159002e005801d16b5002e11b800b08d200743598597046e002c319843900be002c00e82370b2e2c9c2b78b5116ba27a430a8263175e38622b7ccd30c86182c1978b6916c218dc3b9867d168a2d743cf856e8b2f165c00e8b568b2f002c11b8469046e0074005805f168a2d4430a93b306ba15be2398b3c887706bc2e842378c4e007600e805f1862225c5ea421b848e4f0a06fc30f1f25007600582dd01be4e7c06f88510cf2017c37e81af01be0074a01856e81bf002c33c801d0436037c21d8add046e2b8221dc633087311cc0ce40df8436002c00e85050cf2017c08884731e5210e459980df0c2e165a06fc14b01bd10e630b863708e61dcc33e825910ca20ca184d1c324dd086e10d937081bf037c4ff421b858a007433c805f02961414005811101be06665e784a91779037e37e86170c6e1db436a91f9007a09fc3b586dd0dce2edc1818f7b0f760ac405f81990376086c06f401d8cf2002c00e939f00be044485786170c6e1db436a91f90872056c18491ce803b007456b801d0876002c239861700be18dc3b6873b0f590076005843b0c2e017c31b876d0daa47e406c8111029610e400586170cf2017c31b876d0dce19d444d801d17a119d630b805f0c6e1db4373890f17a110ee21d89510876017c0058111131a4dbc21c443bab42052c02f800b02220b1421cc61725fe4ecc02086370eda1d4427786d523f206c49d28675087210ec6f3487993ce253a3cfc595103119e69b58715001619e430b84731e5230646088c33186e1654040467980be002c38a861708e6471c33c8c2c8e2b53ac61546958c86412a208cbbd08222f3a079c8a711dd002e00580f316b508e6554896081e7002c35980f314b208e4005805f28da1dac8de869516ba2d64588948916c11a5659a8017167103ce079879f0c661a54232819c8d2b002c52c80f30d2a08e402f89e916b22d5c588863b04221db43a894410b3e2d8234ac60d065e19fe18a827081e7002c3134017a84a092c7e4400b802e002c9b4401780be185c00586350eda19fc00b879f0ed646f4373882d25ee2f7c19281370c563dec6038c030e562fea00bc00b26d21a540798589002d03ce00580f30d2a19fc677823900be185c31a87770df21db4373873b146e33dc5ea8bbf259d1a56079805f0c2e002c31a87770df21db437386d515b609fc14a8c31146e2efc5ea40f38cfe1e7c079858b00be185c00586350eee1be43b686e714b2072c9b28bd48cff002c61841d99d462272005ca590472002c0ec856fa12a19fc4db41d980164daa00dc695122d002e005861700be076431a87730cfa15bc52c823910f21c5411b801a8e2b002c0ec805f0ade296411c88790e2a302c5db8a6690f3074c17d86170c6a1ddc37c87730cfa1db4373858d0ae64d9443c8865846e219243ccc6b1815219667e8c810b262064656401b947a006c67e48339a0e1c5633f8cf88adf017c30b81d90c6a1db4373800b14b208e438a88330ade1dcc3a18617175920ce50d8c65072a2ea23a3ca13186630bc4328b9a8e2b074c3f2456f98b61f147e441d98016162452c801783a653bc2fd8603163a005c3f9400b801608e42b7871523721db437387470cfe07623a3ca3524be2f4a38ac05f0c2e18d43b686e70e291c0623293708cf33044a3e8c188adf002c11c805f0e8e19e4380856f19da19fc67a456fa3721ddc37c87730cfa1d0c3b686e70e76072c17c86172766)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb7c0838ea700ca0b7430681b7053a0d4c18a8cb10ad6479402943538c8214045d6835308fe138c21e8d1686a71404320845f2ae106de7538065062a32c42b5805307ee1d820aec2df1d4e0d9c14f82df020e019416e82d90c1a0c54658856b00a647941a98bc4808b0b7c08382d912ca0b7c083806505ba0b6414980450712010c103820503fe0d9c18a8bf1224240e47ea9165227245d401f8229032e06dc361869302ba01fa1c4c36705be3a9c16f81071d320b641c4831507fe2fc42b543ff862a0194963957124ae2fc421c91748713019418a8bf100a73d0c8ba83a72301011616f810705ba0b641c4804500e2026c753805300ca236c419838e8713041c16e83ff071111562c395cc87ff22340f9438985be041c152820905460a7c74c82dd05b20e2402985870c8218342408ea709420c54032883317e24c8c6a1825722710e263068ea70c820e243ed8481016a211a1c4c64104f6026c1c794fb07250ad61fb87a6820f3a6416e82df020e010c10281ff07fe0bec1c4845502ea05cc153818b0bf2180c0388015056a4f3a22ac04500e2025c96c842b28fe11fa1c4c2fb00860e240ba82a70f2e062c4388f8e87ff041c10282d905be0b7410381ff17d2010c1ff844185f2040a1ffc6410c1a249c30285f9091a559c3b48ea7062a2fc4385882122650e2614f892684672fec48541a9914a0642083c36704660bec74c82dd05be0b640d481cb07fe0a9c18a8ea705160e2400587eb191224642b5847f22ea40d479c88f5022a0e2c1d581071786425a1c4c2fb054e17e42ff860d0b0e2adc1c484e7103610b21c4c2fb054e17fc3cb84a108fe31ac1c4817501161cd21ffc1a904663a6416e82df05b2183414f80e707fe002c18a8ea70aca1fac6b8842b0ad611fc5d683f7196e07b42d9947e87ff0a7c17d82dd05be183432084fb0b0e3a9c2408bac837313ec0f68f86835308cc17d8e9905be0b643068441001620f442182d90882002c16e82df0c1a0c5475387eb125a246423f81b908c218ac22a889d07fe06a4249484384660b64220800b05ba0b7c306829f01ce038418a8ea710721fac6b8856b08fe1154421483d862a1fac6b887b4888308cc17d82dd05be0b643068ea708821e5c18a883d10ca07dc14e892290cb0bec15387610bf20fdc962483d89f6190416e82df05b218345d684a10c0a17e4144829d08fe0e2441e8057010a50f41c5838909f63784973885725dd1d8617d876101222f0c0ba47618ec2015a220c2df04660b7475c847f01c2039c14f82a509f6190416c860d0c56181c2208ecd03da03e404b88649d9b0824068947e9d730a7c16f8ea709f6190416e860d175924a66288b83061635023f0c1ed0411084e3f081150425160610c8580835335c40d4898d042224a2119c2df04664db244ec89d022a3d0a601c1171e7108ce1b38c0305b20b7c7538e9905ba18345f8847f1d721814144828b053a0b6418a8bf10ad60e241c5862b001613ec119880304f604f444f4803812e029c02b883c846715ac1c4838b0c560b6400584fb04124b9c3cc883d00ae200c6f08233010e3bb2401c80325dd3ae618a856b001613ec320845e9d473a8c104453389f607b46f085330fde1602751c0d10a79300e16c8bf10c1a0b7c16e82d91d4e002c27d829f00a62f16320847f08be0c642b54bad8942117c23f49278c1a248e484847e91eb40d479c811921dd23ae5d68d3c9173300c49e4899971a03ec68c41399246293c49f88b911d623d4493889902722f1249dc93b127a165449f4929a0f6045479348a592522294762490f9e86243c87a4e9985be0b742414e2b9df243cc86a94cd21e134d698195710ba515ae672856a83574b1c0d580291c5533966728f39074645c2672c3a907363cea65fcc4f191132167d39156978f01243c4939700e125962d7800b062a2f1a46dc31517e224b4775856a9073002c04e88388e1732c43854821849e454221cd0af06ba10e2385cc89215e168c1ae8ce50aaa1c2c60c8821133d1c2e4b28b4d11b61c2c5924b0f961e0c3c1858b98961f2c3c1838b2498270f147d24bc78fd634d2514ca29178d2ce659c93b080a3138c0284b3999623efa462c28b167114b649d88eb125e24fc60988c4877b14b41de8c84980b4b6413d48b3a17615449db4565813a002c2d985648f4b3d0c87a908f0f4a40e2458c00b276120e62d988388d6b008c1c486b4915f22bc67848ab986630d48ae8c2e8acb01bc03c8077062a22ac3f58564907301dc18a88ab0fce20e445988b10fd64562514cc23169a28a492f8cbe8a4f3014606450b89da149c966850a8cf3340433c8bd89bcf379c85a90f6838333b467a859919e106e681b8eb9074e40d2001c1b900060702603d1770a0e448a496cc07125a45c41d29178980f45ec60391809d2b3f548c083f122e939a681882472055390e34e813102e938ae2808eda86b313f41ac43cfa1160f3c8444b9d973a513a427cb9d0f951f2642787c89c33002c6744b9d8d061faa589c61d0cba3a643c2484f909e0c3c5898b9c9937324464d85471915379e6838fd71a05362e1d6870f0c6935367a19181074245ea6a1cf4522ee0e9c8c14d3b9a0a1654684408f811e08f269ac0651eb132266448cf29a5f19b42b84d0f97a230b43dd8b5699ff16ac5eb8a5f1865338e2c18bb719c3) (ReplayFast.packedGroup 6 0xb04257884f062a1e94051891901a33414052cbaf014a050a051c63923821db43738b611d6e2f6a042c08705f60b7c16e860d005e071414e80230f2e0744453810d03ee080402282d90a7a3b7c1c187b901ae32c49d883151166461411990ba805f021c17d8023054e011401781ff07721232017c023010e0bec3cb82a705160a242fc827d008a13ec0a585610a3a0e5c16c82df05ba0a4c04287cf067a0e0c7fe853f258a16440fd8de1005e042c23e84cd068e1e84462813702ea12141eb82c1012212bc427831501ba10e41ff8a4f0146246468280a5975e170422d40a3a38246ec051876d0b821b9c177402f85f60a9c3e7833d051617e40a58561072e0a4c225846501a20eec1a488c510ea121442b8c73095e03ac052802e81d70c545ce80dd9c560f3c73481130176543c35086a70d36480406e837d007a446a068cdb513cd0216011808705f61e5c153804505be0b7407585ad010a11f43d080d102e9021604382fb00460a9c14482df05ba011407582190b5a16442fc84fb05b21474225838708ca14fc0fd80850776013c43a802f820e1fd40178190820f33a48e0944e810b015c1e18085085d03ae3cb8215070a0ec402b80d1810a0282043c0d10b0e072c01182f9054e0a2c30282d9062a190416f82dd0c1a021c2c8810708fa042c6358481027a07ec0ff845504163c04aea8bf101d605046828139121e2ebc2e081439fea3cfa0a0d1c1136d04f606882df05ba041c0e5802305f20a9c0438591008a0b6424683b90412096c5f880eb81d64db2083c7010089021e0688587008a072c01182f9054e17e455b828b051204f427d853b1ffa07ec0158087014103ae5b480a281a30b7c16c831517e203440fb814081a30b6416f82dd008a041c3808bf101a207840ff8de10a6a06dc7ce888f0785034616f8045020e0b6418a84fb01a20efc1e083b90e2217dc0df8f0104320094aea8a6a81a30b7c16e80450046041c2c8870108fa0b6427d820904b6475c06883b10a7e183c051936c81a309ec04b810d088e034426683150786015c1c1853110061f3c153864f09d2050c075410785b20c5416f810703ee2fc40a0d301037d041e02282df05ba13eca03847d0f320b6401181070af6193432a82a7042a3ff43e783b107720ed402b888109d212bc5f8936d0efe26da083c04505be0b7427d940708fa133416c80231bc214f41dc8209088e08648eb810d004a05045f880eb862a42cc08387a480a7056481d40518c1a0e0c29580d50f71003620b800d022a1fea011c2a5053e014c0118587027a06e407c805103f6110404483d280a3014c16f82dd0c1a0a7c07382a5004606e42c3895108fa04f407086410ae2136c160804501f20e0c29e85ad0f7d008e16f84fb008a0b64011806d03fe0efc1e083b90e2214f42fb859116723b3c5d4402380a6038407382a3053e0a94320804505ba0b7c16c860d004607b41a9838901c2039c0a586410c1a0f0c075955708fa133424084d909c6014403a82c127620c5465888b307fd03ae30688a708ca4c52011c2df00a60384073814b05460a7c1528641008a0b6416e860d0412065c484825b0632555c23e84cd02ba0dbc1a5834d06920ec40148023184a183c29e818b014e16440b891c3058212bc0d487eb087203ac1f983e51fa106a634187cb0145057602982df05ba1834022829f121211f426682a5032e082416c83c3070606a40ae80f90ffa137433841a986e6555c18c825b02960a8c14f82a509f606b4105930723ae05c409b843d0b2232c41ff81a9199e30d419086f30de21b9c8de82f1181a293c32e443d99620ffc0d48439087a16ec68d8d55127a318cae58b90887b301ca1a90908873447c79f908d161a43ca1ffcf4321ea4484586908e87130dbc299834c86a70e0c973879901f1065e16c82091d46034405a83830f32065c07c4233a30216fc8b2405380a607fc10382a505ba0b7c16c8d910882223418a821917e206fe0838f7c832f07b4a1e405385ba065c16f805305b20a8c1528641008a183443083b508fa12042c38ea303c237840dbd36d16d22fc431c876b0dba0c544db936b0d661c8c5958c55055a3d0c6428117117d065e14f84fb0c820114306862b0c0e10fc4d540eb99862d3499d8c2280a70b7441985db00a5028e31c876b0eee1b7437c91c106422d92029c2dd10660b7c16c82a3053e0a9402283970c1a0f0c1c3847d099a014c2c380a32b0a136cabd80eb0096041c0cb41a99a1e154467f4197862a2fc48c091211e863a544c340a38c8211248e9852b24e1014e16f8107008a0b741e1838705be1d9c1b982d9062a014c3f58e950465014e3068045054a0a7c16e8833111a0f0c1c3815d05b219040cb80a30412096c0294197862a3ed4025805317e226dc4d9936b0d66098c74a8b2b13f9057627d86410892474c2958580820f1c8c9b6405397e22b5431d404585be0b6408389651d32011417d814b05be041c03282dd05b20a4c0298043040e08140ff844102ba3a9c0ba818b062a01c40248cb1224245d48b291391faa08a40cb8995037d0576320860d053e039c07088351d4e01c41b3809701360c641168cb1125a117c1c9405386ce011417d8e9902ba0b6416f81071d4e190403282dd0c1a06dc2c38481062a1284029847f08c231ac0d441b7808a0bec74c815d05b2)) (q (ReplayFast.packedGroup 6 0xbe42c685732652563c1b286010bea5444047405185b2008c00582df000602143f58259107203ac0288095010e2d9c51d9339292d021616c82df0046000c0e98085014a1f9407540a585b2000c0e982df0046029404287e50097002c3f5805100963e4c3c586f904c20c82052c00305b20b7c011800b0fd609640758051010e340451d826306421bcc37b86f10dce19f48de8a290b8e507c2078b40810f1654680408580460b7c16c8be880a3002c62f8b3701ba165430e8ec08097002c5c48ca314b60c2c99c402f85be3422011d07500070b6416f80230096002c69887eb0006353c6a48d3d18c62e446aa8c0909e2488430c93051f521e0c3738b171ef610d424582e91a4d000e16c82df0096002c3f58315004634c42d7800316ee4612001c02305b2012c00582df1a620c543f585af05ba00bc0e5912304420a4c042800300a2002c698893717122ffc651861d28b61e0c3c2817f0dce1b846948f7b1d3a04dc68a8bdf2761000e00587eb1a62337469c8d33261e2fdc4978b8300061e0c278922128b61afc3738b1702f23adc356848b018604ea042c2df05b2316462880518a8a4612017c00b0fd634c401780eb00a202140438a5b1a8a08445c48d450c3a067a043cbff141616647c985450866506a028cc5918a22cdc50e8bab0b323e4c2a28c8f050e1e0c3c386e70cfa4d1c176404b80460b6416f804b0396014467d8d090fd6161c17c8d051f261e0c3c586e70df230d45ec936516bd0146025858705f2072c16f802305b24fc40288b770c6e1db43bb86e70df230dc5ed936516c1014601193f100960b6404380510a96166465886e280a30b64011804b27e2021c3e280510147167437140878b0e0be40e582d9010e30cc0528547014618e2052c0a5060e0c2c58f40a58b4a1b8a051c7770df21db43738bf526ca2e02043cbfd16562e1a025c2df00460b640258d090fd633ec68280859f2616643c3878b0cfa1be4042854517ee29546898c50810b171461a82631475012e16f802305b24fc40258b770c6e1db43bb873b0dce1be404280a30f96021a051cb3314ce302c6328bbf1725021e373808724ca2f6c51e8b61177e30da043cc5327c2295a042cc5b14ba352c3e293e0809732c402580510a8e152c678405180a22cc4595827880a315447918c4c80974fc431b876b237a1b8c0258f93038249943bb86f90eda1b9c5eb8c3316ba2efc51c404b99f218dc3bb86f911560c8413189ef16562812022c2df2761008e16c82df0046002c68482d905be008c02280a30aca0144005804b0c0a17e43018289051627c4042848d042a2b2c96c85b1080e12649d8408587060e14015808b0149012e02582df16ce0b6401180a30aca01440e582f9010e035c00587eb054e0344073842b11623404042878f01f2111406583d1113e08ec04480a081af002c67940d185b2011416f80230146159402881cb05f20a9c2158383070a0ee407c81ed035a0824134870c8197126424f84bd02ca029644f881c810f0b7c16c80231c3102161058f03289a3ea2025c05105f2072c011804505be0b6431583870e4e0214153804b0aca035a042c3870c560b74065404b808a01440e5838705ba20cc04281fb03fe4014025836f10c20f0a042c62b05ba14fc3008dbb14b1014616c80230016011416f82dd005e014418a88390fd603ac04280a5010e0b6416f82dd040a2d9c6b882a1035e002c306847d0f6a03442c8865d0f061e143c5873b0dce1b8437c80dd01c20f0c1ad850d25f6178c5c693271a31038614e82a10c1a0e0c29587b9241a108a06ec00b18be2cdc50e83951755034615081f70402081415282d900160b7416f853d070a0d1c3d094df01a22292052c08505b20b7c011800b0fd6014410283151ae20a840fb81d1054a011416e83870e5214f496c84650cda06541b783c307f648246b38174810b0b6416f8023008a021400587eb18ae1e0c3738d0114762f645af925f1869021616c800b05be0212028c2d905be008c017800b008a0b7418a88390fd6028c02881ed03f607fc06e808701c211f417d82a70516042c3028d710c1a1ed4052821507864b642d8957d09324914a5240a5899a052c1c283b10f4223d41ff8507014a22e483640e180161fac18a8d7105f6052c41c860d053e03e4aab847d07060ef426687b50b1e195c27283ff087234142e085bb22cd037617d82dd0c560e1c06b82a70197181414580cb0429035e16e860d053e039c07086b501f1014616c82df004603ac05182fb00161fac41c802f008a0b7402882a701ae036407380e1085608244028061077e0ee40438b670a7a1644913865d035a037407c83c506b103ae0058a69181a35546338b95297e1ef206ec7830f0a1d4435494711132047206bc2fb054e10ac9138c05035a2cbc29e40879276021a051c2d905be008c5f440878a5a2d9c49f408588ca268a028c2d91f1e123496c838304f61f3c0358208805f002c47589291a7a29545c18d4118a24ce48ce4023810e008c17d8797005e072c15385f90b0e2adc16f82dd0c82014423e8c6b10360282028c045005e0b642c382df0c821194697402f8c1a00bc0e2829d0046021c17d879703a2229c0fb8201040a052c27d8641008a0b6416f82dd08fa1334086877b026e02142c885ad00a21e8429f81750c1e27041e188632386) (ReplayFast.packedGroup 6 0x19ac0c680dd02ae2d745b08c8316b5067e0d48157033e2254043800b0c86068c30b86370ee61dac673882d289e19f48de92cb0b2a0c3c20885c283534eb40cfc60b033e16340d4800b20fa489413841a99e66067e04388950016063433582f701ba055c30b86350eda1b9c36a8003033e42ec0d491f9035a03649dc952102dd06b617b93b919062f520d4c2f715b606a46419476833f055c00180dd0c2e18d444a808700160bdc335818d0eda06dc0d6819f0f521b9c36a91f901b21a440b78137037254941808bb304b6029c449840b204a488a0dcc0870016063433582f70ee619f43b6875102ae50245ea8c8317922bc460041b78dce221437386d523f203640b7813717ae35f49498d510422299a0cfc00b031a19ac17b86170c6a1db436a819f0d2203648fc81ad835a2b6a0cfcba324890376043819f05ee03720d6cadd19062b820d4caed19062bba0cfc5890c164ac42fd94ee832f32b4ac08bbc810f037478a8086832b000c9cf4087936622540ab89b70d664da41888fc880e702240458871010d014609286a2808b18ec3b591bd0ee619f43b6875100a20114039415d8cce56120abc89500bd055603e8a3a829f160c670414d843254e20a1c089233105064068008827b16240a4413b8952289a09cd0d720de045c78940e184c60382001c2cd000504765e38208812f025c0384107991231fa07cca3b195601f44da40f780023a6c08a8f8a81d7053c1d18eb081cf03ec7cd40e188b6402c77b811520b5037644a800a81af0c4c80c40b78c5a07bc22940958c6a1db439d92ff259e33da043c57d00ee08b474f802a810b13b429440739a0e379c7ab8bd680a31d1c61840459bce506c4ff8a35291228f2017cb810a962df2011c977095a2ef2001c02f0046074c00194ef0bf622543db8087135d00be16c82df0006008c0e9889500161faca77860309d6162465c87b728020c5416e821d005e3e74022805114d2273ca5f8cc300fa3f0a028c91900a201cc4b68b8d171205e47b7407380e60a1c06e89c90dd62712039c9f501ba2522028cb2112fe149c3e3404580161fac50e8c5918be2cdc6338b35175500be0e987f303ba0b1c0398c850fcd008e16c80230006014416f87eb0016160c3208b1d17e1008e02882d9062a000c16f80950046162c34a80e10ce9008e04a802f012a008c16f8b5e8047000c16c831500a2008c16f80950c1a0bec0a580d7010a133416e80e7050e03ac0bb8045016e12bc25d91f501f6333a05bc8591fb6108423f8ea706ce499c9a880b70ad620d40ba40eb850e187419186e50f261bd424486e11d0e0ac407b84b481cf025416f8bd881c309c458e4023812a008a06ec17906461bcc37386792b01035e16e82df1232025600180510cce0b640058641208e000c02882d90016160c3208b1d010a0b74671809501ae2e144718b8b12de3ddc84040d781ba035c07088231296271c84092650eda3b1c3bb40e19046270a06bc8bb1262035c49c40dd91da30045fc89810a8e205a04ac00300a20b6400585830c822c7435982d905be0b740018051010a002c2c18641163a338c595809481af42042a3876d1cd656d2068c25b2251025604a88d71632257c58d81790a8e315204ac00b0b06199c04a80d125e205e44be90810eda1dac3bb873b237a1be478c842112ea3e2475340d1904625ea04ac8b5095a239a042c08505b20b7c61a408585b230dc16c800300a2021434a93c0810b000c02882d9001619042c18b1d04720b64001805105ba002c3208583163a338c5cd88ef24d614bc75b8137010a02544c4899117be151c79a898a812b0b640018051001619042c18b9b163a49ac75b83150c1a05440aa815710b20a8c80688810001021609b8c3917be0532028c2d905be386416c8cb100060144408820b05be0b6404280951a5a2fb45bc8c490c3a46d437486ed0dc21e2ca8c80cb84ae467204ac08500060144408820b05b202540658bef0f762dea065c2d900060144408820b010a02548e092070eee1be405fc24d064102566258ba1165a18445bf408fa51e1ba2042c2df19d201440018811042e082c17c82d905ba09ac25c808520b2307497887bb02fe23b2042d0510efe12bc4c28acd03ae521c160405185b232c416f8ce926e2052c16c82dd011e4fc431c876d0ed61ddc37386dd0df2025404280bf019634ac5f78a4d00a22dea065c2dd05b2052c9f886390eda1dac36e80850eee1be4190824d238102fe9f886390eee1be4191876d0dce05fc26888c711da238c0288938810b1b9c0428c1f18962e844788b2d094a1dfc29782871d6e4c74052c0bf09690216373808520a22b34254843f164a0f2c5cc4095a7e218e43bb86f90dfe30b41918321012a0974524409593425112047d37105f60b6400182dd29ee365c2d384fb176e378442094070a7a183c14786390ed61ddc36e86f9010a0c8c190817704b6175c1db8209054a2a8a042cb65160a12a460d4051977e4992025d2bf14c5008e16f936c80070b7416f82d90006074c011800b0096353c49e8c631722355430e8c0900a234c48ce945b0f061e2c0bc86e70df2272c1ca82fb10762992028cc0917221874279825914ca0e5437486ed0dc21e2c74e9519292e373468d404b85b2008c005800305be1fac04280510b5e34c473a8087009603aa043c1d30c1a))) (q (q (ReplayFast.packedGroup 6 0x4ec51840dd83420374133805c835b18ac231860126a5037606e81a105460a8206ec1a10c660a9c25781b904e606b424a81d301b906e60d08bb3212606e2153c7a924460c6c5d982e104e611fc06e86d10fed0a8e13980dd035a1ea40e9841b110d0a8602e81a084df0b84320858b04de19a417b818d065e17b478780a104da0224974429fa27627fa0dcc1b915c10a2e8bd8525227109f61168c9a8343141400181a084874b3c7ba87388343008c0d7939f053e4e7c1458023035e09f42a882a10342498c5a541a18a8e017c12181a119790a8613e939f0516008c391854700be06bc931822d16910a2e01181af273e0a2c14fd26309550a2e01181af05164e7c2e8855124ca26cc18e800b004642540d0c667046606846cb85a709f607d4a73429d850229fa145c4ad05150a662c1938485170a2c14c85510a8e264c02f89c7045a273214cc953051f10ec011428b8c22008c0d7828b00be472427789b0851709f401181af24ca1544145926312c225a4116896a851725344ab822d12b109f601181af043717449cf41538eda1ddc36a86e70df2007201cc20b0511008e01c80030436054c00c8023273e4dac4db8a7d0eee1be43b686e70daa267c00e8bbc8437000c9cf8153003209f4256821a85131644acb421b936e25dc3089189060e086a13ec02326d509e654f8271a276284a128c20b2941054e9b88153008a1c8c00180230d664dac9cf86170c6e1dac3bb86dd0df226dc13f9467047309248f641538472054a121c5550a8e002c2c18243029e1d2a121c00318422b245a48c6d023603a4513859103661de211cc5550046002c50b814f0e35054e0a989b68467160c14c41538046002c2c1866704662c3c371859102a629f43bb86f90eda1b9c36a8003273e324c5088943003a27f2119ca7d0ed646f43b686e70e76008c0058583008a12b41e486e30b2203a43a590010bc6278c10582ed12ed00be00c802e845b160c752402380464dc20d8c35d18f102f62d188fa80730114857402385a200e4022872305c201141198023215e000c9cf85d1036206d435993690c2e09fc2778637208a29ac9d9876d0ee612143a887630cfa02f41a186730e261aec2ca89b6804701148578233032a44ec001822d0d66185c31b90450eda1dcc3ee86e70cfa0bd4161820b004656044db4233807226ca116c2e1000600e49f886350eda1b54119822d008a42bc4d98145136e4f441f78900846701148578039000626cc4db939f212a1acc9e88145102a0fbc4cf422d911623448fc88e0842b09cc12080a083b34b0c56b40398cd6011413a803900be160c0a485d50b4e07620eec6331936155483341d98c66313c753403984ea07646d18ed302360b8402180392a2a08242d38f0283b30b840018045136e42bc30881dd0465075e31085a08043004c01041098cd62e9a073c0032b1102563fe82c0804300840844093829619da03ec6190aed00e601c8da31b0e09d47698d91041100e69b881d70b2209d43348003008a0854210847308ca2414049810d215e10849f886350eda1cec01c81d906b601f45158a3f111101f6337807d11aa2a0c0738ae4807310841cb84cd0c6a1db43a880ed012a08b43ee8001146e413c01c8c5d28e108b6649810f28ae2b6a10ac2e1008a42bc9f886350eda1cec001822d047219bc10a4239959e2c0c7c48abe845b000c11693f104671f744f49045273d08b600181dc842b297410a8a2483af075c9b842159f1228aa0eecc93273d075e13a946b03ad01f6337807c83b341547708d4683af01143a58003215e4e7c84a913b132a05120e9c7a91f4202820e8c61716c107062ca8fc6837344ec51e41a18842415a0cfc35d190101f64ae807d159d03760cf81ac808b011412c8087810e0114316940309e6037444a81a1281207bc9ec853f25b20ecca1e41a1912a021c022862d280603740f7940927b209dc39492d906d209ec78e41418fde17ca022c1a1008a070417e80dd0c66050433681d0828306840e081b9112a01143d1846d03b5011606e8045280209440eb404581ba055c0a08895008905060d081b906ca0704a77889529f2180c2fa93ad0c1622841068140837318cc0d081b9090507462b793ac81c7022c07141a183b24ca40e081d905fa16340d081d1112a16bc001836503a65204ac681a9101a22841ef83bb07620efc26d88070812227a0ecc89501ba06840ebc1570089074e23981d18c6607440dc847e83a3068444a81c101ba000c0ab80450b1a146c0e891eb08d254048e1870309ca2fac24341d185fa1634450931b24ae15bc23484e503a2146427c880d0116090a0e8cb71258205d20d0c895038203743198589033a53bca00813d0842199c1b1836509f2096c2e993ef080e06847ed948708ca05dc30f90be8397045483041c589ea16142bf85a92a71070606e81c50c3e055c0e086370ed646f44db936b13664254a448022838b070444a81c48383070444a8442838303740018157112a06e40e080ed26d64da44d990950b2619ec13185af0fba414a0e2d37126d226cc84a81d914d507069b885890c16000c06e8a6b05fe05720dfc00f10a506e616a8086836f4874409419fa38641cc0cf41ad831a0bdc78b41a98c1614542fd8656834704ac721419f831a130444140dd85a2021e0cf8627033e021c44a800b05ee) (ReplayFast.packedGroup 6 0x492c436823b01c62f7210bc20d0006085c4508290842f180c312801303860694393853b069a4b6444f84c904120e1c2378070830b0b5c001937105fa190c30485871e6608341ea862509f62adc24984af042e15ec2bf95a119ce189ca27859109c20d5430e865b0c0e1e1c0c2867d004a070c161877d0aa61c6463a84772861085e2c3800305fa190c10b81850012073424f41858522034c99280c9030a4f8a24fc2fd0022022c14882450c0e1c6424a8170892708349b8849f113e09ba1ead37109260f54137849f839a070c04a426f8b0e0bf4122877d011609ba1eac20d0006096c1ea84352b42339c31382c5289e4ebc30e827f0b3213b42a285e687ab12641ea889e892712bc246d5a119ce189ca2793af0a8a20fc87e87830f161cec37c8ee107de328460c84d51f3d122e09d93711d2e190c9d64481835e055a236c2632769118e47d899701b62aca22fc133032507160e28ee488b7193417e80892b72206a1cac25b0416062217ac60b05e90c7e30e8394859b361c42842b3a19e2afa09cc3f90141027e1598370810b04e404f808485670eeca0041898b1641aa042c0850006062455e8b01272a2c1c0ce800312b506260c4817f0006084c2a48ad68427000c559418983ee000c10994010311084e16b93fb03e5062656c8add0a9a2aca09cc003010a2b7a04fc00308e20b12042c00315c2000c319809f03ee02140ab801905ce2fcc09c8a7b15ee155455d847313422bca09cc00302ae2fcc00c81e10a8e29e430891b90ed61b7410940858c22000c04f81fb03fe07dc0f086370ee61d0c0c482d505720af40bf8ceb15b6225409c8aa5010a16442cc8aab0b0617543338a928273000c30886370ee61d0c6758adb112a04e446780850b22166446985830baa199c46441398006184431b87730e8633ac56d87770df21dd4399813929a20acc04285910b322a542c185d50bae199c2058a8d09ae19648f442b3912a2b5a0bfc00315b104e60bb831f02fe05e409c8f97161a3d0a0c4c6110c6e1dac36e81e1031229ec55395191521062600588950c2218dc3b586dd03c206245528a790427546454741898016078430886370ee61d0c3b591bd112a06242c180850b22175433382c4831318440c480850b322b720c4caa514f21cac57c409f83ee0b440c480dd008a027a06bc213059a035a0c4c2e300062b7a04fc2d105c6000c57b8afb14f2027c57c82b315f9027e0ff818905a203746c382e305c207ec0fb80030b72027c22d832d01ba2b1c0118bb31199062600182d101ba1fe457b81fb03ee017c929854f0b0619a455c8afd0f9a008c0c4818285675534547409f9b0e0784001809f1152011457c88cf14f2368c4ee8697022e18d43b586dd0565027e5838afb013e368ca009475021e2782159c2b3050e2a3a22dd0ed048e43a222ac6330032037417344519cde21c2224c0ff080e13a2222d30129dd110e02f86e28883462c456443d89e618943d6443b835e1bf221cc4170df910ce108872f115910be0e7804488570c1c2a3918904a61b8a211c019192510762e383e50acd0e561ca830f1d81105e0d78044882313ec6cb8ddf21f5072630e81c9055d102602f9424812f003c04b401d8df21b6c376801c87ff2afc6e28bba87fb18dc53e861319210fce3188a9a87b70f6c200845087d702ec07e43e3965227d21e7c3cf00f2162433383710ba60f4e200885287a3071c00443cf87a216241e783bb1dc90f462c483cf1dca13d43e043cfa6ae4f7c69b43cb82ea05c4063955a8793037400542f187d64c247e941898cd2062417842df883a0b7a1e2c003058909462f1825113c50ef60bb94d0876f4c0472240e58b1232e4a00804901c90e0e0d98382876721bc1c6439383660a0443343899b0611346ae438380062a021bec3e31c9d0dbe1d5839f1e750d96645819f18dd0c7e7cb831f022e3cda1b1d49322850d661c98391013621321a9c3fb0b690d3e2628542869b101c3af434b80321b8a189c3d50931006e00d8f6b0b32222a17fc2fd1be90bee1fd8c4685f34b541a7839106a2126217ac6410b0a18ba178d00305bd083e10793ea85df089c8a642e990be51cc28942df8b0620ac2e942dd89de165437d42cd80020c4c1149028851b13ec43880a107fa150a0f5c28d03d50afe276883f057e4402163c75928350b060d9850a854f0d744c78cad193a104c258883e85470b140d9813a836306c465242a18caa15ea0f5c1c303d50a66438853a84fb42c456d426f842e02520dec641037908b61ae8c18832f1b5437381b881bb000c06e4095a90e025206ec0dd00be01bc0d08197045a09bc0d08197045a037428285550e961544170826717660c04a3d82f7031a119441386390eda1b5437381b917ad08b60d08197031a037402f855505ee18cc282822d053221642c1827d0f9a2f9a116c0dd0aa22b742a882a116b9065e06e805f00de06840cb822d2a2a20bc415422da04e03720cbc0dd00be151c2aa806f032e19a413a822d120a400c151419781ba15445628551032e4e344ef4197832e289a151ca23167e4e3455d42a18aa24e3451c41d3818a50c20dcc8ad1c2a54920cbc4a91495037606e944f0372037453e876b0dba1db437381d30c4e12a40cb8bbd061e2d0a0e9ca7d0ed61b743b686e716aa2f3c1878b432b0106e606e82c48277)) (q (ReplayFast.packedGroup 6 0x342c1e38cae81d714142dc817c80c7133475e90111fe6407408b80eb03e5014e2668231009603a416783c5070e119c27c84f3079614440df885f0bea13dca57860b0bf6180c19c802d009e027c1ea91eb0c661414029806301ee3bf40898ed481ef04640e54063899a1414118804b01d206fc16783c5070e18cc23384f909e60f2c288885f09ee52bc8f5860b0bf6180c2fa8339005a013c04f83d500a616e4031811907461c7c07b4063813e13342828231009603a40df82cf078a0e1c319846709f213cc1e5851110be13dca5791eb0c1617ec30185f5067200b402783d500a6018c291814702261f5477a41478faa3b2a031c1bf0bea000c1e5860b0bf6180c19c91eb09e60f1402583091115014e09d81f300a6018c1ba8933124a0f1c48340639d523bf478881591c960884113821d1e55014e2dc806307460f8407580531f6d03ae586814b028e03aa1f0cf9502b239046a941f391fa23fc1e388f880c70f840f9806302fa41820f9c17d2205018e22680630d0a1a3434f872107d6156415481e703e643721f0cfb31f5e11347c543d5914a04ec7f2853707aa442c7f090a907c244ba1eac3d5089a3f74882912d07c3056458643d59f36419483781592131027e1c38467037e17d400183cb0c1617ec3018339009e00b48f584f7295e13cc42f823107be18cc1e282cf01d2012c28284cd07b60f5482691a9220e466c7ef88a5013e42921edc4671ce50f562dc83db07c2052c1ea83a321fe410c0ac8fd887c30f841d18fcf0d8e157a1f0d0ff207642721edceff1ebe3afc7a98eab1dae044c04fc44d013d0f56076846300021c7c75f43cb8b12199c28d9331079608042ea841f046216da1e5c0e90cce012c2744387837e0e1a1e2c2e108ea08c416a88b0870f067453543839c661452167c1bf0b12182c1028515280217ec30185f500920ce20dfc0e90cce012c21084e881d308c42c48667037e03a409e84070b6e500c27981f527fe0b3c04e84ca837f199c2c484d90ba6101c2ee8201037e26ea167d4550e2e1e32025c6670b12138c2ee8201009504260fb8276809716243058667009653bc23a84e309ba17ec2ee81090162063c02594ef0bf6199c2c493d708ce11c427184dd0bba182c084838304b64df42c894011ba2500c42f860102c6126c1678cd30c464ee412e93c0859f0c5463887c9059d0e0e16b804a835318649ea404b8096061c022936c80971624333804b066a06a4058818f02c653bc30084dd09360cc602293b08097012c333832d0662294a025d403027a08c42c4819d0096063a118c667112a182c3f883cf04610df61c18b8286df2f041fa43579ff2148c7f4428b9f76196414543558d3a0f2a17cc04307950b3e6a6836f22f20e8c79f42c588e200220bdc4f30a264a2c0bd42bf8c26129c29441df805200540ef42a79fc64d340bd805524e90a8e183834a85233a74989925e84bb0c2c9ea421788c24f32106cd91065e1a720edc48507c10536424814c83af02ec22684b7059d073693d927906f904ae095950283330664ad4892e8333151c615413b92062472072c3f1289200ea04fc1590d6e543a01bce3d006d021e6e18dc10cad0026043862700060b14004813b0e2a027cad082210546513c12e93b4813f000c16280870c4e0024110809f039a33a204fc00902761c5404386270332075c1318ce704b619840ed94ef2802027c27b80e506d1076e004813b0e2a021c313819903ae098c673858904b619842ea859100060b140d78779289d066609d8715060606620ebc003058a04ec38a80870c4e00247138321035e1bcc44a86e7105a497c0cc41a58c420c2c2cc93d4810f021c00c81a4810f000c1628087034b0b5c674408780120884319808682770024110813b0c66000c16281d70032021e0d2819922761db4ad086d51f1a021a0ebc003058a0024110813b01ba189cad081cdaaa6021a0e1c41724c50616108813f8b2a0bb42b486ed0bbe1e2c965413b85c633a2004c00902760b8c67482d101ba0612004c009027604fc0d2876d0e2a33a49b882fd0332513c18384c702ee065c1e241a58c7633a209fc13f19d1061621795a0827f006431381991656513a004c0090275038e3c18177032d015e035805680134eb42458ce7030a20b400493af05ae189ca279371114208340718c7503b656842a2813f0e86075a09fc61d0f0e4b2c187830b1735038e1cb8009030a16bc6f382d726e220b4450944f275e10a4278854d01c610fc09f95a1091a0afc257841324ce263c609413f872e10a4001858d2652073c35c89bb08de46b4024950117ba36d4452840c81c74ebc2a6839705f2038c2c69329039e26ec024879e81c70e5cad08367054e1bec8ca841319410026312818500123c0c27f8dd48013061416b800326e2038ca4380090c0a57641488499034a0f6a004d37105ae06140719487041a1894304813f0012073478f4009827e4dc416b818501c6083412c86250006190c304882d2b42339c31382c5289e13bc30e827f0b2a070c3038009086a022c3b186ab04761d6c3c1875304b6171ca0f865b28e2133c1f28c1e8387521c30084fd0f5e126404583ed07b5038e10b80e3027f070c4df40e3841a189430480e309fa0d5c09f802b10b6022c11d889f2afa100c0fd853c81c70bf432186070012125404581cd203e) (q (ReplayFast.packedGroup 6 0x1149d5939f15ba1dcc33e801915b64ff49f4840b095e0cf445084f30a260e0c0e38140867b228432684e9031207e424c81f709a50a7e0d8804484bf08c45e8422b845627ea118c29f151108ae0018bb918ee2eec2118a86836306bc0d886cf0462082c12f822a846300640d781b10eba54e42c8825f0b8906c68f9876f06c60a520c4c4f326a24e3a05bc4b108c6199c00c81b10c8202dc1fe876d0daa1b9c10981b300462884135832f05fa1e8c0c485ed04163c3c5d888ad2526036409b83468363118c0d884b500062afc118876d0ea21b9c56d82d12a0a2a6c4ea8ab5067a2a1a25ac1b10962118c0d99505144106c6282801907fa1db43b9873b0e8631ec82a83650e76006482a81b10032167c6758255069512c60018ab300323204a458bb088c700640d784b508c612c43b683fc88c712d40d780190006118c25c8a21227621aa25cc641065e09ac25bce5f03ee0d7a231c4b50222000c23181af0032000c1fe876d26821aba25ac1af016e0064258876d067112c639d8fff18f512aeaca8cfa89532acc1ae8ac0894f1364004449f83661fb49bf449580964eda249c003158512365768a472276348a02bc08b00ad122e16880dc890315442e8447b80064eaa23bd28f0de911be23a800888af115ca15446b844a08a4888422788d6089c1148e3a88d738141128e08889f192c329833b0f01104ea1880ec842f04941da8461042e009c70384118c1211fa152c745054a37b210bc3b5042d00de08c8036819f0494067863d0175033e0928781019d00de0ac8d530d0e1a2c92886bd006d03a65e0801901d110362f2844e88134794057884c880f187476443ffa596038e071945a87eb098c0d243f180062a7a1f6c003158102562c884af02ee096c281804d85fa09bc026809487d715441e543e180ee01e404e846a87bf3f3429e43db88ca0022067d42b019e181a1eace87032e1b7a0b6d4df1b7636d4839816c879f15142a48c7c8797000c56e402f805e15441e58b30805f0f3c01780fb1a190f3e2a3854b005e0f2e07d8b72878f3304acf95a48333066449a892b078b154467d4389a0be3bec08a900e870f19842c5935486fb27b406e89f486e32b6c02f8ffe837b0bf40de4369876e01121b1c5e1003218da029c61723e61dbc9bf84810c6d011e461858b0c12011c19782fd0a0a23ec2d183671aea010c87c40478b16198c14982e305ae09ac1ec85dd08ce14141b388fb0b4603b43048191062a45d481a854906c639944458053008d0d8e1fd8d7519ca55c429883b283af13cc0eb40178ac2017c00b41f18b4e07c20a3c5610811050e17e8142819f033c0a34021804a0082039c58700e50146028848282831ff40a043578616404a0d5c58303550cf67a5830704224aec25794e3026e15b424e43098d9a54e410591b085cf0c1c12842778c2e4ed418581af04ed0b1e59e8c7705ae31fc00c82c718fa0a4c21782d105ce4f640228591035e0cf4118948b0ee619f4184433d982e28941ff89f928350b9e00c82c718fa0b9c1fe4339803218ea173c76d0ee61b5433e82e7061300645dd8b9713f6098ca0d81130b224f645da42e7882e3712167c41729150b1e16b82b7833a012c46c427782ae4f0a118c01914f908367438c7083e71b9c60741cb8c4216640e541f18cc211ec2c1937683c718942c28ab702f5075e31282770a2d072e18582c6837f18dc3b687730d9a19f40cdd1b103e2506a0bec30f030904f627183628277408c39c811fa37a0c447c941138b32152c9e9410b9b0a03de740839d1cf503ae7f6804481d32f040d090b68177000c173409f8a96153c63e409386fa27d203ec5030129018e233800880a7169c208404f80960022023c5cd084e10841068071008e004c646404b80c604f42108053280613cc99883b1009617dc0fa853e8097012c0278063084204f433384e9097a3b3c4294063809e162495683cf093212f4767866710a613641b84053809e012c11885890cce13a425e93ee809f06fc1c380eb0b120e1c02794ef079606fc0498053078a08c41ef838301760da419e807d00c6119c31982cf01d2012c28285b900062dc404f80f70ab21d24917882907463afc76192431d5d03de291837506ae401c75a811711f5027e63883a31d7e3ad429180f681270b5c0cd4053837e0e1c1e5804b01d20b3c1e2846704620f7c8f580bb013e014c06c864924361cf40b78003012626e205dd1eb07b5027e03182cf01d20e24029c1bf070e0f2c2c4804f0706014a03ec06306e61624027838304620f2c1ef838708ce0f1416781bf01d2012c30584cd023e03ac04f8369067a044c05d88a500fa04ec0f9810b235104ee1ba8925094a241a085c44d214902ee8f58467021618a476c407d914a04ec48f892123523d8485280310176075c03e81e31c41044e8f5811f07be413431e8339028e22940894147856e042a089c537027503ae2c482a680c716241c381bf054e018a04fc3cb078a06fc0018b7080c70b3c1c384670cce16240df8d351af2013c1c183cb00a7182c1b4800305ae18f4aaf404f87960e1c23383c5037e47ac02782d70215013e04f83cb070e182c2fd8603037e17d419c804f23d613dca5784f308ce217c28884f90c660f1416780e9009608c426683d500a6000403180eb1d863abc22680f70a461f5475a40f79a22) (ReplayFast.packedGroup 6 0x320400e8017167a03ec14280b7a83e5254957404d8b0e31ea00ec2e3002f31fc00e800300be005c63b83c906721db439d804d15b612a482a404d98fe007400b8c77009a02dc02f85d12276288430881af18ee0f2419c87730cfa1db43a8873b00be31ec82a8c692a920fa463e8e0b251902de02f828e809b31dc1e483390eda1cec02f8c9706ca415200bcc7f003a002400b850500be10e41634017809631f40018adb002e2afa00ecc7f053e1d2c1688c7f053e02dc3a583390eee1be463b8c7d0032000c00e822b157e2a6c1f9883722564f8462a83210b2212bc4ea817704b6140c0268ab48457320463f829f18ee02dc63e874b06721db4046801d0dce1b5400c82b70456283c1289189054600e427d820b0b220a8215bc74b01e60bf400c83390eda1b9c36a8bb10073131c0bb81b8803b31fc14f80b70e9600640018c7d18ee007415b899d129e260c4b9827923120a8c01c899a856f000c2568ab118ee0064147401d98fe0a7c05b874b06721ddc63b8c7d000608ac15b84ad05a62754512801d141d0b4e0468ab0856f2504046894e8567010ca818174816f0a7c75380b70e3509460018c7718fe27545128a23045610ac50740b798fe0a7c00482b306721dac8de876d0032000c2c18c77016e23ec0c38a2105fa0b4c6408c7717621b9c36a873b04a206e4079425189522a6c1f982510a1106e618381b885670ce43b68019000631dc3378ab2853f31fc282800305660aa41a3829f18fa0674163829f18fa012c43c429f86721dcc33e876d0d9a006414f8045035e066c15b434785660aa428282c718fe000c21789d4856f0b4454d42b3856e000c63f8c7d068e2cf41b18045035e185c31c831d0eda1ddc36a86f926fe0acc9f0436398fe000c1a38b3d18fa01140d781cf13aa289437e87790b7a4ed21a3cc7f00062cf41a3876d0daa0d8c02281af26fe21ea1b1cb3d008a06bc9bf8a9b15620bd42e5434798fe46e459e43418c3a0c3c0cb8b3a867b4c5ca404311835e09ba15fc0dd276d060e0c18d6d10b9071622281c484730ce4a36422d861609fc37c868104720c8208fc22d185e09c412c80f3a6d600246168c19023e0a1461a83390ee619f43b68751003203cc61982bf184e185400183111862552461b4311986e2a7c13882fd01e630cc08f8285186a0ce43b9867d0eda1b9c36a8019045a30bc42293bf18522e6ca4588ad035e0364161820b252604dc7d58346857f000c0798c331832047c1428c3506721dcc33e876d0dce006454f93c117be11945cd813718224a4c129881884e3047c16b8271185a03cc6198a13186a02341f84271823e0a1461a83390eda1b545cd800304e20112116c11f045a0b5c61a429b84164d12116c22d185a105c08f83390eda1b540018a9f1b8a2e6a116c22d186d0a1616b811e845b03cc6198279186a08b41628c1084f316642a284ed057e0924089422d89da03cc61985990509047e60c822d185e047c60880f3186630dc207854d196237ba138cf8d153d08d608f8c1101e630cc1168c2f0a9a2c9c31086370eda1cec60c8f89185a000c022843b153d08b608f8c1101e630cc11a8c3504f230b4116827114264d0c1f8427181e630cc13c8c2d023e304411a8c350aae2c9c30b8c19081e4bcc12d822d25fa06bc0d08c370c6e1dac8de800b04e212bc13793c084f30fc411a8c3501e62c9c619811f1822155c21c4235801209e40798c3308ea08d2142c6fb183109e613c800908ce078a13cc00304b2284c6188c3701e630cc5938a9f04fe2e6c6588184823f047c1628c34823f047c5938045035e000c9318a9e823f000c08f8a9e84e332c4909411f858a30d461680f318662c9c13f83c9186e047c61784fb0aa2185c31b876b0dba002423988ef062220dc9938591280e309a08fc0f31866154459386170c6e047c3b540f3801209e408d8c1101e630d40258c2d04e230bc116814481e7182413c804b185a09c461780030236069c54f8c1106ce08b423a80ed01e615248204279809630b45098003153e06cc13c8c3504e230bc16b8b2727021b6439f943708e2304213cc003185a09c4617854704f109c60018285186a00240258c2d153e09c40a7800b00be0ce43b6866f0236284a138c285186a00240258c2d1822155454f8271050a30d4004804b185a1554333826b046630dc618822d2b050a1600481f108e2000c23a846718620b5c4778c27164e03ec54f827f182218240258c2d18320d9c11684a51852190c08688670366284c19780ed01e63fc2141c1ff03ad08d661688ef08ce309c16b8b27021a03ec2388c110aa630446168367045a426a0c4cbbf26fd050611a80a7248a146a01fc03f02820ce43b686d5008a06bc040cdc5177900fe0a083390eda1b5402281af1b8a00fc004829500962ec45eb85e11d42020201fc03f0c5a3b940f783b1265500fe0a083390eda1b5402281af052a0a0c14285e305360e5c282862d0ea200640c493d903de08140048591265613341d883b5007e463c8d3856707de329a01fc33d1eca3d3c1f2803f06810cf60188363067a464a1b1c3e906830d04a05433d87ca1a2215cc61104c606fca128ada828300240a08003060213cc3168019057214ec2c886e315c105060018ae104b20114279860b0c5a4eac0a085852b9e0edc1eb83830f860f420a0c3390096))))) (q (q (q (ReplayFast.packedGroup 6 0x18c1d4805880c70e246b981191b79003e00780630f01007e30586090c1a376c0748dac801f027c04986530c96194430681ef153a0b54429800f003e01bcad3948101e2021a04fc0930bda17a4329860d013e02c40f782d5031e520405080ad871614fa04fc09303de4d8c05680090c96027c27440ad816a02b404e842c815b17b42f480ff069d027e04981ef0bda17a4748409381be02b40a8809f0c16194c32586090ca2183419583351ce2380413382d1035607ec10382e1012638d46c28919055604646ed8087018a537c20941678c1216bc6988e9282a3002406f860b0c12405c2348465040e07ec04f86091232361400b80bb0bd217c4329864b0ca20c5c1648151010e04647008461247e51e20a8c60b0c1218341b681071cf5027e06f809f19f2054411c87730cfa059c0fd8e3504b6095c8924167813e182c676415181be02b6305860907b6019204fc0df015a0f6c04f40ad8bda037c0a8865110a202b40fd8e351e02059a056c60b01be02b430985ed0ca2054412d85790b2218d43b9867d15e902b62f680df02a2194442885610896151c0e58e9306a616d4723840508023a2c3ab8e811d120d1405687050d320f341f38dab045e06da056ce811d1654f4425839728f239ec02481230159072e2a381fb04ae38d20dbc48b06c1054606f805f0b5e379c74940df840e07ec031827502a2037c3c081b71c6a17bc4298801041a4ad415d82551ce106de0fd860902a2037c67d81b70396359401981e510a6083626284051bc907962258e250e620e8c43483d31c51072e13a80630c12054467d87810a46072c15d846104aa399a0e7cd77080a36220e5c1fb0be217a413a80630f020c5c16441b78356080470185230a42383c70b840510a506ae1008e1282a309d403181fb0f02006471a81510b9a059e12b8e9282a337941ed8e8b1b0a005ca3c8d5f074e39ea09dc3ab1cf1037e135860b0c12183403783810fbe384a031c469001101666ad805b1ac10076135858707c20b5400e805903f617c42f486530c1a0b24062943104d2037a02cc3e10c1617a42f886090f42018c0fd82c900b211940328e7104aa38d200ec2d504d6161c1f085ed0ca600740c587a100c62144117817303f6037e2f485f1059206dc42b80cc80c717a455b401d84d6161c1f085ed0bd2194c0ba881b045e21440f7828c802f000c00e8016809b186c1878764802f2ec409d8063002e3204559800918220c1c2338c7108ea23ec16b80df18ee013463e8b3d279232045598009002e265c59e8a21016e3c2c63d404d8012005c640846718e2186c1838ab30cc6013406881b302a209ac51041518012005c640846718e2186c5598663009a17742ea84e30b2219743c1871b032e0bf4510413b80c604ec06f80f28277005c16b8c81002e2acc004899915ce0a12031c06318f1042613f82970daa030a06fc0170c4a0024233804d269a04247f140d19ff603448b540c38dbe1e0c06591ec80c7320403181ab00060832031c1ab00c6000c54340638356059c0268063009e31f42cc80df080e1e0c3c580030dce1be44ea821329a2073c9b2815105fa253a031c30f050e06ac0b38619002e31dc061806318e2000c23789d511f60f6407d85910562525498240c389da0c3c30c8c7d079e166406f8c8f05b637bc203878303ca2c5c09d8343018601040e5406380c6005a0d5c017035608ac23788fb05420c3c74386df0d021b9c3c58e3904a64c12115c167144206ac451822b18fa1664154851d10fe0bf402680170c12198c0de91fb0b5e0b8c3e88e748457005c304846f05c60f6447d8b970b2251645738873034e25ca0d5c017082a059c0d58c7d0456005c30c82d708de0b8c1ec88fb16461f442c8945b260a1b2c0bb878312c6094617e81968457123c00b41ab82ce28842cc85b90a3a013400b860903561c6c17e81bd0cae16bc73a82d7002e0b8c3e841ab802e198c46c80170cca198c327887f10fa038e2cc861901c5059e11581ab18fa059c00b82c71ad20a0420a424384c647fa115c00302ce08361288a6e8357059c00b82d7000611bc47d82e30442013c63b822b14dd059e0b3828f035631da0e5c3ef23e106ae00182a90442005c23788fb05c608ac54d4167851e31dc0018017061611bc47d8167233a1e0c3c286d50dc24e040048467041a2a1a0b3c1670006005c1478c77039631f4330830b0c3201342c885210baa096c19086f30dea1b5437093812a322a1a0b3c003002e0a3c63b81cb18fa198418e84ed05520884026849f048616442cf85d515b6059c2c8851d062a06ac0fd828a84870a3c63b84ed093e000c1858619233a4f54121878304461b9cac08a86839715140e5428f8c32013c63e8599051e098c12e428f809e31f414786810f16037c00e8b96851f005c109801d051e23ec14f82a180c631c214fc27f05521f44993428f88de005a109c01700060b8c54d404d8426013463b801d051e195432686471bba09c2147c6550c8e013463b864d1bba288464086550c8e013463b801727ae31f42c28263058e4e4463d428588ea23ea026c04d1901038e18380e32911094616b8016809b013400e801705ae11bc47d822b802e28840048285167a06cc233874d01f631c2026c04d001102de07d80b6809b005c16b8655002e191c7fb8c7d009a119c23a8c7111f6) (ReplayFast.packedGroup 6 0x137c271843108f20fdc3ab40b98c12120c23f84d90ead02c630481250d91024669d8d00804b00947384055801e0822020c12b1ae601046b14025801e092c72f401f8bda17a43048651004a015400f875503ee14fc0488cfb01420fec623802503ee17a42f68055003e14fc304809119f616bc050c7310fb1024601281f70bd217b402a801f0a7e1d54007809100be16bcade8e34813f0e5c1b340918bda194417d8578804b0094784809e804b00941da8090813f00941da81f70bda17a429f8e3504ae0d4c74940918bda17a4a0e4025802e042c012800f096d018671a82d505c2095418c8e70804b00941fb80170bd60ea403081f71aca085c04882d505c2095418c8d6e8123005c30586090c1a226c24184e300b21d1415280ed018e050c2164025802e182c2f586091ae639ec0308025042e0b846ec889b0906045c2718dfc80c3182c2f685e90c1201940fb853a804b005c30585eb0c1239ec0fb82171bb2009444d813d022e37f2012ce2305aa095418c8e62803f182c75d401d81520282007c00f003a005c00f802500c2024404f840504ca081c6b984c50169027e0fd809100c2007430585ed0bd2182429f80650b9a02c4030801d0c16182404880650b9a009400b839f040e35fa048c025013d018610380250bda194403080910af23614012800f003a377c6bb80170c160d9c0724091804a017c6c24061804a0074305860906ce041c6b940258c1600741b3800f0122377c03080170c1202e40888479099a009415a80f7075602d473c4025803a02e400780911bbe009432586090ca209ac13a8d351b2e037c51d40f79d123a2c0e68e7a8123007403bc0170c16016e1b3806101fe03da012c01d002e003c30585ed0bd21834110802503be080c9d481f5279e0e44085402584420074007802500b6081c03b8e2f002a04ec0488d568277007400780771c5e00541d7801702760ea40488daa827702446d2412b806a00cc7064077840e007400b807728ea042e08580ff81ca1ac46bb40e587360e8c6b940779b56369c1d18d5680b7081c072802500b6088400e801700ee35fc73f83a31d150396012805b0442007400b869d00ee191205cc01d001e104203bc0a7003a003c304923d088e005471f847f003a003c32586091929016e00e860b1b52016c1b38da480b7007400b83a51b550096110801d002e182c03b802500b60d9c10380b5027635ca05ac3a9074a35fa058c0170c1639fc1d295ba80b7007400b860b0bda17a430480b100b639dc1d48d7703fa14fc65f402580ee009474080b1803e1312012c01d002e003c30586530c123a2c1b38e7b074e041c6c28025004501de00e801700ee0e8c1ce805b1cf501de03b809e815b005c3058e8b01370e64ae14077803a005c305839b073e01dc03dc3671cf101de00e801707360dcc03d800f0c1617b42f486530c12183405a805b1ae638340fe84790256138c29f8e231b7a05d46fe852302b2251a02dc01d2b6d00960d1847e803f17bc1bf401d803a01dc03781fb1c6a093c724401d801e182c304860d00c600740fd82070162026c01280ed01d236cc6d78d59022e007c24b82551b710096031801d040e02c404d81fb072e003c304860d029600946b080ad019a356c02d80c702ca11f4a808d57099a02e46b980e51afd02b610381fb004a359400e80630162026c00785ed0bd2194c32586090c1a55dc0b89217015a029c6ad847d017213a407f834d014103fe30586090c1a47546bb852319f6332400c845501f62df205ccd650c1617b42f48609076a10840b38d76804b018c00e82070162026c10081fb001e194c30681511be237cc0ad80b9286205c401280fe82cf14fc291802f19f503fe12780ff1bed02e6007860908fa183490b803302960e5c32580c702ca54046c98dfd1e0e141c99b86871bfe494405c825500fe13a46fd8221016a1084195827a82b7194c6d7816f022a03346e3415180c60074058800f0ca6045c08c815102de03346d6415180c600740588117029608040fd8397001e18340568dc9006648e4343925102a2031c0b280ef1b1e004c03f82210fc608646e741519b96194c306943102e200941278dcf01ff08bc10c40ad8ca6183406681d28137003c329864b0ca218347008d85015a04646ed8087019a026a058c2070c1a003c329864b0ca202c40d58e011b0a03fc0a580ed02b6021a07fc0ff099a4262058c609123207ec30585ed0bd2194400c805f0f0209d4139819908a214ea04dc0c50825007605880630c96182419a80bb0e0e2f7400e806303f61c1c2f685e9013614fc1c287a08137182404d8cfb03f613341038201072e054427181b7031e059c6b285230a42073c6c488530b69063e70185230a42383c0c78e1682cf3c34347871d02cd06de71685230a4239fc746818f880a16da0b3c4190b723c220a8c397035636140b380330b72400c0f48e8a8137018c0fd8609066a02ec0bb825b00320ce471a87770df2095412b8327238230da00ec7a1013609ec18b801c81ff182423e40f18222194c32586511b0a38046d58541025a056404340df85aa002a04dc09b05bd024e2f7831280c711cc004400f801e037c04985ed0bd2118429f400f81be018c00780930be20cacacc40df80c607bc04940ad822e027e1038d8480c707ec04985ed0bd202b410a800e80b3)) (q (ReplayFast.packedGroup 6 0x35cc2268e6d0e121a94a6c8054804b182423c8025000a182423c860b06ce35cc083841f002e102c1b991d91bbe00c46cb8b6900be362a014c02d000e102c002800f0c1617a432586090ca21d5c1b983f7076a005c1b38d73020e00c42ea8d85005232fc229805e8063006419c870f075900b60078007000a192c3048651024a321c2308025090610942ea8d8500de394a012c0050c16108400b8367003b03fc6c24007800a003cae24005800e009400e85c1000a0d7a00fc2491c6d007602c801d0066007c0128005049238b46f9806900ce00c4016812d1b65019e03386850d3e092c70f87710c12183456e878105520aec6e5811712e21b1448c80fd0c2a030490740699be6005c2f682d105c2090401680670d1e1c7412692051c6e38c420c879b1c8e13349ff942c805b182c306802d006200d46d98e2310c603ba02cc025000a016419682490496387a02cc00500b238d409987810032571a02cc249004901560968d588077115469f4033804a00141248d64803f182c1cb801f2b62007400f8d7f074a361200fc01d0066007c73c80b51d1500ce404800500a9009600e800f1cb635ac01283ab1cbd009600e800f1cb635ac0028e1b002e00cc01280d9025a082430489190c1a232c007860b0bda06bc72f819900324ffc5b490ac804b00740078e5b1ad6001470d80330c1618243068db70076009402c8068804b003c6cf80250d0e4944305814b0b9e472c97582211caa39641a487370fae0864113403b801e007472d8d6b000a386c01d805980c6005a01dc00f1b6e00cc30586090c1a01a40078db7004a1a2c35e86850d5a1a7c01d8dd304aa394402c956d2a1e378c0b08df880b3003c0a586091232112c30a847d099a06046fc91bf02c20cb426e88f71bc63974259956a80770164007803b2aed00ce012868724a2003c0198db7023204546fc8dd30077487c01d406981d2397a02cc00f066e00ee12a8e5080670444007860b0c1a485c076814b0066367c01d85db1ca900ce088860d01da003ca178169018a37e408b8dd2804b003c305860d02023954012806700d200c40888db7242e176a012c00f0202395400fc60b013d001e002801d001e38b41248e5a800b00140fb800704423784784800f1cbe384c1118e48800f07dc0078005000e361c0828f090049001e00780050ca619440fb823d000e182c30480591f59001e00785ed0ca2397c12680071d2500160028d85001e007400f807b000a147432986511d16093474985351d0251e404181f700fd007e03d8005003e14d406f401f803a03c40f6807b000a1474305860d1d024e8ca3c80832aa2384c01980670d0a48bcab08e89003e091c72440f1800a3612041d4790786005a03fc2451c261e4401980671d1237a4942407b800a016e0078e5e800b07dc02d800f000a35ac00e8e5b0756005c28e8e091e1a1a34390812080b7003c0028d6b003a396c1d580170a3a194c30486510b76398429a8e57078607dc93f8e091e1a00cc343928124a21b0472c87911b3e091400f80f70376020c03f855102a9007e2ba85fc800b147400e805b000a16f42e08e8d0a6a007473f83a3002e0f0c00786530ca207dc078803324724a043438e8524a21e446d48245171e052c00f400580b6147400e807b072e09340fb81210a3a1d24396922f0d1e019c91c800501e2385c94185351c1d04862ae855b0c1a0024239845481e307dc708407b8c16005c05a83ab00f5016e00e860b00b6005c05a95b080b707bc306801d1afe170456e851d03c2182c02d947b01e22e0431c876b0dba092c9f940f181ba0024239878080b70e5c00e8d7f0b82003c30586530c121944306855d1a7a1d2491781f71ac60484a2f83b1048a35dc3c895611af501662f6865100320b3402f40418a8a0f1200fc0230c1208a451d401d8082007c007860b0c12183400e801700ca02cc10481ef03da016c07880ff07ee14d4095889b0f020164076842d0c1617b43048651015209b410c857b01ee017c4c6412b8c161824032853507ee02cc00b800f0bda194c328812d085210b423480a91bbe09140ba85790bfa008c07b898c81e3182c00e836680b7005c007860b0162049407f844f06d6496200ec04100de007c00786530ca203c41fd805b003a0912090cd630a0e35ca02dc05b1bc2016c078835307f61644020806f003e048400e80f6824301043058121003204ac09cca570aa2299a095c60b0c1247043fa80dd06fa0c3c50141218c1207843068a6913c207bc4fa827f07c62c4a085c063017503de00782271b3e36541118d9a81e3129c1da805b008201bc00f800f0bda17a432986090ca217bc29c80f1047a361c16a82bd256a106c23e40f1803e01041da805b0bd217b429c865101e237842bd40f1801e182c304805f0bfa3eb46988e611c2e088c726405b803e0152020c01f00b60e5c1da83bb008239ec6c28e8100ce1a1491780f1089639b2078c05b072e361400f83bb0082003c72f8e1300ce1a1491780250c1203dc26c847d09860f7409c80a901e208a46d540f7876a3a041dd8e7b067e0e5c747837b06f214742268ddb06a639f4050405b80b603960078e5f01bf0934749405b804a361400f800f020a0fec00b800f0c16082402d80298a6a4b9c014838e8167182427180b30242120a063c60909c6478a059c6090166) (q (ReplayFast.packedGroup 6 0x1db437386d5005e0bf401c8bcc803f01649d88cdf14fa1ddc37c876d0dce007c0018031005e2a8403182fd0b0e019c53b93651515019e0308cdf000600c455093b104f22a2c57582a300cb07bc2c8954480c700c40018aa1276229f43bb86f913b6098c6eb8a8a80c3337c02a8031187e01649d88be1060e028a02cd3b100aa00c400c8551187e2dac66f861706160164520805b88ee4f8202cd3b1003201542a88b6b00062ba40188c3f19be0c2c13f800f17c1007e0d7805500064ec466f8059003e2b4c2e893b6803f4ec430880190aa22dac574830b003e4dfa02cd3b100aa000c0188c3f09022a8202ac0312782336c19881af2762015402c8cdf00b6098c0d88ffb1629016e9d8842f13d60064a458a0080b310bc0018a7713b60ce400c876d0ee61b3433e84170335015666f93b1000601540e18aec80ab0c2c9d88617085e000c02a827713b64f8412e80450de616440d7830880ab4ec4217800304c6276c02980450f0a06bc8ce85bd0df901460188aa11b8a2e7a018c03100a2015468e8051006201641688b6a80b300bc0c6803100a22f840018ae92762337c30882f7061e065c9514055806232d4028c48b276100c6017803105ea0022018c0552762017c017842f0a0a000c66f82f700a2012c0c68aed148e34940188a7d0eda1b9c8c38e1505e5015600493b100be337c017800305ee19ac0c68c8315b60b3c5f14051a762017c66f8045035e124ca4584a2809b01141b48ee5038e0532024c61d061e3cbc0268d7d014a0ac201dc4f5038900de2c88599095500d6207801680671ddc37c876d0dce375c12394a080632f940258be0805f327c25689a8805b0aa40d08c2d00520aa40d08cf4805351941269414804b160c0a4401f8da61b548de86f31e421972007c54b0c22003c626801d049e023c71c401da7e62c4c36f859103e5003e007824f27e62c4c37085bd2415003e71c8a5f0dda16f43c580f4800f001c002c1a906421484002400784b6091c3198e39291a1ba40d786e127ea039a002c6f50dc24fca000c001001e192c32885d5000e00040728001000a0ee49d18f08800f001c00080050c16194c32586090ca21834091804308fe11849d180651d263a040568eeb0166021c0ba801a800f001c0008005001e182c32586090ca200742ea93a3004a00a4031800908ca00b40cc801f0062003c30586091ba6395c017851f19f500c6126801e805b0004072401f800200140078e6103fe007a014c0012746003c328864b0baa182c304801700ca3a2c04d8e80804b02bc26c91da803b001c00286090772116409a847e800f000400285ed0c12001c00e83c1017211fc0ff947f0811001e0148001000a17b42f4802d004a1d5c00381ff0a75001e0038001001e192c32885d90c1618240328e931cbe3a2c73d85bf115d00b6000800f000a0ee472b824d1d0500a61b98757000a1824014813508f900a61b98757004a192c274837300024e8c3ab800503fe028466480311bb611347474025800a192c304847f08f204c4274400180020014007864b0ca20f042ee860b0c1217b41df85e907721c441e38e5f03fe0d7a00ec1350009000600281350052005c00e8005001e182c329864b0c121944306820500860be41228bc1004a0dbc6d88db7045207fc0008087023a2632014c017003a0014007860b0bda194c3048651015604bc1028071012e010c0098049048a28ec07b821d0aea08fc41584510ffe322403280ad1ced0006328800f0ca60914305864b0c12021c6d88db71b7a0004283822914a90076002800f0ca6194400e812f040a00b40198029008609146d58e5f1c2608a451e40338c16183422a8cf48053001400e802d00d607fc014800f0bda17a43258651006617741dc853f0b6a16bc04993b8806747840024031800a3744002800f0c1617b42f4864b0c1219441e083b90bba1c441e3402d8b22470400281ff001e092c12a8e1a8053007426e8008803b1644329860d003a12bc01680d900661eac0188f6b02de1174014403180c600c2019c031003a0014037806d0f3500c600e84af0b22182c00b80310d06155c02f855503ba169c69f4031805a00742578591000a1eac09a80050ca6183417c8f6a805b00140168135000a194c306820505f2008a016c01d095e1644002860d078204d4341802d2ab60314014402d801e192c32885dd0c16194c3068db71b7e021c2e0803a8053001400785e90be248947ad844e804b0014306812901d9007600480050ca6192c27480af078204d410282b30045001e002860b0ed10016002801d0052001a00ec02d004a005cadb801c805b01dc012c0250c12001c22c84d908f10096016860b06ce001c01680c7002e00940028031075200cc700860b0c12005c64484cd07520e7401a800f0bd6192c328805b0baa3a042c882171bb6045c81d814b0046092c0fb91c100c202f44984033805a005c0128005000e00c41d480c71c0200b43048483025a005c0128005000e00c41d486530c961944043802d0c12120c0888479089617bc2f480510162005c0128005000e00c41d48d530d0a1a7ca6c8dda8063031c6fe85e90c1217bc01880510906387409680a91b7a00dc6d24031883e109c8318e7a805b001c002802988420022012cd81005a356c00380050c1200a46438111004a0e5c1da83bb1aee) (ReplayFast.packedGroup 6 0x28c37a876f06722a246c68a728147029405189d8814b141401483c9151200946eb40a380323184118409f87d6027c19c87770df2000c56e8ae1023e08c468989d8813f18cc05d850508e600a202dc2a9161e259a029c05b16560aa4005805b0616185c04f865d04ba20dc3c2826317a2000c217805313a1027e30b8591013e16f431b8777045a02860018a88813f185ca33933b0dea12bc3b787fd290e18dc2a88bd1299e03aa02dc61717b6016c2a8874e80b733d45ed83030c2e10bc02d8a3c8137099c1924093a3664c9a047c59506424f5437986f70bbe1d4433e841c810f32eca8084f500c5020e202807080ff3ba42488f4880fb128400b407b8ea21cec27781c120a900060008ba480ef00040de407180020eca036c00102b901ae00081a680d3000419740678002203a031c00101910186000833280b30004303405594fa074431b4029800618cc014800701750146185861126fe47e40da92af1d66529a014c0070052005c028805501b2155402c861114fa1db43b5873b0daa1b9c36e806123f2368454440618aaa29cc5a282970bc655ba02cc02916c2005c2aa86170c6e1db436a91f915c1015600080090342061c2aa800b00aa06f438194f1026e022c02c86170c6e1db43738f7b0342002c5ed85550c2e18dc3b591bd0eee0d5c8ce8061095e164403e4061845a4eaa02cc1a105fa15545398b6114fa1db436a86e703722c4202ac55500aa29cc5b08c9313d101562aa86170c6e1db43b5873b0dce1b7402a956f0bc632c412f8d99055d01562aa86170c6e1db4560866f144d0146003811e807746e411687768053001c0018c2d007629e40148afc807700ec3bb8b57045a33d2024c00315ad001e16c800705c2037467a80dd12220afc06e803b0eda1b54028814b0ed61b748de86e7090a00242668b5704fe01245e84051a16e076201dd2070fd1001e16c80dd15ad0016002800718510016171800480630a1c0be40078006001c9d5402f8b2a2b6a003c00708de001200ec54d002d001e0178007009e3352003c00719a600c4004802f003a337c0028cd519b6098c9c8846703c63362018c007003a337c66d8cd707ea2d4a017c009005e001400e81b319be336c23682d716a500be00e81b319be001401781f1179a532c66c402f800a00740d9802f08e2005ca1b8cd6805f1d0436d8dc51799007e13f830b0dad00760048a2f003a001c002847100024edc0028663005e06f417e831d003e19fc7fb401f802e337c00f830b16de2d1c16e8b6c803f005c66f801f00622dbc5a38b6d16c6154c207861b0ddd00c685d8cdf121a331405b8cd8803f119c002401d800a00bc0048663145e121c2fd958e800f0b5c002ccdf003e00c49d88059001601840038221007630fc5b5830b00c629f40288d1f0a9e005c0018ae9003a001468e802584b60092028d3b100c200c402c800b000e088400f803b16d62f841438c3f061653dc105926b05d9007600f93b1006201640058007044200ec0308c3f13422daa003c061000e2f84028801c800f00740308067000e014402a406780c24ec4018842f187d007603093b100620164005801f00762902003c3072762184400f802f000e522c8c493c3035e0e52003c05900c24ec4003842f16d5001e0188059003a019c9d8854f002e0c1c003406780c24ec4521842f1a3d0076183828100c24ec401880590016007ca7b820b29424624a4686e7035e1bcc0ab8dd714822dac124801c80c3000400f93b10062016400585830c8200bc004832f163a018450a8a0113b610ac6718a4280c30004030802f003e4ec40188059001619042c18009163a019c53b828715420cbc6718aeb00664202033c06100b24ec4018800b003e002433385830c2244ec0d993990aaa034400b814f188101869d8803100b2002c00f802f001219042c18b1d162a4e345454059a7620164030842308f5018600f804f00b201840338211276200640188c3f000646245744067803e12542514059800600bc03382fd179a2b4c9d883390eda006437386d500b200ba033ca01006228549d883390eee1be40344061a7620ce43bb86f9006201840338a15140201a66eb824d0545019e9d8833900c200bc00f80670076018c2c186410012108c58e93aa80cf01849d883390eee1be40188c4317c631845224063806230fc0018be115d20a040194061800200bc00f80611dce0cbc004406180c2000c5694061805e0bf49d883390eda1b9c36a801900b300c401c93c080a310bc9d8401fa7620144217801e80ab000c574401fa176007c66c93b72762007c02f8cdf284a00c400583390eda1d44123887680a34ec4018801f00160154030805100b228545228cdf0b2a0a8c5004059a76200c40468c3f00b23482028c06319be007c02a93b10062002c19c876d0daa01846e28be300be50949d88031003e002c19c876d0daa01846e2829300aa2804131805080c7105c9d8406180aa4ec4018801f00062a8456d89db00b3098c0a38cde80ab01540018aec80ab4ec400f805f0526123420b80312762007c00583390eda1b546e28be4803f000c00f8aed006231149d8805506722f94140803319bd015600f8b6f2762337c5958be4803f015401880f32762018402c801f2276337c53e8777045a018c4f58a012312094c1514063a762337c02c801f14fa)))) (q (q (ReplayFast.packedGroup 6 0x3a4232846708d21a742168029013e0fdc1fd82d102da06b404a801d114903a605382e10cd6063427487a905c6106c23f40a781b2063417b809b0d2219ac17082d106360cec0c182e3040e029c1fc8403097e11fc92283c281cf09d419240e59ece251477940df838e1f8206ec7250f0903460018aa6805b025401180a28033006401640178732005a064c39f002d031e1d08016818b0e9c00b40c18756005a05ec3a3002d02ee1d2801681730e6c00b40b78752005a05ac375002d02ce2a98016816312148e14005893a0012057c3d70009027625d800480d710fc00240558c860012029c09d0891014604d806a805b012456e8053005a0c7c02880ad05a20152056c243060e17840c24091812202b47e282231f9502b623582ee81574584863849122c502961ae801680670a0413f8032812344447db8225222d001e00380908147001c6794037800e00da050c00701f1027e00389188133001c1b74095800e33ea044c007020d0206003867880f7001c6674073800e4db2036c0071a61019600387ea80c3001ca61405f800e30d202bc007195501560038aac80a7001c54b4051800e2a02026c00715bd01260038d00808b001c5af403f800e28ea01dc0071a1100e60038a0a8067001c590402f800e2f62016c007161500a60038d048047152400b4019800e2c2c0178adc801f126c002400ba90e0012003c007085e0062003c02319ea002400380190072008c08f802d05fa2f44405828100660ce402a802900162d5c08d800f19e100ce3b68777032e1be41de402d800e008c001802d16ae00cc19c4019801200ec0018019007e0ce43b686d5082e528a01fc019007200ec0258d07008a2d840d786fd00be01344db82f500a609c200cc0390076006408f82d10091006601d804b003200fc2798050807f0c74005803b00a200fc9ec81ef103e5422028cde7061a110a00cc03b0096006401d8039009301140d7926311ca2c4200cc03b008a06bc01c86110032522c4ff81bf17ad00ee01c802319ea001c616804900762d5a024c3390eee1be400c8023000e30b401c8cf50006029412f400785a2001a01cc19500062b840048003009210bc4ec803915ba014456d8595028e110c12d826306022ecc08f4051800600e456e8049085e27642c282f504e2098c089817f269a06bc15c801914e6014c9d540498006008c56b40398046002402580488067008c67a80f315ae26b40a98bd0804700e401181a1006600241e4864100d2037411a8b45195232b430b855114fa1db43b586e70dba36845de40398072008c0d0803307920024320806901ba141411a8cb100a215442d58d8d1a0d014601180dd046a068401983c90012190403480550eda1dac3bb86e7237a1be42528321000a096c0288b6100a6341a028c1a100660f242c3861105ce4d2c8e484af062100e601181a100660f24004864100d2052c26680dd046a2c445ed8bd70c2e154431b876d0ed61b5436e80510141008e03683390eda1d4400c8039195232b40118c3d194d008e011859100ad008e01c806d195232b413c8ca500662ef419c876d0dce565c10580231c720fb2011c03300722ef465683390eda1b54183811f0156008c16581af0101015e01c806d195232b400c834b04964f4a01cc033013e0bf403683390eee1be43b687510032000c044862d094a0014004864301360cf408f807b0ba206bc051803917b630f45ea84fb03d6015c04a810300c601ca02bc3390ee619f412d8065224900e600c83390eda1b5437387770df201b404f80030066002404d811f00f6174405181af05fa0cf425280050c8602243b9867d115a00e406c80570b0e0b0c04a8061045e05d202bc3390ee619f43b6873b003200cc4508d0320aa0d6c1f7819f00ae170ca2885910131025603b826f08b6409203dc033013e0ce43b6806d0012026c08f84a5000a000c3bb86f90ed646f43b9867d00322b745708a8900f6375c151934b29a2025456d4089813e00cc04480ab81360022044c033013e0bf419c876d0dce1b5400c811f01122f4c67e803902fd022604f800300660bf419c876d00da002419e84a5000a1ddc37c87730cfa1cec00c8145259e0fbc0d780a304f240fc2e48d0304b6161c122826f01124092051cadd17ae0294683409f804606bc001809e80db000c00c83390eda1cec03681af1ffe0b4401986e70daa0024333811f01460bf403b94a306e200e45ea40a380da06bc04fc019043501b616883390eda01b4002811f000600cc01182fd0dce1b5400c84a5158232b401c8bbc80db00cc01182fd0b1601b4004408181022b02030c17704b60184194811e811b126400240338916028c0048033011a006489d809e811b028c01980ab011a51ec0d9829d24d102ae019809f0011028e08f80330012027c01980a306721ddc37c80ab141a299c1308304815700cc051801906721ddc37c876d0ea202945048279140a30f450380ab00ca4f4a055c0330146006419c87770df202941308a08814b32648c440a3806614140518551027228246c689f28147028c3fa93c3147a093437140a38c22185c4fb4033814a27fc00480ad06720294001811f0066028a052c0ad003202ac004866f014900ce1408033147902b62828633021600a2055c5050eda0ce401483c90012053c19c8aa8814b000c051cae1023e) (ReplayFast.packedGroup 6 0x2ac1249132806700b401e80a705e2536c5134017801200b401e80010056138c26e802f011600dc0998ddf01a201f410f804303fe081c10292db0a7a14fc00a84010c02076c02680a70066005c05d917a809b00f4017804d00b20324019915b224e45a411180a880b300f408780a922e9013601e8091015245c2000c133001200dc26e84e3005601340c5802f0001013603a8079012e0012000c4fb0c8200b4001808b10e2041c29c8de10002225a015c009006e0d9c010c133011613cc12c8021006e0f6c0ea8103013a03d407886470caa026c02c80a103aa013406f87b1116e00aa02cc06300b21dea010c04f026603dc279808b001200bc26e80fd004203a40138aca804303cc0168009005e03f40108259043a000c0c5804b009204cc02780f7021a015c0bb86470caa017c082807d03c207dc5b8816b00ba508a02fc6550c8e008412c821d0006012c024802d09e6013c0458083000214ec07781e1281252bc03692e100bb04dc03080d70152017419186f30dce2764a9289fe80bb01ac032805f00ce017413f81c880c300f446580af11d2536c7c18060820f022c27d829881ab079c1268b12804b1de412693b4800b009400240d3805e002202cc0d501a60162082c08b265503ae01f895500dd016e02d80eb169d0346045872680330064068405b8032016a081c01908bd001e0f880068203006465940cf8032033a07fc0190cfd03f60f1800681f30e1c00340f7803204f2023c047000d03d60bd800681e70a9c00340f1803250a2077c43d000d03b600c88de81d7006458740e980322242073ce97000d03963ce800681c7049c00340cb87b2001a057c019032102a600c87f4814f006465840a39e16001a050c0192ab1027600c94928137006498a4099a3f6001a04ac663000d023e31e80068117189400340898cc2001a040c019184d01fe00c811e80f700640c94073803223ca037c019155d01ae00c89e480cf00644e940658032287a030c0191181017e00c8a1a80bb006450c40578c7e001a029c2c5000d0136003862503f6080499583b12811012e00382050505012600381fb0402075a022c019000e198c08f8b5d009201144f4859b236d01163598077008a2d6a024c00708e202ca022c59500de2d12020c00705ae119c5a8400b8006002400c800700820b5c005897914d90106003801900160c2c16b8a84807f00644d2811e8017001c233800a8067001c33184e9011a00cc6ef91788073001c16b82e5104a37ac01c403d80320c52019d181017202f48b98dd11e7d002e003801905ca232c16b8a7315a203ec331803312a6027c25784b309d2002c0fc8319211900ee2378006806300247dc800708ea00c201bc471000d00c60168031006620c400c802d023e2b9c35940338032000c08f8a7311960c2c07d81791f3e1bd437886e1237a032c156402784ca377c1c6801506a24b6c013808c806312b40048c9d005f119c003402d85ae001a010d3fb004100a62548ad6804f377c1c68025004e558a012c025005200b401780b700a63bba017d18d0922432a016c0c1017601fa014c029018202ec7a640299ec602dc8c8402581ca0ddc062805c80330064004400780120064039803b000600b401f802f004a00c402480770cda161c1f0804d05fa015c02f8029000e0c1c25280e3012a00f401b878308d200ca01bc307009a00f43798783006d00f62c382fd0dce065c71c818b04161144acb403789f60c1c2c386411bae534412d817700660bfc04e806b011602340578066806701ecaa3861b0f2900c601880a30052165402f802d009a00bc02b803f00c20bf4004806f0166119403d861b07fd00c602f802d005201340178057007e018414082fd0b1a023c12d829b027d00b602f802904c6029c017830705023fec0c281af0366012444a80a2805300940144007814e052c0128033005e0194014803b023e011430e8009099a00b417e80410062096c01e820b006e0124003834102ee516a01ed4a1291a1ba4373803d0dc21bcc9578eb329a100de2c3877d006e3ab2018d39114be06949e5804904160a2404a402d807e11b40188263279200b2020c61d115a1b4c36e92551b4100b605181af034a01242c28040804b0024012803f010201ca012c03b0006013402580a30cce017c01281b3005e0e4c2878ffb0092096c2c18233029200b2012c05f000601cc0268081007e00940ce80888103015c00484a500aa01a2012c03b005e088402780a3036652347fd8009004a0202037c4ef00de170c880875b07d2520a037c3ef20e101b6a11940880330b8400c405da1a246ac24891a680a73d742488f6280834d3404a403988ae003a00cc2e300320b4402e8072803300640fd83351ada19ac42e80530a7a100c2cb401980320b8c0208039012a099c0a0806f04ea0b8c0018029003a1f4c26080a101310066171800300820254133827501361614024806d09e200fc00c8433005d00e602087b304ea0b8c036809500721d6c13a825b05c6039a01cc2e3009200e405440e78b8a00a201cc2e301361b54456826704ea00e4073802880730b8c01c40e78ea2083a054c2e3014f000c026404185c6099c13a80030146025405380410051029e04d804d014600fc27689bc81370b8c04d8072813f10348fa409b81b21a4404d866b031a029c27480a901ce)) (q (ReplayFast.packedGroup 6 0x1c01689b7133e20c49b486b3014a09fc52888670b2206cc0658236801b004c00b801900a6008c00a84ed001600ec006849f136e28f40288008802b0064029802309da005c005803b0026127c00d807f002a034c668401b808e0022006c07f09da169400a8779003620c40d98437001a230a00dc5a52896518200cc017002200b401d8013003209fc498807301da169406a93ca803301fc00a8cf4802f00b40088b57001600b40098b610d6618642d2805300460024028804113d202d416040158b4a2942009c009273e002c027805300520d9c01d802f005a03ac01e91751cca023c00c80852266004c00a91710a462b62009c01306b2005a00cc00b005a00f4075804f00a600a41b38019005e00ec465800121de006c32a810d06aa300c843401b8016013c0298029005a00f41b380eb000e00bc0478e6522ea0064044922722a2006c2e98083002d006e0478e65005a00548b880bd1e72093c0ff91328033002c028939e8023013c005400d80aa039a005c03b0016246c008807f0016000c4658019005a00340d78025117a098c7fd88e8801b00b4005800d00fe004400c8895122a230ca2e88dc80330034004800b2b1e17ec0728830801b0044006800b0006232c016807f0012246c48888dd04fe0c2c06193c90ea2230c05189150392093c43b40118016245a006c8310017000c016800d00160364088801b1a0e3dac5b0827f01a6007c36f86d5052a00240088001006e007467a81b30166006451e401d800201fc12c80f309e6012c0248a3d0c8e033c070401180162d8466880fb1a0e03640888cfd0022014c00e40118dc21bd45b0807f014e00f45ed8323211e00440bb80cd0e0628f200fc01b16c2034c668807f1d3a2f6a00dc00d00fe029c00d8b5d003e2dd40698ccc803f003403f8005233a1b8437a80be8037029c006807f00a6002400d8177003e00142ce919c803f00bc03f86b316a2186c588801f25961654056878304a227a200fc6b3005e2d4404a807f16b6028c4f4826310aa3fec25781b3006613a200dc00b001a01fc0538053001200bc04a811106463e4437a86f70de21b8433e91bd0036000401384af09d2102c010802b236e02cc019801f255e2dd40d78c15112a331a019cb5b00662d5a015c07f01b600ac01a8b750089008603f92cb283e008201ac11100fe036c015803516ea27a201ac259216e028c677402b934e332c0518a2c804f197c90180218c362d4200dc07f16b22dd4664400d8042003415480ea801b002401b80210552002c0048095005e003400d80fb00562c24013809f011612bc25980348057006c004802f001a0084005803f28ee00e403780fb0552015454c803d050e423c049808f0b8200ac846403f8042006c07d8009005e003404a82a90016027c25784b3011e00d602a803909d200ae088803d002a41748479089023202e47688789210d006e004802f15a1006617e82f9021a2292006c111001200bc01082a9021a0004013800d16062b9400e80fb0636423a006c021001200bc00080270222002c015801b0b4a09f400c80a3001900ae00081770056516400c402b82220aa4086817700563e44040402b81f600aa013cb0915fe2b8c2d280b501f603749824021805a29ca005c021005a000c5398009005e000c016802100162b6c0758ae114ea2b7456892cb0f0a1b8461d8a888017002400180210016028c9cf400b80420f2c0298009005a009c530800300160444017810d004200bc5398ae1007e2b5c56880b320f1009e0058003005a008403f89d915c200fc56b826301660c6c8b2400b8006014c005400d801a098c4ec400d834a2b62005c02115c20084013802d00fe00240178111001600d4006804315b500363208ee50b0a2254079820505d200340479217010d002e0108027005a01fc005803315b629cca2e89d8808729c4a2e89d68067161427a80f306a65392015c51d0b4a007405a90ab26064282013c3cb004301fc0698027004200b45ae8b510c36029c5888441115a082c36986d5237a1bcc32e92cb1f26344c2c88b5b16b2565c4f44027804200b45b0402180fe47e436986dd001200bc01080fb1d3a4abc5ed40218212334200ac00307ee01c2007c4af0c3a1b9c7a09581026e12242b1800f086a0baa008c6df0dc21b5437386f50311001613f87830f0a1e2c36a86e10df20a5c98592ae80030084099800100f600dc1b38004801b003406480c11d79003676280c720910016099800100f600dc08080e9005e1374013802d00fa07fc1038d9d014e0032000c13300ae022c0048037005e138c000807701f2001402180e303fe081c10292db047600546ea86010022377c1ef40118266010c17e817325b6004426e80b1011900360068017802e02ec05c9178802f45cc0649170801b44e41249164800b04cc004803709ba138c015802d005e043403e8ddf000a057c0b0803d001a004e0198013017603147a140139e7e02dc8c040018266022c004803709ba138c015802d005e04340018021000200f400b80ff002601f40388405244e00140af81630132058400680330b1e0bc4aa78a27190a02ec05b8f3e806745cc79c80c122e90036057800d00b5004e0168017001200f4000802b0266138c01784dd011600dc02181ff040e081496d80130022005410e93cf0c0202340588033014e) (q (ReplayFast.packedGroup 3 0x2c003800512362d846818009005e33440538bdb05220f5417e8a3c800b002c003801300fe005c004800b000e00b401d802f014e006400280ff00d100164f488c313fe28dc13f8a51000a3cbc00780c2803300b401d81b30032532c5ad8c150e990066016803b162223a480a8bca802f01fc016803b002624445ab8cef14a216440658a33001200bc663829117a1003600680170076244a00bc015001a33f4676807f002600b45ac8a510b22005c0658a3503661d3400480fb005e332200bc07f001a33f45ac830b19da004c67c8de72792005c51a40158076005200bc05700ed0056018800b001a4254857807f0026) (ReplayFast.packedGroup 0 0x53000600440068001002a01fc009803b005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34042 : (runProg 6 (evenMask 217) (s34042,get4 s34042 0) p34042).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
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
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h23 h28 h30 h42 h46 h64 h79 h84 h92 h93 h102 h106 h108 h116 h127
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s34042 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4308,Z7057,(R u1 Z5 1)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z5227 u93 93),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u71 Z2019 71),(R (R Z5580 u93 93) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),(R Z6342 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z269 u5 5) u8 8),(R (R Z4584 u42 42) u106 106),Z7235,(R (R Z269 u5 5) u8 8)⟩,⟨(R u57 Z1242 57),Z5325,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2293 108),(R (R (R Z5671 u42 42) u106 106) u127 127),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3339,(R Z6646 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R (R (R Z4849 u42 42) u102 102) u106 106),Z7469,(R (R Z518 u3 3) u15 15)⟩,⟨Z1553,Z5410,Z1553,Z1553⟩,⟨(R u121 Z2550 121),(R (R Z5784 u42 42) u106 106),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3635,Z6788,Z3635,Z3635⟩⟩,⟨⟨(R (R Z780 u8 8) u15 15),(R (R Z4978 u93 93) u127 127),(R Z7789 u116 116),(R (R Z780 u8 8) u15 15)⟩,⟨(R (R Z1791 u3 3) u39 39),Z5496,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2771,Z6018,Z2771,Z2771⟩,⟨Z3881,Z6896,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4364,Z7090,(R u65 Z29 65)⟩,⟨Z1076,(R (R Z5248 u42 42) u106 106),Z1076,Z1076⟩,⟨Z2073,(R Z5603 u102 102),Z2073,Z2073⟩,⟨(R u57 Z3033 57),Z6416,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),Z4696,(R Z7276 u116 116),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R u92 Z1325 92),Z5344,(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨Z2347,(R (R (R Z5710 u42 42) u102 102) u106 106),Z2347,Z2347⟩,⟨Z3424,Z6719,Z3424,Z3424⟩⟩,⟨⟨(R u108 Z579 108),Z4872,(R Z7537 u116 116),(R u108 Z579 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5429 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2620,Z5824,Z2620,Z2620⟩,⟨Z3706,Z6815,Z3706,Z3706⟩⟩,⟨⟨(R u65 Z847 65),(R Z5006 u102 102),(R Z7830 u116 116),(R u65 Z847 65)⟩,⟨Z1825,(R Z5514 u93 93),Z1825,Z1825⟩,⟨(R u23 Z2838 23),Z6060,(R u23 Z2838 23),(R u23 Z2838 23)⟩,⟨(R (R Z4010 u42 42) u106 106),Z6919,(R (R Z4010 u42 42) u106 106),(R (R Z4010 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4428 u102 102),(R Z7150 u116 116),(R u1 Z45 1)⟩,⟨Z1126,Z5286,Z1126,Z1126⟩,⟨(R u121 Z2123 121),Z5627,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6468,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u1 Z401 1),Z4771,Z7329,(R u1 Z401 1)⟩,⟨Z1378,(R (R (R Z5363 u42 42) u102 102) u106 106),Z1378,Z1378⟩,⟨Z2438,(R Z5750 u102 102),Z2438,Z2438⟩,⟨Z3489,Z6743,Z3489,Z3489⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4925,Z7615,(R (R Z646 u79 79) u93 93)⟩,⟨(R u1 Z1666 1),Z5452,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2664 u116 116),(R Z5862 u127 127),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3783,Z6853,Z3783,Z3783⟩⟩,⟨⟨(R Z890 u20 20),Z5042,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u108 Z1862 108),(R (R Z5535 u93 93) u102 102),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2897,(R Z6162 u116 116),Z2897,Z2897⟩,⟨(R Z4080 u102 102),Z6971,(R Z4080 u102 102),(R Z4080 u102 102)⟩⟩⟩,⟨⟨⟨Z141,(R Z4518 u102 102),Z7195,Z141⟩,⟨(R u23 Z1191 23),Z5308,(R u23 Z1191 23),(R u23 Z1191 23)⟩,⟨(R u108 Z2224 108),(R Z5649 u127 127),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u126 Z3301 126),Z6530,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z472,Z4808,Z7418,Z472⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R (R Z5381 u42 42) u106 106) u127 127),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u108 Z2497 108),(R (R Z5768 u42 42) u106 106),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3575,Z6764,Z3575,Z3575⟩⟩,⟨⟨Z680,Z4953,Z7699,Z680⟩,⟨Z1735,(R (R (R Z5472 u42 42) u106 106) u127 127),Z1735,Z1735⟩,⟨Z2719,Z5970,Z2719,Z2719⟩,⟨Z3830,(R Z6872 u116 116),Z3830,Z3830⟩⟩,⟨⟨Z917,Z5206,Z917,Z917⟩,⟨Z1923,(R Z5560 u93 93),Z1923,Z1923⟩,⟨(R u57 Z2941 57),Z6248,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4236,(R Z7034 u116 116),Z4236,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4318,Z7070,(R u1 Z17 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5232 u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2024,(R Z5584 u93 93),Z2024,Z2024⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6358,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z287,Z4610,Z7258,Z287⟩,⟨(R u121 Z1270 121),(R (R (R Z5330 u42 42) u93 93) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2299 46),Z5696,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3353,(R Z6666 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R Z541 u79 79),(R Z4856 u102 102),(R Z7481 u116 116),(R Z541 u79 79)⟩,⟨(R u23 Z1558 23),(R Z5416 u127 127),(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R (R Z5788 u42 42) u106 106) u127 127),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3647,Z6794,Z3647,Z3647⟩⟩,⟨⟨Z798,Z4982,Z7800,Z798⟩,⟨Z1805,Z5501,Z1805,Z1805⟩,⟨(R u126 Z2809 126),Z6026,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3885,Z6901,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4376 u93 93),Z7107,(R u65 Z33 65)⟩,⟨Z1088,(R Z5266 u102 102),Z1088,Z1088⟩,⟨(R Z2077 u102 102),(R (R Z5609 u42 42) u106 106),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u121 Z3048 121),Z6426,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4708 u127 127),(R Z7290 u116 116),(R u71 Z364 71)⟩,⟨Z1341,Z5348,Z1341,Z1341⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R (R Z5714 u42 42) u102 102) u106 106),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3434,Z6724,Z3434,Z3434⟩⟩,⟨⟨(R u92 Z586 92),Z4886,Z7547,(R u92 Z586 92)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5434,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2635,Z5845,Z2635,Z2635⟩,⟨Z3752,Z6821,Z3752,Z3752⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5013 u42 42) u106 106),(R Z7840 u116 116),(R u65 Z854 65)⟩,⟨Z1834,(R Z5518 u93 93),Z1834,Z1834⟩,⟨Z2854,Z6082,Z2854,Z2854⟩,⟨Z4028,Z6925,Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4456,(R Z7156 u116 116),(R u65 Z65 65)⟩,⟨(R u23 (R u7 Z1135 7) 23),Z5292,(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨(R Z2131 u106 106),Z5636,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 Z3199 126),(R Z6486 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4788 u102 102),Z7363,(R u65 Z421 65)⟩,⟨Z1393,(R Z5368 u102 102),Z1393,Z1393⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z5756 u42 42) u106 106),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3498,Z6749,Z3498,Z3498⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4935,(R Z7630 u116 116),(R (R Z651 u79 79) u93 93)⟩,⟨(R u65 Z1692 65),(R Z5459 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2669,Z5866,Z2669,Z2669⟩,⟨Z3793,Z6857,Z3793,Z3793⟩⟩,⟨⟨Z897,Z5052,Z897,Z897⟩,⟨Z1888,(R (R (R Z5541 u93 93) u102 102) u127 127),Z1888,Z1888⟩,⟨(R (R Z2904 u54 54) u64 64),Z6178,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨Z4092,Z6983,Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R Z4544 u102 102),Z7203,(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨(R u84 Z1220 84),(R Z5312 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2275 108),(R (R (R Z5653 u42 42) u102 102) u106 106),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u126 Z3305 126),Z6576,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z487,(R (R (R Z4816 u42 42) u93 93) u106 106),(R Z7432 u116 116),Z487⟩,⟨Z1461,Z5391,Z1461,Z1461⟩,⟨(R Z2504 u110 110),(R (R Z5772 u42 42) u106 106),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3593,Z6771,Z3593,Z3593⟩⟩,⟨⟨Z689,Z4961,Z7707,Z689⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5480 u127 127),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5984,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3854,(R Z6883 u116 116),Z3854,Z3854⟩⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R (R Z5212 u42 42) u106 106),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R u46 Z1929 46),(R Z5567 u93 93),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z2949 121),Z6268,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4252 u127 127),Z7040,(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4328 u102 102),Z7075,(R u65 Z21 65)⟩,⟨Z1032,(R Z5236 u102 102),Z1032,Z1032⟩,⟨Z2044,(R (R Z5588 u42 42) u106 106),Z2044,Z2044⟩,⟨(R u57 Z3019 57),Z6382,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z296 u102 102),Z4644,Z7264,(R Z296 u102 102)⟩,⟨(R Z1282 u93 93),(R Z5335 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2310,(R Z5701 u127 127),Z2310,Z2310⟩,⟨Z3373,Z6708,Z3373,Z3373⟩⟩,⟨⟨Z546,(R (R Z4862 u42 42) u106 106),Z7505,Z546⟩,⟨(R u23 Z1571 23),(R (R (R Z5421 u42 42) u93 93) u106 106),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2596,Z5807,Z2596,Z2596⟩,⟨Z3663,Z6799,Z3663,Z3663⟩⟩,⟨⟨(R Z806 u79 79),Z4986,Z7809,(R Z806 u79 79)⟩,⟨Z1815,Z5506,Z1815,Z1815⟩,⟨Z2825,Z6040,Z2825,Z2825⟩,⟨Z3982,Z6906,Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4388 u93 93),Z7119,(R u1 Z37 1)⟩,⟨Z1107,(R (R Z5270 u42 42) u106 106),Z1107,Z1107⟩,⟨Z2081,(R (R Z5613 u42 42) u106 106),Z2081,Z2081⟩,⟨(R Z3069 u127 127),Z6438,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4724,Z7296,(R u71 Z368 71)⟩,⟨(R Z1364 u28 28),(R Z5352 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2407,(R Z5723 u102 102),Z2407,Z2407⟩,⟨Z3445,Z6732,Z3445,Z3445⟩⟩,⟨⟨(R u108 Z590 108),(R Z4893 u127 127),Z7569,(R u108 Z590 108)⟩,⟨(R u92 Z1644 92),Z5438,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2656,Z5854,Z2656,Z2656⟩,⟨Z3758,(R Z6827 u116 116),Z3758,Z3758⟩⟩,⟨⟨Z873,(R (R Z5017 u42 42) u106 106),Z873,Z873⟩,⟨(R u108 Z1846 108),(R (R (R Z5522 u42 42) u93 93) u106 106),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2874 u87 87),Z6114,(R Z2874 u87 87),(R Z2874 u87 87)⟩,⟨Z4042,Z6940,Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4474 u42 42) u106 106),(R Z7170 u116 116),(R u65 Z69 65)⟩,⟨(R u23 (R u7 Z1143 7) 23),Z5299,(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨(R Z2213 u44 44),Z5641,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3204 126),Z6498,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4794,(R Z7390 u116 116),(R u65 Z428 65)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z5373 u42 42) u106 106),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u46 Z2458 46),(R (R (R Z5760 u42 42) u106 106) u127 127),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3550,Z6755,Z3550,Z3550⟩⟩,⟨⟨(R u46 Z656 46),(R Z4941 u102 102),Z7652,(R u46 Z656 46)⟩,⟨(R u65 Z1700 65),(R (R Z5464 u42 42) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2677,(R Z5870 u127 127),Z2677,Z2677⟩,⟨Z3803,Z6862,Z3803,Z3803⟩⟩,⟨⟨(R u84 Z904 84),(R Z5194 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1908,(R (R (R Z5545 u42 42) u93 93) u106 106),Z1908,Z1908⟩,⟨Z2924,Z6188,Z2924,Z2924⟩,⟨Z4116,Z7003,Z4116,Z4116⟩⟩⟩,⟨⟨⟨Z189,(R (R Z4556 u42 42) u106 106),Z7218,Z189⟩,⟨Z1224,(R Z5316 u102 102),Z1224,Z1224⟩,⟨(R u108 Z2285 108),(R (R Z5663 u42 42) u106 106),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3319,(R Z6594 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R Z491 u106 106),Z4831,Z7454,(R Z491 u106 106)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5397,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),(R (R Z5776 u42 42) u106 106),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3614,Z6776,Z3614,Z3614⟩⟩,⟨⟨(R Z702 u110 110),(R Z4966 u93 93),Z7769,(R Z702 u110 110)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5487 u127 127),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2757,Z5996,Z2757,Z2757⟩,⟨Z3861,Z6887,Z3861,Z3861⟩⟩,⟨⟨Z958,Z5218,Z958,Z958⟩,⟨Z1937,(R Z5572 u93 93),Z1937,Z1937⟩,⟨(R u121 Z2953 121),Z6294,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4272 u102 102),Z7045,(R Z4272 u102 102),(R Z4272 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4348,Z7083,(R u65 Z25 65)⟩,⟨(R (R Z1070 u87 87) u93 93),Z5243,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R (R Z5598 u42 42) u102 102) u106 106),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u57 Z3029 57),Z6404,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4668,Z7269,(R u71 Z319 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5339 u93 93) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2342 u110 110),Z5705,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3380,Z6715,Z3380,Z3380⟩⟩,⟨⟨Z557,(R (R Z4866 u42 42) u106 106),(R Z7520 u116 116),Z557⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R Z5425 u93 93),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨Z2611,Z5812,Z2611,Z2611⟩,⟨Z3690,Z6810,Z3690,Z3690⟩⟩,⟨⟨(R u1 Z817 1),Z4995,(R Z7817 u116 116),(R u1 Z817 1)⟩,⟨Z1819,(R (R Z5510 u93 93) u102 102),Z1819,Z1819⟩,⟨Z2830,Z6052,Z2830,Z2830⟩,⟨(R Z3996 u93 93),Z6912,(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4416 u93 93),(R Z7143 u116 116),(R u1 Z41 1)⟩,⟨Z1121,(R (R Z5274 u42 42) u106 106),Z1121,Z1121⟩,⟨(R u57 Z2097 57),Z5619,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6448,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z387,Z4749,Z7309,Z387⟩,⟨(R u92 Z1372 92),Z5357,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R (R Z2427 u15 15) u39 39),(R Z5736 u102 102),(R (R Z2427 u15 15) u39 39),(R (R Z2427 u15 15) u39 39)⟩,⟨Z3470,Z6739,Z3470,Z3470⟩⟩,⟨⟨Z609,(R Z4897 u127 127),(R Z7603 u116 116),Z609⟩,⟨Z1652,(R Z5442 u127 127),Z1652,Z1652⟩,⟨(R Z2660 u116 116),Z5858,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3775,Z6848,Z3775,Z3775⟩⟩,⟨⟨(R Z886 u20 20),Z5021,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u108 Z1853 108),(R Z5530 u93 93),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2878,Z6134,Z2878,Z2878⟩,⟨Z4062,(R Z6957 u116 116),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4508,Z7189,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u23 (R u7 Z1149 7) 23),Z5304,(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨(R u108 Z2220 108),Z5645,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3231,Z6510,Z3231,Z3231⟩⟩,⟨⟨Z440,Z4800,Z7412,Z440⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z5377 u42 42) u106 106),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u108 Z2485 108),(R (R Z5764 u42 42) u106 106),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3568,Z6759,Z3568,Z3568⟩⟩,⟨⟨Z663,Z4949,Z7659,Z663⟩,⟨Z1706,(R (R Z5468 u42 42) u106 106),Z1706,Z1706⟩,⟨(R Z2688 u20 20),Z5958,(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨Z3826,(R Z6867 u116 116),Z3826,Z3826⟩⟩,⟨⟨Z908,(R (R Z5198 u42 42) u106 106),Z908,Z908⟩,⟨(R Z1919 u102 102),(R (R (R Z5549 u42 42) u93 93) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2928,Z6202,Z2928,Z2928⟩,⟨Z4204,Z7016,Z4204,Z4204⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4566 u42 42) u106 106),Z7227,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1228,Z5321,Z1228,Z1228⟩,⟨(R u108 (R Z2289 u106 106) 108),(R (R Z5667 u42 42) u106 106),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨Z3327,Z6610,Z3327,Z3327⟩⟩,⟨⟨Z497,(R Z4838 u102 102),Z7463,Z497⟩,⟨(R u126 Z1544 126),Z5405,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2542 121),(R (R Z5780 u42 42) u106 106),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3619,Z6784,Z3619,Z3619⟩⟩,⟨⟨Z770,(R Z4972 u93 93),Z7777,Z770⟩,⟨(R (R Z1787 u3 3) u39 39),Z5492,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨Z2766,Z6004,Z2766,Z2766⟩,⟨Z3866,Z6892,Z3866,Z3866⟩⟩,⟨⟨(R u84 Z999 84),(R Z5222 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2012 71),(R (R Z5576 u93 93) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2957 121),Z6306,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4292,(R Z7051 u116 116),Z4292,Z4292⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4312 u127 127),Z7059,(R u1 Z6 1)⟩,⟨(R u84 Z1008 84),(R Z5229 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2021 71),(R Z5581 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),Z6350,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z270 u5 5) u8 8),(R (R (R Z4586 u42 42) u106 106) u127 127),Z7243,(R (R Z270 u5 5) u8 8)⟩,⟨(R u57 Z1244 57),(R Z5326 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R Z2294 u106 106) 108),Z5693,(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,⟨Z3341,Z6650,Z3341,Z3341⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z4850 u102 102),Z7471,(R (R Z519 u3 3) u15 15)⟩,⟨Z1554,(R Z5411 u127 127),Z1554,Z1554⟩,⟨(R u121 Z2551 121),(R (R (R Z5785 u42 42) u106 106) u127 127),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3642,Z6790,Z3642,Z3642⟩⟩,⟨⟨(R (R Z783 u8 8) u15 15),Z4979,Z7790,(R (R Z783 u8 8) u15 15)⟩,⟨Z1794,Z5497,Z1794,Z1794⟩,⟨(R u126 Z2800 126),Z6020,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3882,Z6898,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4366 u127 127),Z7095,(R u65 Z30 65)⟩,⟨Z1077,Z5253,Z1077,Z1077⟩,⟨Z2074,(R Z5606 u102 102),Z2074,Z2074⟩,⟨(R u57 Z3034 57),Z6418,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4700,Z7278,(R u71 Z361 71)⟩,⟨(R u92 Z1326 92),Z5345,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R (R Z5711 u42 42) u102 102) u106 106),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3425,Z6720,Z3425,Z3425⟩⟩,⟨⟨(R u108 Z581 108),Z4874,Z7538,(R u108 Z581 108)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5431,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2623,Z5825,Z2623,Z2623⟩,⟨Z3716,(R Z6816 u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z849 65),(R Z5010 u102 102),Z7831,(R u65 Z849 65)⟩,⟨Z1828,(R Z5515 u93 93),Z1828,Z1828⟩,⟨(R u23 Z2840 23),Z6068,(R u23 Z2840 23),(R u23 Z2840 23)⟩,⟨(R (R Z4012 u42 42) u106 106),Z6920,(R (R Z4012 u42 42) u106 106),(R (R Z4012 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4430 u42 42) u106 106),Z7152,(R u65 Z62 65)⟩,⟨Z1127,Z5287,Z1127,Z1127⟩,⟨(R u121 Z2125 121),Z5628,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6472,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4774 u42 42) u106 106),Z7332,(R u1 Z405 1)⟩,⟨Z1384,(R Z5365 u102 102),Z1384,Z1384⟩,⟨(R Z2449 u79 79),(R (R Z5752 u102 102) u127 127),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3491,Z6745,Z3491,Z3491⟩⟩,⟨⟨(R Z647 u79 79),(R Z4926 u102 102),(R Z7616 u116 116),(R Z647 u79 79)⟩,⟨(R u1 Z1668 1),(R Z5453 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2665,Z5863,Z2665,Z2665⟩,⟨Z3784,(R Z6854 u116 116),Z3784,Z3784⟩⟩,⟨⟨(R u84 Z891 84),(R Z5046 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1867 u116 116),(R (R Z5537 u93 93) u102 102),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6164 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨(R (R Z4082 u42 42) u106 106),Z6973,(R (R Z4082 u42 42) u106 106),(R (R Z4082 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R Z4524 u102 102),Z7199,(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨Z1197,(R Z5309 u127 127),Z1197,Z1197⟩,⟨Z2241,Z5650,Z2241,Z2241⟩,⟨(R u126 Z3302 126),Z6570,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z477,(R Z4812 u127 127),Z7420,Z477⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5387,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u108 Z2498 108),(R (R Z5769 u42 42) u106 106),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3579,Z6766,Z3579,Z3579⟩⟩,⟨⟨Z681,Z4954,Z7702,Z681⟩,⟨Z1741,Z5473,Z1741,Z1741⟩,⟨Z2732,Z5974,Z2732,Z2732⟩,⟨Z3835,Z6875,Z3835,Z3835⟩⟩,⟨⟨(R u23 Z930 23),(R Z5208 u93 93),(R u23 Z930 23),(R u23 Z930 23)⟩,⟨Z1925,(R Z5562 u93 93),Z1925,Z1925⟩,⟨(R u57 Z2946 57),Z6250,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4240,Z7037,Z4240,Z4240⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4320,Z7071,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1023,(R Z5233 u93 93),Z1023,Z1023⟩,⟨Z2030,(R (R Z5585 u93 93) u127 127),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6360,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z290,Z4614,Z7259,Z290⟩,⟨(R u121 Z1271 121),(R Z5332 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2300 46),(R Z5697 u127 127),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3355,(R Z6682 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z543,(R Z4857 u102 102),(R Z7486 u116 116),Z543⟩,⟨Z1560,(R Z5417 u127 127),Z1560,Z1560⟩,⟨(R (R Z2582 u54 54) u58 58),Z5791,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3649,Z6795,Z3649,Z3649⟩⟩,⟨⟨Z799,Z4983,(R Z7801 u116 116),Z799⟩,⟨Z1808,(R Z5502 u127 127),Z1808,Z1808⟩,⟨(R u126 Z2813 126),Z6030,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3886,Z6902,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4382 u42 42) u93 93) u106 106),Z7109,(R u65 Z34 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5267 u102 102) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2078 u102 102),(R (R Z5610 u42 42) u106 106),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z3058 121),Z6428,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4716,(R Z7292 u116 116),(R u71 Z365 71)⟩,⟨Z1358,Z5349,Z1358,Z1358⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R (R Z5715 u42 42) u102 102) u106 106),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3437,Z6725,Z3437,Z3437⟩⟩,⟨⟨(R u108 Z587 108),Z4889,Z7549,(R u108 Z587 108)⟩,⟨(R u92 Z1637 92),Z5435,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2651,(R Z5846 u127 127),Z2651,Z2651⟩,⟨Z3754,Z6822,Z3754,Z3754⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5014 u42 42) u106 106),(R Z7846 u116 116),(R u65 Z856 65)⟩,⟨Z1837,(R Z5519 u93 93),Z1837,Z1837⟩,⟨Z2857,(R Z6094 u116 116),Z2857,Z2857⟩,⟨Z4030,Z6934,Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4464,Z7158,(R u65 Z66 65)⟩,⟨(R u23 (R u7 Z1137 7) 23),Z5295,(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨Z2189,(R Z5637 u127 127),Z2189,Z2189⟩,⟨(R u126 Z3200 126),(R Z6488 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4789 u42 42) u106 106),Z7372,(R u65 Z422 65)⟩,⟨(R u92 Z1421 92),(R Z5370 u102 102),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R (R Z2453 u79 79) u127 127),(R (R Z5757 u42 42) u106 106),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3505,Z6751,Z3505,Z3505⟩⟩,⟨⟨Z652,(R Z4936 u127 127),Z7634,Z652⟩,⟨(R u65 Z1694 65),(R Z5461 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2671,(R Z5867 u127 127),Z2671,Z2671⟩,⟨Z3799,Z6858,Z3799,Z3799⟩⟩,⟨⟨(R u84 Z901 84),Z5054,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1893 u5 5) u39 39),(R (R (R Z5542 u42 42) u93 93) u106 106),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨Z2913,Z6182,Z2913,Z2913⟩,⟨Z4100,Z6985,Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4546 u102 102),Z7204,(R u84 Z183 84)⟩,⟨(R u84 Z1221 84),(R Z5313 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2276 108),(R Z5656 u102 102),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u126 Z3306 126),Z6580,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z488 u106 106),(R Z4824 u93 93),Z7435,(R Z488 u106 106)⟩,⟨Z1464,Z5392,Z1464,Z1464⟩,⟨Z2507,(R (R (R Z5773 u42 42) u106 106) u127 127),Z2507,Z2507⟩,⟨Z3594,Z6772,Z3594,Z3594⟩⟩,⟨⟨Z692,Z4963,(R Z7710 u116 116),Z692⟩,⟨(R Z1761 u102 102),Z5482,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5986,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3858,Z6884,Z3858,Z3858⟩⟩,⟨⟨(R u84 Z945 84),Z5214,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1931,(R Z5568 u93 93),Z1931,Z1931⟩,⟨(R u121 Z2950 121),Z6272,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4256,Z7041,Z4256,Z4256⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4330 u42 42) u106 106),Z7076,(R u65 Z22 65)⟩,⟨(R u23 Z1038 23),(R (R Z5237 u42 42) u106 106),(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨Z2047,Z5591,Z2047,Z2047⟩,⟨(R u57 Z3020 57),(R Z6394 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z297 u102 102),Z4650,Z7265,(R Z297 u102 102)⟩,⟨Z1288,(R Z5336 u93 93),Z1288,Z1288⟩,⟨Z2332,Z5702,Z2332,Z2332⟩,⟨Z3375,(R Z6710 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z547,(R (R Z4863 u42 42) u106 106),(R Z7510 u116 116),Z547⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),(R Z5422 u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨(R Z2607 u116 116),Z5808,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3665,(R Z6804 u116 116),Z3665,Z3665⟩⟩,⟨⟨(R Z807 u79 79),(R Z4990 u127 127),(R Z7810 u116 116),(R Z807 u79 79)⟩,⟨Z1816,(R Z5507 u127 127),Z1816,Z1816⟩,⟨Z2826,Z6042,Z2826,Z2826⟩,⟨Z3984,Z6909,Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4400 u93 93),Z7123,(R u1 Z38 1)⟩,⟨Z1112,(R (R Z5271 u42 42) u106 106),Z1112,Z1112⟩,⟨(R Z2082 u102 102),(R (R Z5614 u42 42) u106 106),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3071,Z6440,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z369 71),(R Z4732 u127 127),Z7298,(R u71 Z369 71)⟩,⟨(R Z1365 u28 28),(R (R Z5353 u42 42) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2413,(R Z5725 u102 102),Z2413,Z2413⟩,⟨Z3446,Z6733,Z3446,Z3446⟩⟩,⟨⟨(R u108 (R u92 Z591 92) 108),Z4894,Z7597,(R u108 (R u92 Z591 92) 108)⟩,⟨Z1646,Z5439,Z1646,Z1646⟩,⟨Z2657,Z5855,Z2657,Z2657⟩,⟨Z3762,Z6831,Z3762,Z3762⟩⟩,⟨⟨Z882,(R (R Z5018 u42 42) u106 106),Z882,Z882⟩,⟨Z1848,(R Z5525 u93 93),Z1848,Z1848⟩,⟨(R (R Z2875 u87 87) u127 127),Z6118,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩,⟨Z4044,Z6943,Z4044,Z4044⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4476 u42 42) u106 106),(R Z7172 u116 116),(R u65 Z70 65)⟩,⟨(R u23 (R u7 Z1145 7) 23),Z5300,(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨(R u108 Z2216 108),(R Z5642 u127 127),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u126 Z3206 126),Z6500,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4796,Z7398,(R u65 Z430 65)⟩,⟨(R u92 Z1426 92),(R (R Z5374 u42 42) u106 106),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2463,(R (R Z5761 u42 42) u106 106),Z2463,Z2463⟩,⟨Z3563,Z6756,Z3563,Z3563⟩⟩,⟨⟨Z657,(R (R Z4942 u42 42) u106 106),Z7653,Z657⟩,⟨(R u65 Z1701 65),(R (R Z5465 u42 42) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2678,(R Z5871 u127 127),Z2678,Z2678⟩,⟨Z3805,Z6863,Z3805,Z3805⟩⟩,⟨⟨(R u84 Z905 84),Z5195,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1909,(R (R (R Z5546 u42 42) u93 93) u106 106),Z1909,Z1909⟩,⟨(R Z2925 u116 116),Z6190,(R Z2925 u116 116),(R Z2925 u116 116)⟩,⟨(R Z4120 u127 127),Z7004,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4560 u42 42) u106 106),Z7222,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1225 84),(R (R Z5317 u42 42) u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2286 108),(R (R Z5664 u42 42) u106 106),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3321,(R Z6596 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R Z492 u106 106),Z4832,Z7456,(R Z492 u106 106)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5398,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),(R (R Z5777 u42 42) u106 106),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3615,(R Z6777 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R Z703 u110 110),(R Z4967 u93 93),Z7771,(R Z703 u110 110)⟩,⟨Z1765,Z5488,Z1765,Z1765⟩,⟨Z2758,Z5998,Z2758,Z2758⟩,⟨Z3862,Z6888,Z3862,Z3862⟩⟩,⟨⟨(R Z969 u87 87),Z5219,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u46 Z1939 46),(R Z5573 u93 93),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z2954 121),Z6298,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4274 u42 42) u106 106),Z7046,(R (R Z4274 u42 42) u106 106),(R (R Z4274 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4352,Z7084,(R u65 Z26 65)⟩,⟨(R (R Z1073 u87 87) u93 93),Z5244,(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,⟨Z2061,(R Z5599 u102 102),Z2061,Z2061⟩,⟨(R u57 Z3030 57),Z6406,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4674,(R Z7270 u116 116),(R u71 Z322 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5340,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2344 u110 110),(R Z5707 u127 127),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3413,Z6716,Z3413,Z3413⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R Z4867 u42 42) u106 106) u127 127),Z7532,(R (R Z569 u28 28) u44 44)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R Z5426 u93 93),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R Z2612 u116 116),Z5814,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3691,Z6811,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z840 65),Z4997,(R Z7821 u116 116),(R u65 Z840 65)⟩,⟨Z1821,(R (R (R Z5511 u42 42) u93 93) u106 106),Z1821,Z1821⟩,⟨(R u23 Z2832 23),Z6054,(R u23 Z2832 23),(R u23 Z2832 23)⟩,⟨Z4002,(R Z6915 u116 116),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4418 u93 93) u127 127),Z7145,(R u1 Z42 1)⟩,⟨Z1123,(R (R Z5275 u42 42) u106 106),Z1123,Z1123⟩,⟨(R u57 Z2099 57),(R Z5624 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6450,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4750 u127 127),Z7320,(R u1 Z389 1)⟩,⟨(R u92 Z1373 92),Z5358,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2428,(R (R Z5737 u102 102) u127 127),Z2428,Z2428⟩,⟨Z3471,Z6740,Z3471,Z3471⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z4899,(R Z7610 u116 116),(R (R Z621 u5 5) u15 15)⟩,⟨Z1656,(R Z5443 u102 102),Z1656,Z1656⟩,⟨(R Z2661 u116 116),(R Z5859 u127 127),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3776,Z6849,Z3776,Z3776⟩⟩,⟨⟨(R Z887 u20 20),Z5036,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u108 Z1855 108),(R (R Z5531 u93 93) u127 127),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2884,Z6136,Z2884,Z2884⟩,⟨Z4064,Z6962,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4510 u127 127),Z7191,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1182,Z5305,Z1182,Z1182⟩,⟨(R u108 Z2221 108),(R Z5646 u127 127),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6514,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z452,(R Z4802 u102 102),Z7415,Z452⟩,⟨(R u92 Z1433 92),(R (R Z5378 u42 42) u106 106),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R u108 Z2486 108),(R (R Z5765 u42 42) u106 106),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3570,Z6761,Z3570,Z3570⟩⟩,⟨⟨(R u46 Z665 46),Z4950,Z7662,(R u46 Z665 46)⟩,⟨Z1712,(R (R Z5469 u42 42) u106 106),Z1712,Z1712⟩,⟨(R Z2689 u20 20),Z5962,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3827,Z6868,Z3827,Z3827⟩⟩,⟨⟨Z909,Z5200,Z909,Z909⟩,⟨(R Z1920 u102 102),(R (R (R (R Z5550 u42 42) u93 93) u106 106) u127 127),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2929 u116 116),(R Z6226 u116 116),(R Z2929 u116 116),(R Z2929 u116 116)⟩,⟨(R (R Z4216 u42 42) u106 106),Z7017,(R (R Z4216 u42 42) u106 106),(R (R Z4216 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4570 u42 42) u106 106),Z7229,Z247⟩,⟨(R Z1232 u87 87),Z5322,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u108 (R Z2290 u106 106) 108),(R (R Z5668 u42 42) u106 106),(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,⟨Z3333,(R Z6622 u116 116),Z3333,Z3333⟩⟩,⟨⟨Z503,(R (R Z4839 u42 42) u106 106),Z7465,Z503⟩,⟨(R u126 Z1545 126),Z5406,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2544 121),(R (R Z5781 u42 42) u106 106),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3620,Z6785,Z3620,Z3620⟩⟩,⟨⟨Z771,(R Z4973 u93 93),(R Z7780 u116 116),Z771⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5493 u127 127),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨Z2767,Z6006,Z2767,Z2767⟩,⟨Z3868,Z6893,Z3868,Z3868⟩⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),(R Z5223 u93 93),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u71 Z2013 71),(R Z5577 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2958 121),Z6314,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4300,Z7054,Z4300,Z4300⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4314 u93 93),Z7061,(R u1 Z7 1)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z5230 u93 93),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u71 Z2022 71),(R Z5582 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),Z6354,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z284,Z4590,(R Z7246 u116 116),Z284⟩,⟨(R u57 Z1245 57),(R Z5327 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2295,Z5694,Z2295,Z2295⟩,⟨Z3351,Z6654,Z3351,Z3351⟩⟩,⟨⟨Z535,(R Z4852 u102 102),(R Z7472 u116 116),Z535⟩,⟨(R u23 Z1555 23),(R Z5414 u127 127),(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨Z2560,(R (R Z5786 u42 42) u106 106),Z2560,Z2560⟩,⟨Z3644,(R Z6791 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z795,(R Z4980 u102 102),(R Z7796 u116 116),Z795⟩,⟨Z1797,(R Z5498 u127 127),Z1797,Z1797⟩,⟨(R u126 Z2803 126),(R Z6022 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3883,(R Z6899 u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4368 u127 127),Z7100,(R u65 Z31 65)⟩,⟨Z1079,(R Z5257 u127 127),Z1079,Z1079⟩,⟨Z2075,(R (R Z5607 u102 102) u127 127),Z2075,Z2075⟩,⟨(R u121 Z3046 121),Z6422,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4702,(R Z7281 u116 116),(R u71 Z362 71)⟩,⟨(R u92 Z1328 92),Z5346,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R (R Z5712 u42 42) u102 102) u106 106),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3427,Z6722,Z3427,Z3427⟩⟩,⟨⟨(R u108 (R u92 Z582 92) 108),Z4878,Z7539,(R u108 (R u92 Z582 92) 108)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5432 u102 102),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2632,Z5832,Z2632,Z2632⟩,⟨Z3719,Z6818,Z3719,Z3719⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5011 u102 102) u127 127),(R Z7832 u116 116),(R u65 Z851 65)⟩,⟨Z1830,(R Z5516 u93 93),Z1830,Z1830⟩,⟨(R u23 Z2843 23),Z6070,(R u23 Z2843 23),(R u23 Z2843 23)⟩,⟨Z4022,Z6921,Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4432 u42 42) u106 106),Z7153,(R u65 Z63 65)⟩,⟨Z1128,Z5288,Z1128,Z1128⟩,⟨(R u121 Z2126 121),Z5629,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3195 126),Z6476,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4782,Z7334,(R u65 Z415 65)⟩,⟨Z1385,(R Z5366 u102 102),Z1385,Z1385⟩,⟨(R (R Z2450 u79 79) u127 127),(R (R Z5753 u42 42) u106 106),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3493,(R Z6746 u116 116),Z3493,Z3493⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z4927 u42 42) u106 106),Z7620,(R (R Z649 u79 79) u93 93)⟩,⟨(R u1 Z1672 1),(R (R (R Z5454 u42 42) u102 102) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2667,Z5864,Z2667,Z2667⟩,⟨Z3787,Z6855,Z3787,Z3787⟩⟩,⟨⟨(R u84 Z892 84),Z5049,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1871,(R (R Z5538 u93 93) u102 102),Z1871,Z1871⟩,⟨(R (R Z2900 u54 54) u64 64),Z6172,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R (R Z4084 u42 42) u106 106),Z6975,(R (R Z4084 u42 42) u106 106),(R (R Z4084 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R Z4528 u102 102),(R Z7200 u116 116),(R (R Z163 u3 3) u8 8)⟩,⟨(R (R Z1208 u8 8) u20 20),Z5310,(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨(R u108 Z2273 108),(R Z5651 u127 127),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u126 Z3303 126),Z6572,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z478,(R Z4813 u93 93),(R Z7421 u116 116),Z478⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5389 u127 127),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u108 Z2499 108),(R (R Z5770 u42 42) u106 106),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3589,Z6767,Z3589,Z3589⟩⟩,⟨⟨Z683,(R Z4955 u102 102),(R Z7703 u116 116),Z683⟩,⟨Z1754,Z5476,Z1754,Z1754⟩,⟨Z2735,Z5978,Z2735,Z2735⟩,⟨Z3837,(R Z6876 u116 116),Z3837,Z3837⟩⟩,⟨⟨Z932,Z5209,Z932,Z932⟩,⟨(R u46 Z1926 46),(R Z5563 u93 93),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u57 Z2947 57),Z6252,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4246,Z7038,Z4246,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4322,Z7073,(R u65 Z19 65)⟩,⟨(R u23 Z1025 23),(R (R Z5234 u93 93) u127 127),(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨Z2041,(R (R Z5586 u93 93) u127 127),Z2041,Z2041⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6370,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z294,Z4616,Z7260,Z294⟩,⟨(R u121 Z1276 121),(R Z5333 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2304 46),Z5699,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3357,Z6686,Z3357,Z3357⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4860 u42 42) u106 106),Z7492,(R Z544 u79 79)⟩,⟨(R u23 Z1562 23),(R Z5419 u93 93),(R u23 Z1562 23),(R u23 Z1562 23)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5802,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3651,Z6797,Z3651,Z3651⟩⟩,⟨⟨Z800,Z4984,Z7803,Z800⟩,⟨Z1813,Z5504,Z1813,Z1813⟩,⟨(R u126 Z2816 126),Z6032,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3974,Z6903,Z3974,Z3974⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4384 u42 42) u93 93) u106 106),Z7111,Z35⟩,⟨Z1103,(R (R Z5268 u42 42) u106 106),Z1103,Z1103⟩,⟨(R Z2079 u102 102),(R (R Z5611 u42 42) u106 106),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z3059 121),Z6430,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4718 u127 127),Z7293,(R u71 Z366 71)⟩,⟨(R Z1362 u28 28),Z5350,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R (R (R Z5716 u42 42) u102 102) u106 106) u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3441,Z6726,Z3441,Z3441⟩⟩,⟨⟨(R u108 (R u92 Z588 92) 108),Z4891,(R Z7550 u116 116),(R u108 (R u92 Z588 92) 108)⟩,⟨(R u92 Z1638 92),Z5436,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2652,(R Z5852 u127 127),Z2652,Z2652⟩,⟨Z3756,Z6823,Z3756,Z3756⟩⟩,⟨⟨Z859,(R (R Z5015 u42 42) u106 106),(R Z7848 u116 116),Z859⟩,⟨(R Z1843 u44 44),(R (R Z5520 u93 93) u127 127),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2863,Z6102,Z2863,Z2863⟩,⟨Z4036,Z6937,Z4036,Z4036⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4468 u127 127),(R Z7161 u116 116),(R u65 Z67 65)⟩,⟨(R u23 (R u7 Z1139 7) 23),(R Z5297 u127 127),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨Z2207,Z5638,Z2207,Z2207⟩,⟨(R u126 Z3201 126),Z6490,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4792,(R Z7375 u116 116),(R u65 Z424 65)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5371 u102 102),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2454,(R (R Z5758 u42 42) u106 106),Z2454,Z2454⟩,⟨Z3528,Z6752,Z3528,Z3528⟩⟩,⟨⟨Z653,Z4939,Z7636,Z653⟩,⟨(R u65 Z1695 65),(R Z5462 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2672,(R Z5868 u127 127),Z2672,Z2672⟩,⟨Z3800,Z6860,Z3800,Z3800⟩⟩,⟨⟨(R u84 Z902 84),(R Z5055 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1894 u5 5) u39 39),(R (R (R Z5543 u42 42) u93 93) u106 106),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨Z2914,Z6184,Z2914,Z2914⟩,⟨Z4108,(R Z6990 u116 116),Z4108,Z4108⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4548 u102 102),Z7206,(R u84 Z186 84)⟩,⟨Z1222,Z5314,Z1222,Z1222⟩,⟨(R u108 Z2277 108),(R Z5658 u102 102),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R Z3315 u127 127),Z6584,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z489 u106 106),(R (R Z4825 u93 93) u127 127),(R Z7442 u116 116),(R Z489 u106 106)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5394,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),(R (R Z5774 u42 42) u106 106),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,Z6773,Z3596,Z3596⟩⟩,⟨⟨(R Z700 u110 110),Z4964,Z7713,(R Z700 u110 110)⟩,⟨(R Z1762 u106 106),Z5484,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5988,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3859,Z6885,Z3859,Z3859⟩⟩,⟨⟨(R u84 Z947 84),Z5216,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u46 Z1933 46),(R Z5570 u93 93),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u121 Z2951 121),Z6276,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4260 u93 93),Z7042,(R Z4260 u93 93),(R Z4260 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4334,Z7079,(R u65 Z23 65)⟩,⟨Z1041,Z5239,Z1041,Z1041⟩,⟨(R (R Z2052 u8 8) u39 39),Z5592,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u57 Z3021 57),(R Z6396 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4654,Z7266,(R Z298 u102 102)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5337 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2334,Z5703,Z2334,Z2334⟩,⟨Z3376,Z6713,Z3376,Z3376⟩⟩,⟨⟨Z548,(R (R Z4864 u42 42) u106 106),Z7513,Z548⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5423 u93 93),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R Z2608 u116 116),Z5809,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3670,Z6806,Z3670,Z3670⟩⟩,⟨⟨(R Z809 u79 79),(R Z4991 u102 102),Z7811,(R Z809 u79 79)⟩,⟨Z1817,(R Z5508 u127 127),Z1817,Z1817⟩,⟨Z2827,Z6046,Z2827,Z2827⟩,⟨Z3988,Z6910,Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4404 u93 93),Z7137,(R u1 Z39 1)⟩,⟨Z1114,(R (R Z5272 u42 42) u106 106),Z1114,Z1114⟩,⟨Z2083,(R (R Z5615 u42 42) u106 106),Z2083,Z2083⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6442 u116 116),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4737 u93 93),Z7300,(R u71 Z370 71)⟩,⟨(R Z1366 u28 28),Z5355,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2423 u15 15) u39 39),(R Z5726 u102 102),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3449,Z6735,Z3449,Z3449⟩⟩,⟨⟨(R u108 (R u92 Z592 92) 108),Z4895,Z7598,(R u108 (R u92 Z592 92) 108)⟩,⟨(R u92 Z1649 92),Z5440,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2658,(R Z5856 u127 127),Z2658,Z2658⟩,⟨Z3763,Z6832,Z3763,Z3763⟩⟩,⟨⟨Z884,(R (R Z5019 u42 42) u106 106),Z884,Z884⟩,⟨(R u108 Z1849 108),(R Z5527 u93 93),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6124,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨Z4056,Z6950,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4486,Z7176,(R u65 Z71 65)⟩,⟨(R u23 (R u7 Z1146 7) 23),Z5301,(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨(R u108 Z2217 108),Z5643,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u126 Z3208 126),Z6502,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4798 u127 127),Z7402,(R u65 Z431 65)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R Z5375 u42 42) u106 106),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u46 Z2469 46),(R (R Z5762 u42 42) u106 106),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3564,Z6757,Z3564,Z3564⟩⟩,⟨⟨(R u46 Z659 46),Z4945,Z7654,(R u46 Z659 46)⟩,⟨(R u65 Z1703 65),(R (R Z5466 u42 42) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2680,(R Z5872 u127 127),Z2680,Z2680⟩,⟨Z3806,Z6864,Z3806,Z3806⟩⟩,⟨⟨(R u84 Z906 84),Z5196,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1911,(R (R (R Z5547 u42 42) u93 93) u106 106),Z1911,Z1911⟩,⟨(R Z2926 u116 116),Z6192,(R Z2926 u116 116),(R Z2926 u116 116)⟩,⟨Z4196,(R Z7007 u116 116),Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4562 u42 42) u106 106),Z7224,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1226 84),Z5318,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 Z2287 108),(R (R Z5665 u42 42) u106 106),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3323,Z6600,Z3323,Z3323⟩⟩,⟨⟨Z493,Z4836,(R Z7459 u116 116),Z493⟩,⟨(R u126 Z1541 126),Z5400,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2538 121),(R (R (R Z5778 u42 42) u106 106) u127 127),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3616,Z6780,Z3616,Z3616⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4968 u93 93) u102 102),(R Z7774 u116 116),(R Z704 u110 110)⟩,⟨Z1773,Z5489,Z1773,Z1773⟩,⟨Z2761,Z6000,Z2761,Z2761⟩,⟨Z3863,Z6889,Z3863,Z3863⟩⟩,⟨⟨(R u84 Z997 84),Z5220,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2007 71),(R Z5574 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2955 121),Z6300,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4276 u42 42) u106 106),Z7048,(R (R Z4276 u42 42) u106 106),(R (R Z4276 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4356,Z7088,(R u65 Z27 65)⟩,⟨(R Z1074 u93 93),Z5245,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2062,(R Z5600 u102 102),Z2062,Z2062⟩,⟨(R u57 Z3031 57),Z6408,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4686,Z7272,(R u71 Z326 71)⟩,⟨(R u92 Z1316 92),(R Z5341 u102 102),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R Z2345 u110 110),(R (R (R Z5708 u42 42) u102 102) u106 106),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3417,Z6717,Z3417,Z3417⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4868,Z7533,(R (R Z570 u28 28) u44 44)⟩,⟨Z1606,(R Z5427 u93 93),Z1606,Z1606⟩,⟨Z2613,Z5817,Z2613,Z2613⟩,⟨Z3696,Z6812,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z843 65),(R Z5001 u127 127),Z7824,(R u65 Z843 65)⟩,⟨Z1822,(R Z5512 u93 93),Z1822,Z1822⟩,⟨(R u23 Z2834 23),Z6056,(R u23 Z2834 23),(R u23 Z2834 23)⟩,⟨(R Z4006 u102 102),Z6917,(R Z4006 u102 102),(R Z4006 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4420 u93 93) u127 127),Z7146,(R u1 Z43 1)⟩,⟨Z1124,(R (R (R Z5276 u42 42) u106 106) u127 127),Z1124,Z1124⟩,⟨(R Z2105 u42 42),Z5625,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u108 (R u92 Z3107 92) 108),Z6452,(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨(R u1 Z396 1),Z4769,Z7323,(R u1 Z396 1)⟩,⟨(R u92 Z1375 92),Z5361,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2429,(R (R Z5746 u102 102) u127 127),Z2429,Z2429⟩,⟨Z3472,Z6741,Z3472,Z3472⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),Z4901,Z7612,(R (R Z625 u5 5) u15 15)⟩,⟨Z1659,(R (R Z5444 u42 42) u106 106),Z1659,Z1659⟩,⟨(R Z2662 u116 116),Z5860,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3778,Z6850,Z3778,Z3778⟩⟩,⟨⟨(R Z888 u20 20),Z5040,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1857,(R (R (R (R Z5532 u42 42) u93 93) u102 102) u106 106),Z1857,Z1857⟩,⟨Z2885,Z6138,Z2885,Z2885⟩,⟨(R Z4068 u93 93),Z6964,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4514 u42 42) u102 102) u106 106),Z7193,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u23 Z1184 23),(R Z5306 u127 127),(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨(R u108 Z2222 108),Z5647,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6522,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z461,(R (R Z4803 u42 42) u106 106),Z7416,Z461⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R Z5379 u42 42) u106 106),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u108 Z2487 108),(R (R Z5766 u42 42) u106 106),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3572,(R Z6762 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u46 Z670 46),(R Z4951 u127 127),Z7668,(R u46 Z670 46)⟩,⟨Z1724,(R (R Z5470 u42 42) u106 106),Z1724,Z1724⟩,⟨(R Z2691 u20 20),Z5964,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3828,Z6869,Z3828,Z3828⟩⟩,⟨⟨Z910,Z5202,Z910,Z910⟩,⟨(R Z1921 u102 102),(R (R Z5558 u93 93) u127 127),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2930 u116 116),Z6240,(R Z2930 u116 116),(R Z2930 u116 116)⟩,⟨Z4220,(R Z7020 u116 116),Z4220,Z4220⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4578 u42 42) u106 106),Z7232,Z267⟩,⟨Z1235,Z5323,Z1235,Z1235⟩,⟨(R u108 (R Z2291 u106 106) 108),(R (R Z5669 u42 42) u106 106),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3335,Z6632,Z3335,Z3335⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z4841,(R Z7466 u116 116),(R (R Z514 u3 3) u15 15)⟩,⟨(R u126 Z1546 126),(R Z5407 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2547 121),(R (R (R Z5782 u42 42) u106 106) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3632,Z6786,Z3632,Z3632⟩⟩,⟨⟨Z774,(R Z4974 u93 93),Z7782,Z774⟩,⟨(R Z1789 u3 3),Z5494,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2769,Z6008,Z2769,Z2769⟩,⟨Z3875,Z6894,Z3875,Z3875⟩⟩,⟨⟨(R u84 Z1002 84),(R (R Z5224 u93 93) u102 102),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2016 71),(R Z5578 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2959 121),Z6318,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4304,Z7055,Z4304,Z4304⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4316 u93 93),Z7069,(R u1 Z16 1)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z5231 u93 93),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u71 Z2023 71),(R (R Z5583 u93 93) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2964 121),Z6356,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z285,Z4602,Z7257,Z285⟩,⟨(R u57 Z1248 57),(R Z5328 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2297 46),Z5695,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3352,Z6664,Z3352,Z3352⟩⟩,⟨⟨(R Z540 u79 79),(R Z4854 u102 102),(R Z7477 u116 116),(R Z540 u79 79)⟩,⟨Z1557,Z5415,Z1557,Z1557⟩,⟨Z2576,(R (R (R Z5787 u42 42) u106 106) u127 127),Z2576,Z2576⟩,⟨Z3645,Z6793,Z3645,Z3645⟩⟩,⟨⟨Z797,(R (R Z4981 u42 42) u106 106),Z7798,Z797⟩,⟨Z1799,Z5500,Z1799,Z1799⟩,⟨(R u126 Z2807 126),(R Z6024 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3884,Z6900,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4372 u93 93),Z7104,(R u65 Z32 65)⟩,⟨Z1082,(R (R (R Z5258 u42 42) u102 102) u106 106),Z1082,Z1082⟩,⟨Z2076,(R (R Z5608 u42 42) u106 106),Z2076,Z2076⟩,⟨(R u121 Z3047 121),Z6424,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4704,(R Z7285 u116 116),(R u71 Z363 71)⟩,⟨Z1339,Z5347,Z1339,Z1339⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R (R Z5713 u42 42) u102 102) u106 106),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3430,Z6723,Z3430,Z3430⟩⟩,⟨⟨Z583,Z4881,Z7541,Z583⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5433 u42 42) u106 106),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2634,Z5835,Z2634,Z2634⟩,⟨Z3722,Z6820,Z3722,Z3722⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5012 u42 42) u106 106),(R Z7835 u116 116),(R u65 Z853 65)⟩,⟨Z1831,(R Z5517 u93 93),Z1831,Z1831⟩,⟨Z2852,Z6074,Z2852,Z2852⟩,⟨Z4026,Z6923,Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4452,Z7155,(R u65 Z64 65)⟩,⟨(R u23 (R u7 Z1132 7) 23),Z5289,(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨(R u121 Z2128 121),(R Z5631 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3197 126),Z6484,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4783 u127 127),Z7344,(R u65 Z418 65)⟩,⟨Z1387,(R Z5367 u102 102),Z1387,Z1387⟩,⟨(R (R Z2451 u79 79) u127 127),(R (R Z5755 u42 42) u106 106),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3495,Z6748,Z3495,Z3495⟩⟩,⟨⟨(R Z650 u93 93),Z4932,Z7624,(R Z650 u93 93)⟩,⟨(R u65 Z1689 65),(R Z5456 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,(R Z5865 u127 127),Z2668,Z2668⟩,⟨Z3789,Z6856,Z3789,Z3789⟩⟩,⟨⟨(R u84 Z894 84),(R Z5050 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1879,(R (R Z5540 u93 93) u102 102),Z1879,Z1879⟩,⟨(R (R Z2902 u54 54) u64 64),Z6174,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨Z4088,(R Z6980 u116 116),Z4088,Z4088⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z4540 u102 102),Z7202,(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u84 Z1219 84),(R Z5311 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2274 108),(R Z5652 u127 127),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u126 Z3304 126),Z6574,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z483,(R (R Z4815 u93 93) u102 102),Z7422,Z483⟩,⟨(R u92 Z1443 92),Z5390,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2500,(R (R Z5771 u42 42) u106 106),Z2500,Z2500⟩,⟨Z3591,Z6770,Z3591,Z3591⟩⟩,⟨⟨Z684,(R (R Z4956 u42 42) u106 106),Z7704,Z684⟩,⟨(R (R Z1759 u102 102) u106 106),Z5479,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5980,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3839,(R Z6881 u116 116),Z3839,Z3839⟩⟩,⟨⟨(R u23 Z935 23),Z5210,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z1928,(R (R Z5565 u93 93) u127 127),Z1928,Z1928⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6260,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4248,Z7039,Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4326 u102 102),Z7074,(R u65 Z20 65)⟩,⟨(R u23 Z1027 23),Z5235,(R u23 Z1027 23),(R u23 Z1027 23)⟩,⟨Z2042,(R Z5587 u102 102),Z2042,Z2042⟩,⟨Z3018,Z6374,Z3018,Z3018⟩⟩,⟨⟨(R Z295 u102 102),(R Z4618 u127 127),(R Z7263 u116 116),(R Z295 u102 102)⟩,⟨(R u121 Z1277 121),(R Z5334 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2308,Z5700,Z2308,Z2308⟩,⟨Z3359,(R Z6702 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4861 u42 42) u106 106),Z7503,(R Z545 u79 79)⟩,⟨Z1566,(R (R Z5420 u93 93) u102 102),Z1566,Z1566⟩,⟨(R (R Z2586 u54 54) u58 58),Z5804,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3658,Z6798,Z3658,Z3658⟩⟩,⟨⟨(R Z805 u79 79),Z4985,(R Z7806 u116 116),(R Z805 u79 79)⟩,⟨Z1814,(R Z5505 u127 127),Z1814,Z1814⟩,⟨(R Z2821 u102 102),Z6034,(R Z2821 u102 102),(R Z2821 u102 102)⟩,⟨Z3976,Z6905,Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4386 u93 93),Z7113,(R u1 Z36 1)⟩,⟨Z1105,(R (R Z5269 u42 42) u106 106),Z1105,Z1105⟩,⟨(R Z2080 u102 102),(R (R Z5612 u42 42) u106 106),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u121 Z3060 121),Z6432,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4720 u127 127),Z7295,(R u71 Z367 71)⟩,⟨(R Z1363 u28 28),(R Z5351 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2401,(R Z5720 u102 102),Z2401,Z2401⟩,⟨Z3443,Z6731,Z3443,Z3443⟩⟩,⟨⟨(R u92 Z589 92),Z4892,(R Z7564 u116 116),(R u92 Z589 92)⟩,⟨(R u92 Z1643 92),Z5437,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2655,Z5853,Z2655,Z2655⟩,⟨Z3757,Z6826,Z3757,Z3757⟩⟩,⟨⟨Z864,(R (R Z5016 u42 42) u106 106),(R Z7852 u116 116),Z864⟩,⟨Z1845,(R (R Z5521 u93 93) u102 102),Z1845,Z1845⟩,⟨(R (R Z2873 u87 87) u127 127),Z6110,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,⟨Z4038,Z6939,Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4472 u102 102),(R Z7165 u116 116),(R u65 Z68 65)⟩,⟨(R u23 (R u7 Z1141 7) 23),Z5298,(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨(R Z2212 u44 44),Z5639,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3203 126),Z6492,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4793,Z7378,(R u65 Z427 65)⟩,⟨(R u92 Z1424 92),(R (R Z5372 u102 102) u127 127),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R u46 Z2456 46),(R (R Z5759 u42 42) u106 106),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3530,Z6753,Z3530,Z3530⟩⟩,⟨⟨Z654,Z4940,(R Z7641 u116 116),Z654⟩,⟨(R u65 Z1698 65),(R (R Z5463 u102 102) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2674,Z5869,Z2674,Z2674⟩,⟨Z3801,(R Z6861 u116 116),Z3801,Z3801⟩⟩,⟨⟨(R u84 Z903 84),(R Z5056 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1897 u5 5) u39 39),(R (R (R Z5544 u42 42) u93 93) u106 106),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨Z2920,Z6186,Z2920,Z2920⟩,⟨Z4114,Z7001,Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4554 u42 42) u106 106),(R Z7213 u116 116),(R u84 Z187 84)⟩,⟨Z1223,Z5315,Z1223,Z1223⟩,⟨(R u108 Z2278 108),(R (R Z5662 u102 102) u127 127),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3317,Z6592,Z3317,Z3317⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4828 u42 42) u106 106),Z7453,(R Z490 u106 106)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5396 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),(R (R Z5775 u42 42) u106 106),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,Z6774,Z3613,Z3613⟩⟩,⟨⟨(R Z701 u110 110),(R Z4965 u127 127),(R Z7716 u116 116),(R Z701 u110 110)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5485,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2748,Z5994,Z2748,Z2748⟩,⟨Z3860,Z6886,Z3860,Z3860⟩⟩,⟨⟨(R u84 Z952 84),Z5217,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u46 Z1935 46),(R (R Z5571 u93 93) u127 127),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z2952 121),(R Z6288 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4266,Z7044,Z4266,Z4266⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4342,(R Z7080 u116 116),(R u65 Z24 65)⟩,⟨Z1056,Z5241,Z1056,Z1056⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z5597 u127 127),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u57 Z3022 57),Z6398,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4666,Z7267,(R u71 Z318 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5338 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2336,(R Z5704 u127 127),Z2336,Z2336⟩,⟨Z3378,Z6714,Z3378,Z3378⟩⟩,⟨⟨Z551,(R (R Z4865 u42 42) u106 106),Z7515,Z551⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R Z5424 u93 93),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R Z2610 u116 116),(R Z5810 u127 127),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3689,Z6809,Z3689,Z3689⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4992 u42 42) u106 106),(R Z7815 u116 116),(R u1 Z814 1)⟩,⟨Z1818,(R Z5509 u93 93),Z1818,Z1818⟩,⟨(R u23 Z2829 23),Z6048,(R u23 Z2829 23),(R u23 Z2829 23)⟩,⟨Z3992,Z6911,Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4412 u93 93),Z7140,(R u1 Z40 1)⟩,⟨Z1118,(R (R Z5273 u42 42) u106 106),Z1118,Z1118⟩,⟨(R u57 Z2095 57),(R (R (R Z5616 u42 42) u106 106) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6446,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z386,(R (R Z4741 u42 42) u106 106),Z7308,Z386⟩,⟨(R u92 Z1370 92),Z5356,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z5732 u102 102),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3469,Z6737,Z3469,Z3469⟩⟩,⟨⟨Z599,Z4896,Z7599,Z599⟩,⟨(R u92 Z1650 92),Z5441,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨Z2659,Z5857,Z2659,Z2659⟩,⟨Z3764,(R Z6837 u116 116),Z3764,Z3764⟩⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5020 u42 42) u106 106) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1851,(R Z5529 u93 93),Z1851,Z1851⟩,⟨(R (R Z2877 u87 87) u127 127),Z6126,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩,⟨Z4060,Z6952,Z4060,Z4060⟩⟩⟩,⟨⟨⟨Z87,Z4506,Z7188,Z87⟩,⟨(R u23 (R u7 Z1148 7) 23),(R Z5302 u127 127),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨(R u108 Z2219 108),Z5644,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6506,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z436,(R Z4799 u93 93),(R Z7409 u116 116),Z436⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5376 u42 42) u106 106),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z5763 u42 42) u106 106),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3566,Z6758,Z3566,Z3566⟩⟩,⟨⟨(R u46 Z661 46),Z4947,(R Z7658 u116 116),(R u46 Z661 46)⟩,⟨(R u65 Z1704 65),(R (R Z5467 u42 42) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2683,Z5954,Z2683,Z2683⟩,⟨Z3823,Z6866,Z3823,Z3823⟩⟩,⟨⟨Z907,(R Z5197 u102 102),Z907,Z907⟩,⟨Z1914,(R (R (R Z5548 u42 42) u93 93) u106 106),Z1914,Z1914⟩,⟨(R Z2927 u116 116),Z6200,(R Z2927 u116 116),(R Z2927 u116 116)⟩,⟨(R Z4200 u93 93),(R Z7014 u116 116),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4564 u42 42) u106 106),(R Z7225 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1227 84),Z5319,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 Z2288 108),(R (R Z5666 u42 42) u106 106),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3326,Z6602,Z3326,Z3326⟩⟩,⟨⟨Z496,(R Z4837 u127 127),Z7461,Z496⟩,⟨(R u126 Z1542 126),Z5403,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2541 121),(R (R Z5779 u42 42) u106 106),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3617,Z6782,Z3617,Z3617⟩⟩,⟨⟨Z758,(R (R (R Z4969 u42 42) u93 93) u106 106),Z7775,Z758⟩,⟨Z1779,Z5491,Z1779,Z1779⟩,⟨Z2764,Z6002,Z2764,Z2764⟩,⟨Z3864,Z6890,Z3864,Z3864⟩⟩,⟨⟨(R u92 (R u84 Z998 84) 92),(R Z5221 u127 127),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u71 Z2010 71),(R Z5575 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2956 121),Z6302,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4278,Z7050,Z4278,Z4278⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4360,Z7089,(R u65 Z28 65)⟩,⟨(R (R Z1075 u87 87) u93 93),(R Z5246 u127 127),(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨Z2064,(R Z5601 u102 102),Z2064,Z2064⟩,⟨(R u57 Z3032 57),Z6414,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4688,Z7273,(R u71 Z329 71)⟩,⟨(R u92 Z1317 92),(R (R Z5342 u42 42) u106 106),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R Z2346 u110 110),(R (R (R Z5709 u42 42) u102 102) u106 106),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3422,Z6718,Z3422,Z3422⟩⟩,⟨⟨(R u92 Z578 92),Z4871,Z7534,(R u92 Z578 92)⟩,⟨Z1614,(R Z5428 u93 93),Z1614,Z1614⟩,⟨Z2619,Z5823,Z2619,Z2619⟩,⟨Z3703,Z6813,Z3703,Z3703⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5002 u42 42) u102 102) u106 106),(R Z7825 u116 116),(R u65 Z845 65)⟩,⟨Z1824,(R Z5513 u93 93),Z1824,Z1824⟩,⟨Z2836,Z6058,Z2836,Z2836⟩,⟨(R Z4008 u102 102),Z6918,(R Z4008 u102 102),(R Z4008 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4422,Z7147,(R u1 Z44 1)⟩,⟨Z1125,(R Z5284 u127 127),Z1125,Z1125⟩,⟨(R u121 Z2121 121),Z5626,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u108 (R u92 Z3116 92) 108),Z6460,(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4770 u93 93),Z7325,(R u1 Z398 1)⟩,⟨(R u92 Z1377 92),(R Z5362 u127 127),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2432,(R Z5748 u102 102),Z2432,Z2432⟩,⟨Z3488,Z6742,Z3488,Z3488⟩⟩,⟨⟨Z632,(R Z4903 u127 127),Z7613,Z632⟩,⟨(R u1 Z1663 1),Z5449,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2663 u116 116),(R Z5861 u127 127),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3780,Z6851,Z3780,Z3780⟩⟩,⟨⟨Z889,(R Z5041 u127 127),Z889,Z889⟩,⟨(R u108 Z1859 108),(R (R Z5534 u93 93) u102 102),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2888,Z6150,Z2888,Z2888⟩,⟨(R Z4078 u102 102),Z6968,(R Z4078 u102 102),(R Z4078 u102 102)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4516 u42 42) u102 102) u106 106),Z7194,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u23 Z1186 23),Z5307,(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R u108 Z2223 108),Z5648,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6526 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z462 u42 42),Z4807,Z7417,(R Z462 u42 42)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R Z5380 u42 42) u106 106),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2489,(R (R (R Z5767 u42 42) u106 106) u127 127),Z2489,Z2489⟩,⟨Z3574,Z6763,Z3574,Z3574⟩⟩,⟨⟨Z679,(R Z4952 u93 93),(R Z7671 u116 116),Z679⟩,⟨(R Z1734 u42 42),(R (R Z5471 u42 42) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2692 u20 20),Z5968,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3829,Z6871,Z3829,Z3829⟩⟩,⟨⟨Z915,Z5205,Z915,Z915⟩,⟨(R Z1922 u102 102),(R Z5559 u93 93),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u57 Z2939 57),Z6244,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4232,(R Z7025 u116 116),Z4232,Z4232⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R Z4582 u42 42) u106 106),Z7233,(R (R Z268 u5 5) u8 8)⟩,⟨(R u57 Z1239 57),Z5324,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R Z2292 u106 106) 108),(R (R Z5670 u42 42) u106 106),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨Z3337,Z6634,Z3337,Z3337⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z4845,Z7468,(R (R Z515 u3 3) u15 15)⟩,⟨(R Z1547 u93 93),Z5409,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u121 Z2548 121),(R (R Z5783 u42 42) u106 106),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3633,Z6787,Z3633,Z3633⟩⟩,⟨⟨Z777,(R Z4977 u93 93),(R Z7785 u116 116),Z777⟩,⟨(R (R Z1790 u3 3) u39 39),Z5495,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨Z2770,Z6010,Z2770,Z2770⟩,⟨Z3880,Z6895,Z3880,Z3880⟩⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),(R (R (R Z5225 u42 42) u93 93) u106 106),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u71 Z2018 71),(R Z5579 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2960 121),Z6326,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4306,Z7056,Z4306,Z4306⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34042 ok34042)
