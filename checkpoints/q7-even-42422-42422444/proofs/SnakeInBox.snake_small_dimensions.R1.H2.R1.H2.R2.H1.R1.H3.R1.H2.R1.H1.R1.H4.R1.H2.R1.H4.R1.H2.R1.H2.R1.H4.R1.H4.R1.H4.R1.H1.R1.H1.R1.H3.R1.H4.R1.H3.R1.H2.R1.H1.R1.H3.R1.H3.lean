import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s22554 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7084360455804573614104) (lf 90117) (lf 90117)) (node (lf 15637815461) (lf 1026926274868363328) (lf 15637815461) (lf 15637815461)) (node (lf 1558297154224209946) (lf 7674737351848366751806) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3195211)) (node (node (lf 11610988677) (lf 8412526031313100505116) (lf 11610988677) (lf 11610988677)) (node (lf 11216124826914795126800) (lf 9150639029324633423974) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 9150666052579048063176) (lf 3506559)) (node (node (lf 100066162565254) (lf 8486322023603420708908) (lf 100066162565254) (lf 100066162565254)) (node (lf 11732417495893667069982) (lf 828753600296828940) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 203417570787378) (lf 900818890580885556)) (node (node (lf 10805829789) (lf 1053941275965440052) (lf 10805829789) (lf 10805829789)) (node (lf 1044949476249747592) (lf 8191246171619522560036) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 3162391) (lf 125353386082390))) (node (node (node (lf 4630585349) (lf 9150404799263056248856) (lf 4630585349) (lf 4630585349)) (node (lf 11611234467) (lf 1026930672914841672) (lf 11611234467) (lf 11611234467)) (node (lf 14899871904) (lf 15569977412) (lf 14899871904) (lf 14899871904)) (lf 3490139)) (node (node (lf 1433759) (lf 864776896402423836) (lf 1433759) (lf 1433759)) (node (lf 11289650596080848748562) (lf 720650711733633032) (lf 11289650596080848748562) (lf 11289650596080848748562)) (lf 16175177957) (lf 83571944112152)) (node (node (lf 828750302635278472) (lf 9150485875051465343020) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 141300197630113) (lf 828753600967917590) (lf 141300197630113) (lf 141300197630113)) (lf 141303956185273) (lf 1116991671687872523)) (node (node (lf 1351717) (lf 9150666023434607001652) (lf 1351717) (lf 1351717)) (node (lf 5436465227) (lf 127555698212902) (lf 5436465227) (lf 5436465227)) (lf 3326241) (lf 136348502523994))) (node (node (node (lf 1237127) (lf 1080947480969527320) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 8855491107652069310536) (lf 97318390292621) (lf 97318390292621)) (lf 129757943210148) (lf 3391851)) (node (node (lf 10805715085) (lf 1080949679992782876) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091751) (lf 792708305771692040) (lf 105015777091751) (lf 105015777091751)) (lf 61030076833871) (lf 85767946993675)) (node (node (lf 2214846487) (lf 8855473077860397006892) (lf 2214846487) (lf 2214846487)) (node (lf 56630151028807) (lf 8191246163922941165590) (lf 56630151028807) (lf 56630151028807)) (lf 2105585) (lf 105562176667712)) (node (node (lf 15369347237) (lf 100061598629942) (lf 15369347237) (lf 15369347237)) (node (lf 16040714443) (lf 936849889374634032) (lf 16040714443) (lf 16040714443)) (lf 3522861) (lf 1117019159478976523))) (node (node (node (lf 352267) (lf 9150666008041444212760) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 1117024657037197398) (lf 11879702699) (lf 11879702699)) (lf 136904835916005) (lf 3252619)) (node (node (lf 12147990661) (lf 9150666010240467468316) (lf 12147990661) (lf 12147990661)) (node (lf 12953526425) (lf 74772696825864) (lf 12953526425) (lf 12953526425)) (lf 202317723713584) (lf 94567060389932)) (node (node (lf 12819095703) (lf 864790090541957172) (lf 12819095703) (lf 12819095703)) (node (lf 40136939708425) (lf 1071957877122252832) (lf 40136939708425) (lf 40136939708425)) (lf 3227913) (lf 109960223178824)) (node (node (lf 15503515811) (lf 9150620988537844842550) (lf 15503515811) (lf 15503515811)) (node (lf 52232775721031) (lf 15570763844) (lf 52232775721031) (lf 52232775721031)) (lf 3375425) (lf 8412417942723020161048)))) (node (node (node (node (lf 286739) (lf 8412526029114077249560) (lf 286739) (lf 286739)) (node (lf 12416589961) (lf 1116998268757950528) (lf 12416589961) (lf 12416589961)) (node (lf 6376087639) (lf 999903577189843006) (lf 6376087639) (lf 6376087639)) (lf 3244369)) (node (node (lf 647199) (lf 9150395794262824747036) (lf 647199) (lf 647199)) (node (lf 12953460909) (lf 7305541231908302716936) (lf 12953460909) (lf 12953460909)) (lf 1630363545428901930) (lf 136348502523915)) (node (node (lf 48929945346057) (lf 7379562415175108132908) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819292335) (lf 101164465717260) (lf 12819292335) (lf 12819292335)) (lf 8121147447) (lf 98962086723595)) (node (node (lf 10805813393) (lf 1035926877187555380) (lf 10805813393) (lf 10805813393)) (node (lf 12175328513094792527882) (lf 1071946878650351652) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3326231) (lf 131950455947350))) (node (node (node (lf 9463472261) (lf 8633941001194523066392) (lf 9463472261) (lf 9463472261)) (node (lf 129204361715875) (lf 1117002666804428872) (lf 129204361715875) (lf 129204361715875)) (node (lf 6913040483) (lf 1044949476047454278) (lf 6913040483) (lf 6913040483)) (lf 3277151)) (node (node (lf 1187857) (lf 8855301932278463594524) (lf 1187857) (lf 1187857)) (node (lf 169328347856932) (lf 8781370829800298774536) (lf 169328347856932) (lf 169328347856932)) (lf 15906676909) (lf 1035911486239457304)) (node (node (lf 10404368998033136959498) (lf 1053936877918928940) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1153027619828400288) (lf 101165136642070) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 16712007864) (lf 100064618528822)) (node (node (lf 55528894275589) (lf 8412580088802280210486) (lf 55528894275589) (lf 55528894275589)) (node (lf 5302214727) (lf 7674737338654227218470) (lf 5302214727) (lf 5302214727)) (lf 3211559) (lf 1053967664244621323))) (node (node (node (lf 40133852209157) (lf 1053925882802683928) (lf 40133852209157) (lf 40133852209157)) (node (lf 1062946280693907596) (lf 126450683035734) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 61029808136231) (lf 3539307)) (node (node (lf 11879456905) (lf 1053928081825939484) (lf 11879456905) (lf 11879456905)) (node (lf 104465954168982) (lf 891813890416492552) (lf 104465954168982) (lf 104465954168982)) (lf 110620845065368920025317422) (lf 1080949679992307723)) (node (node (lf 4228112411) (lf 9150666019036560490540) (lf 4228112411) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 127553415872534) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3195139) (lf 105559156588555)) (node (node (lf 125906229502117) (lf 1080963973643943990) (lf 125906229502117) (lf 125906229502117)) (node (lf 1712209) (lf 96762929381424) (lf 1712209) (lf 1712209)) (lf 3277107) (lf 1117021359777448042))) (node (node (node (lf 1400971) (lf 774704903586414620) (lf 1400971) (lf 1400971)) (node (lf 12819226795) (lf 1117018059967332442) (lf 12819226795) (lf 12819226795)) (lf 132506789404873) (lf 3449251)) (node (node (lf 98966516727940) (lf 810742496698466348) (lf 98966516727940) (lf 98966516727940)) (node (lf 12819194011) (lf 891787498916200456) (lf 12819194011) (lf 12819194011)) (lf 132507057660081) (lf 1026915279751708683)) (node (node (lf 1318945) (lf 8855301945472603127860) (lf 1318945) (lf 1318945)) (node (lf 48933703852101) (lf 1044943975939096608) (lf 48933703852101) (lf 48933703852101)) (lf 3178765) (lf 1026930675532202056)) (node (node (lf 8486322024707295297670) (lf 900825484362317888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12618104422856315822150) (lf 999907981276201030) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 3522881) (lf 9150287705672744402968)))) (node (node (node (node (lf 1106053) (lf 9150395792063801491480) (lf 1106053) (lf 1106053)) (node (lf 828759099600830600) (lf 9150611986836148224064) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6376054815) (lf 108857557303364) (lf 6376054815) (lf 6376054815)) (lf 3424599)) (node (node (lf 1302673) (lf 819740900128636956) (lf 1302673) (lf 1302673)) (node (lf 12953460881) (lf 828744803935240200) (lf 12953460881) (lf 12953460881)) (lf 130857723322570) (lf 810731499300257799)) (node (node (lf 10330573015638421454856) (lf 8633941012189639344172) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 35738356162593) (lf 999876089399148556) (lf 35738356162593) (lf 35738356162593)) (lf 7986798679) (lf 1053941275965161479)) (node (node (lf 1335331) (lf 8486529193584326639668) (lf 1335331) (lf 1335331)) (node (lf 14027415693) (lf 8191147093527231856678) (lf 14027415693) (lf 14027415693)) (lf 3195163) (lf 125351037190151))) (node (node (node (lf 11074117765) (lf 8486403077401597247512) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 1117002666804461640) (lf 1417261) (lf 1417261)) (node (lf 7181492323) (lf 1044957172628963398) (lf 7181492323) (lf 7181492323)) (lf 3391845)) (node (node (lf 5435957261) (lf 8412616103305648078876) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 7305649318299359805448) (lf 1499191) (lf 1499191)) (lf 7584211051) (lf 1116976279532273688)) (node (node (lf 18143888236557) (lf 1035922479141044268) (lf 18143888236557) (lf 18143888236557)) (node (lf 6644359235) (lf 999900282413105174) (lf 6644359235) (lf 6644359235)) (lf 7449862207) (lf 1026920779927552054)) (node (node (lf 10773348927599370608644) (lf 9150449851752004452406) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 7449731143) (lf 999890383050309670) (lf 7449731143) (lf 7449731143)) (lf 3326247) (lf 1080989264223535204))) (node (node (node (lf 9740205138888510980100) (lf 8634103130781108699160) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719399) (lf 1035953265466703958) (lf 3288719399) (lf 3288719399)) (lf 13208400238163494748198) (lf 3408241)) (node (node (lf 14027202705) (lf 8634103132980131954716) (lf 14027202705) (lf 14027202705)) (node (lf 12953526455) (lf 127555697967112) (lf 12953526455) (lf 12953526455)) (lf 1080995317913796814) (lf 810742499986800684)) (node (node (lf 6375858207) (lf 819754094268170292) (lf 6375858207) (lf 6375858207)) (node (lf 127007486189767) (lf 101165405241370) (lf 127007486189767) (lf 127007486189767)) (lf 3350935) (lf 1026926277485690944)) (node (node (lf 1368103) (lf 1080963973643976758) (lf 1368103) (lf 1368103)) (node (lf 12396716465226540187664) (lf 936845485422542896) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3473717) (lf 1117024658312331376))) (node (node (node (lf 9887580933094851559428) (lf 8633850931400998748188) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1450033) (lf 1117021358502264922) (lf 1450033) (lf 1450033)) (lf 15638257865) (lf 3187075)) (node (node (lf 30238650343447) (lf 8633886968994110799916) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564735) (lf 936823495189987336) (lf 1564735) (lf 1564735)) (lf 9445818464107210014896) (lf 1053936877918584843)) (node (node (lf 18143888220177) (lf 8412616116499787612212) (lf 18143888220177) (lf 18143888220177)) (node (lf 12101460473106039095304) (lf 828753601907441700) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 3293453) (lf 1080973870792310856)) (node (node (lf 12416589991) (lf 8855337980866691924032) (lf 12416589991) (lf 12416589991)) (node (lf 48934106505241) (lf 114361558040656) (lf 48934106505241) (lf 48934106505241)) (lf 3162439) (lf 774702704563159064)))) (node (node (node (node (lf 1335435) (lf 8412535036313332006936) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 8855491103254022799424) (lf 1400875) (lf 1400875)) (node (lf 14966988961) (lf 111056580591684) (lf 14966988961) (lf 14966988961)) (lf 3342681)) (node (node (lf 1695883) (lf 8855256896282189807644) (lf 1695883) (lf 1695883)) (node (lf 3557187619) (lf 1044917586049024008) (lf 3557187619) (lf 3557187619)) (lf 16175177963) (lf 864774700399067160)) (node (node (lf 12416393367) (lf 8412616112101741101100) (lf 12416393367) (lf 12416393367)) (node (lf 106115691389089) (lf 7305631311597431685142) (lf 106115691389089) (lf 106115691389089)) (lf 206716307161176) (lf 1080962874132037639)) (node (node (lf 3422871587) (lf 8855473082258443518004) (lf 3422871587) (lf 3422871587)) (node (lf 129756332376204) (lf 909828290939273254) (lf 129756332376204) (lf 129756332376204)) (lf 3440925) (lf 128649974726667))) (node (node (node (lf 188423) (lf 83568924213272) (lf 188423) (lf 188423)) (node (lf 1351106279510458404) (lf 9150611991234194735176) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 195719848542244) (lf 130857453863000) (lf 195719848542244) (lf 195719848542244)) (lf 3359079)) (node (node (lf 3288604689) (lf 85767947468828) (lf 3288604689) (lf 3288604689)) (node (lf 11437260579116744491030) (lf 828753600028393480) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 62129856897071) (lf 810733698323546123)) (node (node (lf 10537361549) (lf 8486529189186280128556) (lf 10537361549) (lf 10537361549)) (node (lf 11953940559313576148996) (lf 891795194289618966) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 210014103650366) (lf 1116992772206690358)) (node (node (lf 125905692565667) (lf 8486403093894271664182) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966989007) (lf 101166478983210) (lf 14966989007) (lf 14966989007)) (lf 3375405) (lf 1053968765702455398))) (node (node (node (lf 7379382255801213173892) (lf 8855473066865280729112) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4228243499) (lf 1080990361923141718) (lf 4228243499) (lf 4228243499)) (lf 127558852591782) (lf 3539313)) (node (node (lf 12147990681) (lf 8855473069064303984668) (lf 12147990681) (lf 12147990681)) (node (lf 136901614297241) (lf 855758701897170952) (lf 136901614297241) (lf 136901614297241)) (lf 1080995317645164718) (lf 819749693805658123)) (node (node (lf 14966595743) (lf 8855256909476329340980) (lf 14966595743) (lf 14966595743)) (node (lf 126457663250566) (lf 891813892027105312) (lf 126457663250566) (lf 126457663250566)) (lf 3547567) (lf 1080969472745799744)) (node (node (lf 10847144912192639614982) (lf 8855464076158700388406) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1712329) (lf 891817192172601406) (lf 1712329) (lf 1712329)) (lf 3424567) (lf 7084252369413516525592))) (node (node (node (lf 95118293082253) (lf 7084360458003596869660) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446957) (lf 9150621013826612281444) (lf 62126769446957) (lf 62126769446957)) (lf 15638241481) (lf 3383707)) (node (node (lf 84023517438318590189256710) (lf 7379517379178834346028) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362592303) (lf 1071931485487562760) (lf 4362592303) (lf 4362592303)) (lf 9445818463007429755056) (lf 1116987274916986924)) (node (node (lf 10625473221738958618640) (lf 9150485879449511854132) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 128107132035209) (lf 90165859614756) (lf 128107132035209) (lf 128107132035209)) (lf 3244303) (lf 1117002667811340360)) (node (node (lf 15637880999) (lf 1035933474257289280) (lf 15637880999) (lf 15637880999)) (node (lf 6376087627) (lf 130854232637528) (lf 6376087627) (lf 6376087627)) (lf 3293511) (lf 8633850929201975492632))))) (node (node (node (node (node (lf 155653) (lf 7379508360984463310872) (lf 155653) (lf 155653)) (node (lf 12416491657) (lf 1035933474257322048) (lf 12416491657) (lf 12416491657)) (node (lf 745501) (lf 891817185730150462) (lf 745501) (lf 745501)) (lf 3244363)) (node (node (lf 11611119757) (lf 8486313007608072929308) (lf 11611119757) (lf 11611119757)) (node (lf 11879702701) (lf 9150666050922397696102) (lf 11879702701) (lf 11879702701)) (lf 1925227) (lf 3539327)) (node (node (lf 1253401) (lf 8633895976193365557292) (lf 1253401) (lf 1253401)) (node (lf 12953575607) (lf 1044926382410612748) (lf 12953575607) (lf 12953575607)) (lf 991351) (lf 900818886352863243)) (node (node (lf 106113677893785) (lf 1080962874132316212) (lf 106113677893785) (lf 106113677893785)) (node (lf 127557309112456) (lf 8781541981979301953572) (lf 127557309112456) (lf 127557309112456)) (lf 3227927) (lf 126452897726550))) (node (node (node (lf 2483134469) (lf 7379562404179991855128) (lf 2483134469) (lf 2483134469)) (node (lf 129204227498147) (lf 1035937872303800392) (lf 129204227498147) (lf 129204227498147)) (node (lf 17181687968) (lf 130857453862980) (lf 17181687968) (lf 17181687968)) (lf 3178845)) (node (node (lf 1695903) (lf 8412580074508629049372) (lf 1695903) (lf 1695903)) (node (lf 1482805) (lf 7305631303900850290696) (lf 1482805) (lf 1482805)) (lf 1974509) (lf 83568923705351)) (node (node (lf 1269787) (lf 94564040491052) (lf 1269787) (lf 1269787)) (node (lf 1153027620231119024) (lf 747680007421476886) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 17181909224) (lf 900819985864507399)) (node (node (lf 55528357404707) (lf 7379562420672666271798) (lf 55528357404707) (lf 55528357404707)) (node (lf 5436465223) (lf 1071957877524906022) (lf 5436465223) (lf 5436465223)) (lf 3195173) (lf 136347495645195))) (node (node (node (lf 1368199) (lf 1116976278525362200) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 9150639012831959007304) (lf 130303739076749) (lf 130303739076749)) (lf 1892455) (lf 3441003)) (node (node (lf 11879456909) (lf 1116978477548617756) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091735) (lf 7305703361494888349704) (lf 105015777091735) (lf 105015777091735)) (lf 61030076833839) (lf 85771235835932)) (node (node (lf 4228128799) (lf 9150620983040286703660) (lf 4228128799) (lf 4228128799)) (node (lf 56630687899719) (lf 8781541974282720559126) (lf 56630687899719) (lf 56630687899719)) (lf 17248952513) (lf 105558888153099)) (node (node (lf 12148056197) (lf 1026920777310191670) (lf 12148056197) (lf 12148056197)) (node (lf 14966972615) (lf 101166881636400) (lf 14966972615) (lf 14966972615)) (lf 3178801) (lf 1117019160754192486))) (node (node (node (lf 614411) (lf 6641602571436743295004) (lf 614411) (lf 614411)) (node (lf 12819243183) (lf 1035953265466703962) (lf 12819243183) (lf 12819243183)) (lf 128108608659657) (lf 3375481)) (node (node (lf 1286277) (lf 6715425585324827770924) (lf 1286277) (lf 1286277)) (node (lf 16711688377) (lf 999873890375729160) (lf 16711688377) (lf 16711688377)) (lf 1657386792661942320) (lf 94564040146951)) (node (node (lf 14966579351) (lf 8412580087702768582708) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852103) (lf 891800691847757856) (lf 48933703852103) (lf 48933703852103)) (lf 3260681) (lf 109957203165191)) (node (node (lf 15503581351) (lf 8855491097756464660534) (lf 15503581351) (lf 15503581351)) (node (lf 52232775720983) (lf 130854232637508) (lf 52232775720983) (lf 52232775720983)) (lf 3408193) (lf 8486204919017992585240)))) (node (node (node (node (lf 548883) (lf 8486313005409049673752) (lf 548883) (lf 548883)) (node (lf 15637881009) (lf 8486529200181396406336) (lf 15637881009) (lf 15637881009)) (node (lf 6376087631) (lf 1071984267414585406) (lf 6376087631) (lf 6376087631)) (lf 3342673)) (node (node (lf 81605370723245044590002182) (lf 7084369465202851627036) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879686289) (lf 630578720528236552) (lf 11879686289) (lf 11879686289)) (lf 1630361895557480490) (lf 702645113813434392)) (node (node (lf 48930482233353) (lf 864785692227010604) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819292319) (lf 891789696731480076) (lf 12819292319) (lf 12819292319)) (lf 974951) (lf 98965375369268)) (node (node (lf 12953329821) (lf 1053941275965472820) (lf 12953329821) (lf 12953329821)) (node (lf 15772278987) (lf 1071984265669754916) (lf 15772278987) (lf 15772278987)) (lf 3408153) (lf 131948912230411))) (node (node (node (lf 1122437) (lf 9150449835259330035736) (lf 1122437) (lf 1122437)) (node (lf 15772016811) (lf 1026930672914874440) (lf 15772016811) (lf 15772016811)) (node (lf 7181475939) (lf 999907975236354118) (lf 7181475939) (lf 7181475939)) (lf 3318163)) (node (node (lf 1140957193) (lf 9150449837458353291292) (lf 1140957193) (lf 1140957193)) (node (lf 20669964324) (lf 6125057697579801018376) (lf 20669964324) (lf 20669964324)) (lf 1941677) (lf 1035911484024225803)) (node (node (lf 10671595675) (lf 1080958476085805100) (lf 10671595675) (lf 10671595675)) (node (lf 4765294659) (lf 891813891356016662) (lf 4765294659) (lf 4765294659)) (lf 140754200363192) (lf 100061329932299)) (node (node (lf 10773132750418740527108) (lf 8486367065097252634678) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6375989323) (lf 891803991590617126) (lf 6375989323) (lf 6375989323)) (lf 3227943) (lf 1080989262411497479))) (node (node (node (lf 40133852274697) (lf 1080947480969560088) (lf 40133852274697) (lf 40133852274697)) (node (lf 1062944631225090188) (lf 128649974726742) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 65427854647335) (lf 3285391)) (node (node (lf 14026940553) (lf 1080949679992815644) (lf 14026940553) (lf 14026940553)) (node (lf 101167352037526) (lf 909828288926007304) (lf 101167352037526) (lf 101167352037526)) (lf 132507192090855) (lf 1116978477548142599)) (node (node (lf 6375596059) (lf 7084369478396991160372) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 1071939182068957206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3227907) (lf 105562445135936)) (node (node (lf 125905692565637) (lf 1026920777310224438) (lf 125905692565637) (lf 125905692565637)) (node (lf 62127843434569) (lf 7674737344151785357360) (lf 62127843434569) (lf 62127843434569)) (lf 3375413) (lf 1117024657037197319))) (node (node (node (lf 1663115) (lf 774704903854850076) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 1080990361923141722) (lf 16040452267) (lf 16040452267)) (lf 16175145191) (lf 3473785)) (node (node (lf 1237015) (lf 810742496966901804) (lf 1237015) (lf 1237015)) (node (lf 1556650) (lf 8191246156226359771144) (lf 1556650) (lf 1556650)) (lf 141303419314385) (lf 1026915282369413164)) (node (node (lf 18144022470681) (lf 9150449850652492824628) (lf 18144022470681) (lf 18144022470681)) (node (lf 44535120437257) (lf 936836689329520672) (lf 44535120437257) (lf 44535120437257)) (lf 3195149) (lf 1035937874518523976)) (node (node (lf 11879637157) (lf 900825484630753344) (lf 11879637157) (lf 11879637157)) (node (lf 12618104422856315822102) (lf 127556637884486) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 3547567) (lf 6641602569237720039448)))) (node (node (node (node (lf 1138821) (lf 7379517368183718068248) (lf 1138821) (lf 1138821)) (node (lf 1044936280432230564) (lf 8634112159970596012096) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12913148743045081579550) (lf 999907975236206660) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3490135)) (node (node (lf 1433745) (lf 8412535038512355262492) (lf 1433745) (lf 1433745)) (node (lf 16174817457) (lf 675614715459846152) (lf 16174817457) (lf 16174817457)) (lf 130857723322538) (lf 810731499300257803)) (node (node (lf 1261056276323049480) (lf 9150449846254446313516) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 175926223028272) (lf 1071984264059142156) (lf 175926223028272) (lf 175926223028272)) (lf 7986798647) (lf 1053941277911760948)) (node (node (lf 2617548835) (lf 8634103146174271488052) (lf 2617548835) (lf 2617548835)) (node (lf 15906513037) (lf 855785095410728998) (lf 15906513037) (lf 15906513037)) (lf 3244315) (lf 125351037190155))) (node (node (node (lf 1351813) (lf 8633977029991542095896) (lf 1351813) (lf 1351813)) (node (lf 26941055131685) (lf 8486529204579442917448) (lf 26941055131685) (lf 26941055131685)) (node (lf 1876069) (lf 1071984267951456326) (lf 1876069) (lf 1876069)) (lf 3424613)) (node (node (lf 2214731785) (lf 8633977032190565351452) (lf 2214731785) (lf 2214731785)) (node (lf 30239992635415) (lf 738665111585325064) (lf 30239992635415) (lf 30239992635415)) (lf 62129856929871) (lf 1116976279800709144)) (node (node (lf 2214830093) (lf 1053936877918961708) (lf 2214830093) (lf 2214830093)) (node (lf 55530236715075) (lf 127555698081814) (lf 55530236715075) (lf 55530236715075)) (lf 210014640652382) (lf 1053942375476805639)) (node (node (lf 11611185315) (lf 900819986804178998) (lf 11611185315) (lf 11611185315)) (node (lf 7449862223) (lf 127554489614374) (lf 7449862223) (lf 7449862223)) (lf 3162411) (lf 1117018060974129252))) (node (node (node (lf 9740205143287027277830) (lf 8855464059666025971736) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4228259887) (lf 1080989262411497558) (lf 4228259887) (lf 4228259887)) (lf 131407277777095) (lf 3441009)) (node (node (lf 7674638256168252833928) (lf 8855464061865049227292) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 136902151184567) (lf 1071957875511640072) (lf 136902151184567) (lf 136902151184567)) (lf 1080995317913796782) (lf 810742494416699403)) (node (node (lf 10805829787) (lf 8412535051706494795828) (lf 10805829787) (lf 10805829787)) (node (lf 113263121064070) (lf 738678305724858400) (lf 113263121064070) (lf 113263121064070)) (lf 3449251) (lf 1035933476472012864)) (node (node (lf 56628540203047) (lf 1116992771199811638) (lf 56628540203047) (lf 56628540203047)) (node (lf 1513271052884099088) (lf 999895880608448560) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 3522869) (lf 6346382606463792283672))) (node (node (node (lf 9887652990688889487364) (lf 8855211860285916020764) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416622125) (lf 1117024657037197402) (lf 35737416622125) (lf 35737416622125)) (lf 132506789388489) (lf 3219847)) (node (node (lf 47830836387863) (lf 8855247897879028072492) (lf 47830836387863) (lf 47830836387863)) (node (lf 35738356211759) (lf 1044949471886704648) (lf 35738356211759) (lf 35738356211759)) (lf 8892402629997261095088) (lf 1080958476085461003)) (node (node (lf 35736342732825) (lf 8486403092794760036404) (lf 35736342732825) (lf 35736342732825)) (node (lf 128107132035271) (lf 101166076330020) (lf 128107132035271) (lf 128107132035271)) (lf 3326221) (lf 1080973869248479243)) (node (node (lf 11879637129) (lf 9150485886046581620800) (lf 11879637129) (lf 11879637129)) (node (lf 66526426882073) (lf 127557308973136) (lf 66526426882073) (lf 66526426882073)) (lf 3211591) (lf 774702704831594520)))) (node (node (node (node (lf 89069703970948) (lf 8486322012608304431128) (lf 89069703970948) (lf 89069703970948)) (node (lf 10994466657705893576714) (lf 9150639008433912496192) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 17248805025) (lf 114355115524164) (lf 17248805025) (lf 17248805025)) (lf 3359067)) (node (node (lf 1302663) (lf 9150404801462079504412) (lf 1302663) (lf 1302663)) (node (lf 3557187603) (lf 8781325793804024987656) (lf 3557187603) (lf 3557187603)) (lf 15906726117) (lf 900803493189844999)) (node (node (lf 10805780617) (lf 8486403088396713525292) (lf 10805780617) (lf 10805780617)) (node (lf 106115691323553) (lf 1044923084546768918) (lf 106115691323553) (lf 106115691323553)) (lf 25233924214) (lf 1080962874132037643)) (node (node (lf 11476967587) (lf 9150620987438333214772) (lf 11476967587) (lf 11476967587)) (node (lf 15839346828) (lf 936849888703545382) (lf 15839346828) (lf 15839346828)) (lf 3178785) (lf 128652189450330))) (node (node (node (lf 319495) (lf 1026904284635775000) (lf 319495) (lf 319495)) (node (lf 1351106279510458380) (lf 8634112164368642523208) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 15839592677) (lf 3424615)) (node (node (lf 5436088337) (lf 1026906483659030556) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503578662) (lf 747672309497905160) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 7584211023) (lf 864776894657298443)) (node (node (lf 10805813389) (lf 8634103141776224976940) (lf 10805813389) (lf 10805813389)) (node (lf 1630279) (lf 82469278220310) (lf 1630279) (lf 1630279)) (lf 17249018097) (lf 900825483422728199)) (node (node (lf 125906229436579) (lf 8633977046484216512566) (lf 125906229436579) (lf 125906229436579)) (node (lf 16040730831) (lf 891806189405896746) (lf 16040730831) (lf 16040730831)) (lf 3391789) (lf 1080990363466727526))) (node (node (node (lf 1138699) (lf 9150620972045170425880) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 1117019159478976598) (lf 4228243495) (lf 4228243495)) (lf 1071984270166769830) (lf 3359091)) (node (node (lf 1286297) (lf 9150620974244193681436) (lf 1286297) (lf 1286297)) (node (lf 12953526453) (lf 891787497708224520) (lf 12953526453) (lf 12953526453)) (lf 1974385) (lf 864785690750451723)) (node (node (lf 10671579287) (lf 9150404814656219037748) (lf 10671579287) (lf 10671579287)) (node (lf 1646665) (lf 936849888300892192) (lf 1646665) (lf 1646665)) (lf 3383707) (lf 1080969471201902603)) (node (node (lf 10847144912193109417990) (lf 9150611981338590085174) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1974481) (lf 104465953390654) (lf 1974481) (lf 1974481)) (lf 3522871) (lf 7379400274593406222360))) (node (node (node (lf 10537279629) (lf 7379508363183486566428) (lf 10537279629) (lf 10537279629)) (node (lf 62125695672337) (lf 8855491123045232099428) (lf 62125695672337) (lf 62125695672337)) (lf 16712081641) (lf 3408255)) (node (node (lf 84023517546408279781031942) (lf 819749695953223724) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362592287) (lf 1071984263790706696) (lf 4362592287) (lf 4362592287)) (lf 974947) (lf 819754091852234763)) (node (node (lf 10625612834976808796184) (lf 98962087002164) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 127557309112518) (lf 999889283538518052) (lf 127557309112518) (lf 127557309112518)) (lf 3260687) (lf 1117002668079775816)) (node (node (lf 15637733513) (lf 1053947873035206720) (lf 15637733513) (lf 15637733513)) (node (lf 6376087579) (lf 130857454469230) (lf 6376087579) (lf 6376087579)) (lf 3342663) (lf 8855211858086892765208))))) (node (node (node (node (node (lf 286725) (lf 810731501582188568) (lf 286725) (lf 286725)) (node (lf 15637880997) (lf 1053947873035239488) (lf 15637880997) (lf 15637880997)) (node (lf 23354621980) (lf 8191246185913173721150) (lf 23354621980) (lf 23354621980)) (lf 3178833)) (node (node (lf 6346382602072256233604) (lf 8633886960198017777692) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751783085) (lf 9150666053121420951658) (lf 106114751783085) (lf 106114751783085)) (lf 1630363545429098570) (lf 105562176487435)) (node (node (lf 18143619768329) (lf 8855256905078282829868) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953575599) (lf 828759097855049740) (lf 12953575599) (lf 12953575599)) (lf 8121147495) (lf 98965106901044)) (node (node (lf 10805813401) (lf 1116991671688151092) (lf 10805813401) (lf 10805813401)) (node (lf 1663051) (lf 936838888352776228) (lf 1663051) (lf 1663051)) (lf 3277079) (lf 126450683002891))) (node (node (node (lf 4630618117) (lf 864774697379168280) (lf 4630618117) (lf 4630618117)) (node (lf 15772000427) (lf 1053952271081717832) (lf 15772000427) (lf 15772000427)) (node (lf 140752388227232) (lf 909835982286176326) (lf 140752388227232) (lf 140752388227232)) (lf 3195229)) (node (node (lf 1695919) (lf 8486367050803601473564) (lf 1695919) (lf 1695919)) (node (lf 169328347856932) (lf 720650713075810312) (lf 169328347856932) (lf 169328347856932)) (lf 16175177901) (lf 83572212580376)) (node (node (lf 10404098780955983101962) (lf 1026915279752052780) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1153027620231119008) (lf 792716003695263766) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 140754200363192) (lf 900819990092513334)) (node (node (lf 55528894275619) (lf 864791189785149494) (lf 55528894275619) (lf 55528894275619)) (node (lf 6376005711) (lf 891803990382641190) (lf 6376005711) (lf 6376005711)) (lf 3227941) (lf 136348770959450))) (node (node (node (lf 1630343) (lf 1026904284635807768) (lf 1630343) (lf 1630343)) (node (lf 792728653582860428) (lf 9150666034429723279432) (lf 792728653582860428) (lf 792728653582860428)) (lf 61029808365607) (lf 3457387)) (node (node (lf 14026940557) (lf 1026906483659063324) (lf 14026940557) (lf 14026940557)) (node (lf 855785096552431766) (lf 792708307113869320) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449960527) (lf 1026906483658555403)) (node (node (lf 6375612447) (lf 8855491092258906521644) (lf 6375612447) (lf 6375612447)) (node (lf 56630687883331) (lf 936831191771381782) (lf 56630687883331) (lf 56630687883331)) (lf 2105537) (lf 105562445103168)) (node (node (lf 15369412773) (lf 1035927976699150390) (lf 15369412773) (lf 15369412773)) (node (lf 16040714439) (lf 1071957878195994672) (lf 16040714439) (lf 16040714439)) (lf 3211569) (lf 1080992560946429963))) (node (node (node (lf 1155211) (lf 6715389547731715719196) (lf 1155211) (lf 1155211)) (node (lf 16040468655) (lf 1053967664244621402) (lf 16040468655) (lf 16040468655)) (lf 15638257893) (lf 3408249)) (node (node (lf 1482909) (lf 7084360466799689891884) (lf 1482909) (lf 1482909)) (node (lf 16711622809) (lf 127552476184584) (lf 16711622809) (lf 16711622809)) (lf 202317723467824) (lf 94564040146955)) (node (node (lf 14966841503) (lf 8486367063997741006900) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453641) (lf 87966836359200) (lf 44535120453641) (lf 44535120453641)) (lf 3293449) (lf 1026930675263766600)) (node (node (lf 15503646887) (lf 9150639002936354357302) (lf 15503646887) (lf 15503646887)) (node (lf 48934106488855) (lf 936857586492899398) (lf 48934106488855) (lf 48934106488855)) (lf 3440961) (lf 8633778871607937433624)))) (node (node (node (node (lf 548899) (lf 8633886957998994522136) (lf 548899) (lf 548899)) (node (lf 15637815433) (lf 8634103152771341254720) (lf 15637815433) (lf 15637815433)) (node (lf 6376087583) (lf 909835981346619460) (lf 6376087583) (lf 6376087583)) (lf 3359063)) (node (node (lf 1187979) (lf 7379517370382741323804) (lf 1187979) (lf 1187979)) (node (lf 16174686381) (lf 6051207670890045292552) (lf 16174686381) (lf 16174686381)) (lf 130307900137643) (lf 774702707851493400)) (node (node (lf 1261056276323049494) (lf 864785692495446060) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 864796144030826654) (lf 76971720081420) (lf 864796144030826654) (lf 864796144030826654)) (lf 974935) (lf 1026919677798285323)) (node (node (lf 12953329817) (lf 1080962874132348980) (lf 12953329817) (lf 12953329817)) (node (lf 128656686538890) (lf 828755801064947750) (lf 128656686538890) (lf 128656686538890)) (lf 3490073) (lf 136348502523990))) (node (node (node (lf 11074084997) (lf 900803494398197784) (lf 11074084997) (lf 11074084997)) (node (lf 15771984035) (lf 1053952271081750600) (lf 15771984035) (lf 15771984035)) (node (lf 6778806339) (lf 127556637098054) (lf 6778806339) (lf 6778806339)) (lf 3514795)) (node (node (lf 2214731789) (lf 900805693153017884) (lf 2214731789) (lf 2214731789)) (node (lf 12416622757) (lf 6272631650169745866760) (lf 12416622757) (lf 12416622757)) (lf 1957999) (lf 1080947482513244184)) (node (node (lf 86871888846986) (lf 1116987273641639980) (lf 86871888846986) (lf 86871888846986)) (node (lf 5033730115) (lf 936849887629803542) (lf 5033730115) (lf 5033730115)) (lf 2105581) (lf 1026920777309929479)) (node (node (lf 10773348927599370608674) (lf 8633941017687197483062) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 7449731147) (lf 8191246172719034187814) (lf 7449731147) (lf 7449731147)) (lf 3260711) (lf 1080989263955099748))) (node (node (node (lf 9739988966106397196292) (lf 1116976278525394968) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1062946280693858444) (lf 131948912263254) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 13208400242012121219142) (lf 3309935)) (node (node (lf 11879587985) (lf 1116978477548650524) (lf 11879587985) (lf 11879587985)) (node (lf 104465886920854) (lf 936849886690279432) (lf 104465886920854) (lf 104465886920854)) (lf 131407411994831) (lf 1116978478555529244)) (node (node (lf 4228112407) (lf 7379517383576880857140) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768226848774) (lf 1071984264730230806) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 3293443) (lf 1026926274868150279)) (node (node (lf 125906229436549) (lf 1035927976699183158) (lf 125906229436549) (lf 125906229436549)) (node (lf 62127843385361) (lf 891809489148756016) (lf 62127843385361) (lf 62127843385361)) (lf 3391797) (lf 1117024658043895920))) (node (node (node (lf 1155085) (lf 8412490002516081475612) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 1117019159478976602) (lf 12819226791) (lf 12819226791)) (lf 136904835915977) (lf 3506553)) (node (node (lf 30238247673875) (lf 8412526040109193527340) (lf 30238247673875) (lf 30238247673875)) (node (lf 1556634) (lf 1044943974328483848) (lf 1556634) (lf 1556634)) (lf 141303419117745) (lf 1035922481355735084)) (node (node (lf 35736342749213) (lf 900818887292551220) (lf 35736342749213) (lf 35736342749213)) (node (lf 48933166948361) (lf 127554086961184) (lf 48933166948361) (lf 48933166948361)) (lf 3244301) (lf 1053952273028038728)) (node (node (lf 12416508069) (lf 8412616123096857378880) (lf 12416508069) (lf 12416508069)) (node (lf 12618104419557713690646) (lf 111063023157322) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3195205) (lf 6715389545532692463640)))) (node (node (node (node (lf 1335429) (lf 819738700836945944) (lf 1335429) (lf 1335429)) (node (lf 1044931881714614408) (lf 8855473088855513284672) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14966964382) (lf 127556636950596) (lf 14966964382) (lf 14966964382)) (lf 3178841)) (node (node (lf 1695889) (lf 8486322014807327686684) (lf 1695889) (lf 1695889)) (node (lf 8855301943827497320592) (lf 7305586267904576503816) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129758144315562) (lf 810731505138958360)) (node (node (lf 10805780631) (lf 900814489246040108) (lf 10805780631) (lf 10805780631)) (node (lf 175926223028256) (lf 6051252714582900473878) (lf 175926223028256) (lf 175926223028256)) (lf 7986667575) (lf 1053941275965161483)) (node (node (lf 2885984291) (lf 8855464075059188760628) (lf 2885984291) (lf 2885984291)) (node (lf 15839396042) (lf 101166210383910) (lf 15839396042) (lf 15839396042)) (lf 3277083) (lf 125353654517850))) (node (node (node (lf 1105927) (lf 8855337958876459368472) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 8634103157169387765832) (lf 26941055131661) (lf 26941055131661)) (node (lf 55531981545509) (lf 127557308186704) (lf 55531981545509) (lf 55531981545509)) (lf 3457381)) (node (node (lf 3288473609) (lf 8855337961075482624028) (lf 3288473609) (lf 3288473609)) (node (lf 34638307581975) (lf 8191093033839028895752) (lf 34638307581975) (lf 34638307581975)) (lf 62129856929839) (lf 774704900767711243)) (node (node (lf 1279039888305635340) (lf 1080958476085837868) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 55530236715013) (lf 1071957876451164182) (lf 55530236715013) (lf 55530236715013)) (lf 210014640652350) (lf 1053942375476805643)) (node (node (lf 12148056227) (lf 900819987072614454) (lf 12148056227) (lf 12148056227)) (node (lf 14027448523) (lf 1044957170481479718) (lf 14027448523) (lf 14027448523)) (lf 3195179) (lf 1117018059967332363))) (node (node (node (lf 13490069641) (lf 9150611964845915668504) (lf 13490069641) (lf 13490069641)) (node (lf 7449485359) (lf 1117018059967332438) (lf 7449485359) (lf 7449485359)) (lf 130857454854342) (lf 3457393)) (node (node (lf 1812127763) (lf 9150611967044938924060) (lf 1812127763) (lf 1812127763)) (node (lf 12416639129) (lf 855758700554993672) (lf 12416639129) (lf 12416639129)) (lf 8855513644349823500462) (lf 819749693805658119)) (node (node (lf 10805829783) (lf 8486322028001467220020) (lf 10805829783) (lf 10805829783)) (node (lf 126457260597382) (lf 828753601639006240) (lf 126457260597382) (lf 126457260597382)) (lf 3482023) (lf 1035933474257109003)) (node (node (lf 10846928735012479320070) (lf 8486529194683838267446) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12396716465226540187664) (lf 127555160703024) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3359031) (lf 6641530511643681980440))) (node (node (node (lf 9887652997286160605194) (lf 9150359765465805717532) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 62126769446959) (lf 8634112179761805312100) (lf 62126769446959) (lf 62126769446959)) (lf 16175145189) (lf 3416479)) (node (node (lf 47832447000599) (lf 9150395803058917769260) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738356211743) (lf 999873890375893000) (lf 35738356211743) (lf 35738356211743)) (lf 9445818464107209818288) (lf 1116987274648551468)) (node (node (lf 35736342732817) (lf 8633977045384704884788) (lf 35736342732817) (lf 35736342732817)) (node (lf 114912455614601) (lf 127555698196516) (lf 114912455614601) (lf 114912455614601)) (lf 3162383) (lf 1080973871060746312)) (node (node (lf 15637815463) (lf 105559156768832) (lf 15637815463) (lf 15637815463)) (node (lf 66526426767385) (lf 122058139484248) (lf 66526426767385) (lf 66526426767385)) (lf 3227975) (lf 8412490000317058220056)))) (node (node (node (node (lf 872488965) (lf 8633895965198249279512) (lf 872488965) (lf 872488965)) (node (lf 10994736874783047434250) (lf 9150666030031676768320) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 17248690337) (lf 127557308121156) (lf 17248690337) (lf 17248690337)) (lf 3391835)) (node (node (lf 1433735) (lf 7379562406379015110684) (lf 1433735) (lf 1433735)) (node (lf 3691405347) (lf 6051252706886319079432) (lf 3691405347) (lf 3691405347)) (lf 1941739) (lf 900803497418096664)) (node (node (lf 12416458905) (lf 8633977040986658373676) (lf 12416458905) (lf 12416458905)) (node (lf 106115288670369) (lf 8781370837496880168982) (lf 106115288670369) (lf 106115288670369)) (lf 206716307161176) (lf 1080962875944468532)) (node (node (lf 11476983971) (lf 8855491096656953032756) (lf 11476983971) (lf 11476983971)) (node (lf 15839395980) (lf 101166210547750) (lf 15839395980) (lf 15839395980)) (lf 3244321) (lf 131948912263179))) (node (node (node (lf 581639) (lf 1035911484024733720) (lf 581639) (lf 581639)) (node (lf 1351104630041640972) (lf 8855473093253559795784) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 129757943210148) (lf 3457383)) (node (node (lf 5436219409) (lf 1035913683047989276) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578646) (lf 7305658325498614562824) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 7584210991) (lf 85767678558219)) (node (node (lf 87971467575436) (lf 8855464070661142249516) (lf 87971467575436) (lf 87971467575436)) (node (lf 47833655337027) (lf 7674737329858134196246) (lf 47833655337027) (lf 47833655337027)) (lf 2105593) (lf 900825487650652224)) (node (node (lf 12148121765) (lf 8855337975369133785142) (lf 12148121765) (lf 12148121765)) (node (lf 13893198023) (lf 93464394498090) (lf 13893198023) (lf 13893198023)) (lf 3440941) (lf 1080990361923141643))) (node (node (node (lf 106507) (lf 8855491081263790243864) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 1080992560946430038) (lf 7449468967) (lf 7449468967)) (lf 130857387475110) (lf 3391859)) (node (node (lf 1253509) (lf 8855491083462813499420) (lf 1253509) (lf 1253509)) (node (lf 12416622745) (lf 909801896486141960) (lf 12416622745) (lf 12416622745)) (lf 62129856716849) (lf 900814492534374444)) (node (node (lf 12819095707) (lf 7379562419573154644020) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453701) (lf 101165807894560) (lf 44535120453701) (lf 44535120453701)) (lf 3178761) (lf 1116998269764829248)) (node (node (lf 11745419427) (lf 8634112154473037873206) (lf 11745419427) (lf 11745419427)) (node (lf 1712273) (lf 108863999754308) (lf 1712273) (lf 1712273)) (lf 3309887) (lf 702645110525100056))) (node (node (node (lf 11611021453) (lf 810733700605444124) (lf 11611021453) (lf 11611021453)) (node (lf 62126769446929) (lf 9150639028225121796196) (lf 62126769446929) (lf 62126769446929)) (lf 16175145161) (lf 3441023)) (node (node (lf 86871620378758) (lf 819749696221659180) (lf 86871620378758) (lf 86871620378758)) (node (lf 4228309039) (lf 828744804203675660) (lf 4228309039) (lf 4228309039)) (lf 974899) (lf 864790088797028363)) (node (node (lf 10625612834976808763408) (lf 1026919677798563892) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 114362699792520) (lf 7674737337554715590692) (lf 114362699792520) (lf 114362699792520)) (lf 3293455) (lf 6040502279)) (node (node (lf 12416589989) (lf 1080969471202082880) (lf 12416589989) (lf 12416589989)) (node (lf 6107521051) (lf 891817184522174526) (lf 6107521051) (lf 6107521051)) (lf 3457353) (lf 9150359763266782461976))))) (node (node (node (node (node (lf 548869) (lf 810731501850624024) (lf 548869) (lf 548869)) (node (lf 15637717129) (lf 1080969471202115648) (lf 15637717129) (lf 15637717129)) (node (lf 1826911) (lf 936853182003937342) (lf 1826911) (lf 1826911)) (lf 3211601)) (node (node (lf 253969) (lf 8855247889082935050268) (lf 253969) (lf 253969)) (node (lf 12953460911) (lf 630578719186059272) (lf 12953460911) (lf 12953460911)) (lf 1630363545429098538) (lf 9060401163)) (node (node (lf 48930482233367) (lf 9150404810258172526636) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953575583) (lf 936849886958714892) (lf 12953575583) (lf 12953575583)) (lf 8121147479) (lf 98961818288139)) (node (node (lf 106113677893777) (lf 1026919677798596660) (lf 106113677893777) (lf 106113677893777)) (node (lf 12175256455500754599946) (lf 999889283538681892) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3293463) (lf 128649974693899))) (node (node (node (lf 4630814725) (lf 8412580072309605793816) (lf 4630814725) (lf 4630814725)) (node (lf 11745452195) (lf 1080973869248593992) (lf 11745452195) (lf 11745452195)) (node (lf 17181573280) (lf 936857580050448454) (lf 17181573280) (lf 17181573280)) (lf 3211615)) (node (node (lf 7600842271574581133446) (lf 8633941003393546321948) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 20669964338) (lf 1044923083607244808) (lf 20669964338) (lf 20669964338)) (lf 1941733) (lf 1026904284635267083)) (node (node (lf 85232590831888008332066826) (lf 1035922479141011500) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1153027620231053472) (lf 855785094336987158) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 17181909176) (lf 900819985864507403)) (node (node (lf 55528894341157) (lf 864791190053584950) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449747535) (lf 91265371242534) (lf 7449747535) (lf 7449747535)) (lf 3162407) (lf 1035953265466703883))) (node (node (node (lf 1122313) (lf 1035911484024766488) (lf 1122313) (lf 1122313)) (node (lf 1062946280693907620) (lf 125351037190230) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 56631493189671) (lf 3506539)) (node (node (lf 10805715081) (lf 1035913683048022044) (lf 10805715081) (lf 10805715081)) (node (lf 104465954168998) (lf 101164197117960) (lf 104465954168998) (lf 104465954168998)) (lf 7449960495) (lf 1035913683047514123)) (node (node (lf 2080595991) (lf 9150638997438796218412) (lf 2080595991) (lf 2080595991)) (node (lf 56630687948871) (lf 999881586957287446) (lf 56630687948871) (lf 56630687948871)) (lf 3187075) (lf 105562176700480)) (node (node (lf 15369281669) (lf 1053942375477067830) (lf 15369281669) (lf 15369281669)) (node (lf 16040845519) (lf 891809487940780080) (lf 16040845519) (lf 16040845519)) (lf 3309873) (lf 1117021358502264843))) (node (node (node (lf 1269899) (lf 7379472334386467536924) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 1080989262411497562) (lf 11745452199) (lf 11745452199)) (lf 136905372803303) (lf 3424633)) (node (node (lf 1482885) (lf 7379508371979579588652) (lf 1482885) (lf 1482885)) (node (lf 9150449853405433594008) (lf 7674737322161552801800) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 132507057856721) (lf 94567328858156)) (node (node (lf 8191210140627843104918) (lf 8633941016587685855284) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 48933166964745) (lf 891800693055733792) (lf 48933166964745) (lf 48933166964745)) (lf 3326217) (lf 1026930672914726923)) (node (node (lf 127005875298467) (lf 9150666024534118629430) (lf 127005875298467) (lf 127005875298467)) (node (lf 52232641372183) (lf 108863999901766) (lf 52232641372183) (lf 52232641372183)) (lf 3473729) (lf 8855139800492854706200)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855247886883911794712) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637880969) (lf 8855464081656258527296) (lf 15637880969) (lf 15637880969)) (node (lf 6376054863) (lf 936857579513495620) (lf 6376054863) (lf 6376054863)) (lf 3408215)) (node (node (lf 1187975) (lf 819740899860201500) (lf 1187975) (lf 1187975)) (node (lf 132504104607917) (lf 6493929528659879837704) (lf 132504104607917) (lf 132504104607917)) (lf 131407411765419) (lf 774702701744422923)) (node (node (lf 1261056275853262856) (lf 8486367059599694495788) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1581121) (lf 891789697939456012) (lf 1581121) (lf 1581121)) (lf 974903) (lf 1035926877187244043)) (node (node (lf 7084274890716363292816) (lf 1116991671688183860) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 15906513099) (lf 828759099599880230) (lf 15906513099) (lf 15906513099)) (lf 3162395) (lf 136347495612427))) (node (node (node (lf 1155205) (lf 8412616101106624823320) (lf 1155205) (lf 1155205)) (node (lf 8633859947400709554314) (lf 1080973869248626760) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6778806307) (lf 1071965570348023878) (lf 6778806307) (lf 6778806307)) (lf 3375461)) (node (node (lf 3288473613) (lf 900805693421453340) (lf 3288473613) (lf 3288473613)) (node (lf 12349513892) (lf 738665110243147784) (lf 12349513892) (lf 12349513892)) (lf 62129856929895) (lf 1080947480969019403)) (node (node (lf 1286173) (lf 1026915279752085548) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 101165136805910) (lf 5033746499) (lf 5033746499)) (lf 2097388) (lf 1026920777309929483)) (node (node (lf 10773348923200854310916) (lf 8855301946572114755638) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6375989319) (lf 936839987864404006) (lf 6375989319) (lf 6375989319)) (lf 3309863) (lf 1080989262411497483))) (node (node (node (lf 79791760533807327459983364) (lf 8486529178191163850776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719403) (lf 136347495645270) (lf 3288719403) (lf 3288719403)) (lf 13208400242012121219110) (lf 3375473)) (node (node (lf 14027071633) (lf 8486529180390187106332) (lf 14027071633) (lf 14027071633)) (node (lf 12416639157) (lf 101164197281800) (lf 12416639157) (lf 12416639157)) (lf 131407411994799) (lf 1116978477548142603)) (node (node (lf 6375596055) (lf 819754093999734836) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768159698950) (lf 828753601236353050) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3318163) (lf 1026926274868150283)) (node (node (lf 8412526040113556504708) (lf 1053942375477100598) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1513254010252492816) (lf 8191246178216592326704) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3424565) (lf 1117024657037197323))) (node (node (node (lf 80999653353768227677749252) (lf 8486276978811053899804) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040583343) (lf 1080992560946430042) (lf 16040583343) (lf 16040583343)) (lf 16712016103) (lf 3539321)) (node (node (lf 47830433718291) (lf 8486313016404165951532) (lf 47830433718291) (lf 47830433718291)) (node (lf 1392794) (lf 909801897425715208) (lf 1392794) (lf 1392794)) (lf 9445818464107210014928) (lf 1035922479140667403)) (node (node (lf 35736342749209) (lf 900818887560986676) (lf 35736342749209) (lf 35736342749209)) (node (lf 48933703852041) (lf 1071944679627096096) (lf 48933703852041) (lf 48933703852041)) (lf 3260685) (lf 1080973869248479239)) (node (node (lf 15637733541) (lf 8633977051981774651456) (lf 15637733541) (lf 15637733541)) (node (lf 66526426882121) (lf 127556906319946) (lf 66526426882121) (lf 66526426882121)) (lf 3227973) (lf 7379472332187444281368)))) (node (node (node (node (lf 1335431) (lf 819738701105381400) (lf 1335431) (lf 1335431)) (node (lf 1044936280432230536) (lf 9150620994035402981440) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 17248805073) (lf 1071965570347876420) (lf 17248805073) (lf 17248805073)) (lf 3277145)) (node (node (lf 1302667) (lf 8633895967397272535068) (lf 1302667) (lf 1302667)) (node (lf 3691421747) (lf 675614716802023432) (lf 3691421747) (lf 3691421747)) (lf 130857655943338) (lf 819738698689216523)) (node (node (lf 10268893321) (lf 900814489514475564) (lf 10268893321) (lf 10268893321)) (node (lf 175926222913568) (lf 828750302432985110) (lf 175926222913568) (lf 175926222913568)) (lf 2039929) (lf 1053941278180196404)) (node (node (lf 2886000675) (lf 8634112153373526245428) (lf 2886000675) (lf 2886000675)) (node (lf 13960298636) (lf 891813892429758502) (lf 13960298636) (lf 13960298636)) (lf 3391773) (lf 126450683035659))) (node (node (node (lf 73735) (lf 9150485864056349065240) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 8855464086054305038408) (lf 26941055082509) (lf 26941055082509)) (node (lf 195719848542276) (lf 127558247759960) (lf 195719848542276) (lf 195719848542276)) (lf 3539301)) (node (node (lf 5435957257) (lf 9150485866255372320796) (lf 5435957257) (lf 5435957257)) (node (lf 65424633159703) (lf 8781388844198808289288) (lf 65424633159703) (lf 65424633159703)) (lf 7584211047) (lf 810733698323546119)) (node (node (lf 10805813403) (lf 1116987273641672748) (lf 10805813403) (lf 10805813403)) (node (lf 1459205866317692932) (lf 7305766419586253045782) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 210014640521278) (lf 1080963973643681803)) (node (node (lf 15369281699) (lf 8412616117599299239990) (lf 15369281699) (lf 15369281699)) (node (lf 14027448519) (lf 1071984265803972646) (lf 14027448519) (lf 14027448519)) (lf 3309867) (lf 1117018061242564708))) (node (node (node (lf 13490135177) (lf 8634112137980363456536) (lf 13490135177) (lf 13490135177)) (node (lf 3154468903) (lf 1053968763756265558) (lf 3154468903) (lf 3154468903)) (lf 130857454854310) (lf 3482023)) (node (node (lf 3422740499) (lf 8634112140179386712092) (lf 3422740499) (lf 3422740499)) (node (lf 16711622839) (lf 7305766411889671651336) (lf 16711622839) (lf 16711622839)) (lf 1080995317913600174) (lf 819749699241558060)) (node (node (lf 12819112095) (lf 8633895980591412068404) (lf 12819112095) (lf 12819112095)) (node (lf 1035941177416278150) (lf 747685504979615776) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 3514795) (lf 1053947873035026443)) (node (node (lf 10847144907794593103878) (lf 8634103147273783115830) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1712335) (lf 1071984266475061296) (lf 1712335) (lf 1712335)) (lf 3408183) (lf 6715317487938654404632))) (node (node (node (lf 86321394720901) (lf 6715425576528734748700) (lf 86321394720901) (lf 86321394720901)) (node (lf 35737416605713) (lf 8855473108646722584676) (lf 35737416605713) (lf 35737416605713)) (lf 16712016101) (lf 3359103)) (node (node (lf 84022336846697872777953286) (lf 7084369473998944649260) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362592311) (lf 127552476348424) (lf 4362592311) (lf 4362592311)) (lf 9445818464106941382832) (lf 1116987273641295883)) (node (node (lf 35736342700049) (lf 8855337974269622157364) (lf 35736342700049) (lf 35736342700049)) (node (lf 128106595147913) (lf 1071957877390688292) (lf 128106595147913) (lf 128106595147913)) (lf 3211535) (lf 1117002666804314119)) (node (node (lf 12416508041) (lf 1026926274868330560) (lf 12416508041) (lf 12416508041)) (node (lf 1549287205854838808) (lf 15570763864) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3260743) (lf 8486276976612030644248)))) (node (node (node (node (lf 2483101701) (lf 8855256894083166552088) (lf 2483101701) (lf 2483101701)) (node (lf 11745468587) (lf 109957203279944) (lf 11745468587) (lf 11745468587)) (node (lf 17181688016) (lf 122052099637316) (lf 17181688016) (lf 17181688016)) (lf 3473755)) (node (node (lf 1695879) (lf 864776896133988380) (lf 1695879) (lf 1695879)) (node (lf 3691405331) (lf 828750301493461000) (lf 3691405331) (lf 3691405331)) (lf 15906726061) (lf 900803493189845003)) (node (node (lf 12416393353) (lf 8855337969871575646252) (lf 12416393353) (lf 12416393353)) (node (lf 141300197695649) (lf 738672808166719510) (lf 141300197695649) (lf 141300197695649)) (lf 25233924184) (lf 1116991672695062580)) (node (node (lf 93469629776035) (lf 9150639001836842729524) (lf 93469629776035) (lf 93469629776035)) (node (lf 1695823) (lf 999900283486847014) (lf 1695823) (lf 1695823)) (lf 3277089) (lf 131950724382810))) (node (node (node (lf 1122439) (lf 1053925882802651160) (lf 1122439) (lf 1122439)) (node (lf 1351106279510409228) (lf 9150620998433449492552) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 15839568036) (lf 3359083)) (node (node (lf 9731940489) (lf 1053928081825906716) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503480342) (lf 747672310840082440) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 7449960551) (lf 85771235803164)) (node (node (lf 2214846491) (lf 9150611975841031946284) (lf 2214846491) (lf 2214846491)) (node (lf 56629748359235) (lf 891795195497594902) (lf 56629748359235) (lf 56629748359235)) (lf 17249018049) (lf 900825483422728203)) (node (node (lf 11611185285) (lf 9150485880549023481910) (lf 11611185285) (lf 11611185285)) (node (lf 14966972619) (lf 891806190613872682) (lf 14966972619) (lf 14966972619)) (lf 3457325) (lf 1117019160485757030))) (node (node (node (lf 221195) (lf 9150638986443679940632) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 1117021358502264918) (lf 7449600047) (lf 7449600047)) (lf 132506789404901) (lf 3424627)) (node (node (lf 1482905) (lf 9150638988642703196188) (lf 1482905) (lf 1482905)) (node (lf 16711622837) (lf 936823494653018120) (lf 16711622837) (lf 16711622837)) (lf 202317723713616) (lf 900814488306286603)) (node (node (lf 14966579355) (lf 864790090273521716) (lf 14966579355) (lf 14966579355)) (node (lf 48933166964805) (lf 127555698163744) (lf 48933166964805) (lf 48933166964805)) (lf 3211529) (lf 1116998268757737483)) (node (node (lf 12282290339) (lf 8855473083357955145782) (lf 12282290339) (lf 12282290339)) (node (lf 16174948553) (lf 12348751940) (lf 16174948553) (lf 16174948553)) (lf 3350935) (lf 702645110793535512))) (node (node (node (lf 10537246853) (lf 810733700873879580) (lf 10537246853) (lf 10537246853)) (node (lf 11215908654132681342992) (lf 9150666049822886068324) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 16712016073) (lf 3473791)) (node (node (lf 100065759912070) (lf 8412535047308448284716) (lf 100065759912070) (lf 100065759912070)) (node (lf 4228309023) (lf 828750301761896460) (lf 4228309023) (lf 4228309023)) (lf 811059) (lf 900818886352863239)) (node (node (lf 10625612834976674545680) (lf 1035926877187522612) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 127556839325832) (lf 891802892078989348) (lf 127556839325832) (lf 127556839325832)) (lf 3326223) (lf 6040502283)) (node (node (lf 11879620745) (lf 1116998268757917760) (lf 11879620745) (lf 11879620745)) (node (lf 52232909840411) (lf 104459510775870) (lf 52232909840411) (lf 52232909840411)) (lf 3162443) (lf 6715425574329711493144))))))
set_option maxRecDepth 524288 in
private def p22554 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x316e1378c5a99bb0edc1a94cd7854a17342f1831289d713ac273852e8487090c2974cb58bfe32d2660c1650cc132ee2b0805087a302d41b783d0996714042e54ca786560d2a631c3b706b119e61ec8cea8ceb12742974673893e0922338c5e9062919a60a585fe87a313741d383d08cc309bc186465d8baa172a32dc55f0ad601c232bc5ab03a91936660834a8c9732ec10e456980ba15a2322c03b0cb9076e01d81da8a8f00f42a3463f8282329a31ec0b719b90f561d283d48acb05042b2463b80ba335a31cc36f18c5014601b8050809b00dc026404f806e013a092c05f0249075601d81d480e70174039412780be049a094c05f02510d2e01e834a8713018c1c44349807a0d221a7c03d069d0d3601e834c83b300ec0ec40fb807203ea07cc03901f10e1e031838680e30174038407580ba01d210ec06104391636334858c8c6719a431d46118cd218422ecc6690bb118b633486328b7719d42dd45978cea165a007c661001d169633085a48bff19c465945eb8ce217fa2f4c5eb0bd1174e2f585d28b8317ac2e046218c5a188231ac6570c8918ae32b863c8bfb195c2fe46298cae18d2280c6790a01189633c863e8c3319e431c45df8bbe1862305c5df0c15188e315864c8543192c15046178c9618a22f6c64b0c2d167e325859e8a9719cc2a545498ce615222e4c6730bd9168e33985a28a03196c28044058c4610122a5c62508090a862e482a0801f152c00745498a92003a0cbc03b032d099e0348266839b01140e641e9808607a2117c069045d0406020810080b300fc02c408580ca021207fc04101fd03f602080fc825b019c0964355808a0d521abc04506ad30ee0218c3a99e7129c2974cf1847a33be2e885bf8cae16fa676c39318a533ae2a084f8863f0c7c29784a705b6073a2e2c4ab048d16d62e285b499d3151462445dd89560e521acc04506b116be0ac84148b1f18ac2ee457b8ce2163a2a6c00f0a9a16ba0ebc03b03ad022e2bd808a877303441dc80a68ad315a40394ce7850e029a672c5f10ab9338616a82c68aef022c670857699c70194035839883b7076c045419784ae065a300c6730c0133863398601070d32fe0458cbf01f10e36035838c99bf18141e74cdd86d60f3a66dc4dd07a1336615a80f699af0074039406f8ad201ba2bac08b0aea19c42ae8050996715d4045465d9956075a2fcc6750cba14022c3c0370b0d014e01b80528b0f007c0264565820a02cc12880f7806e03dc31585af03aa00240028cb281ef00dc2b2858701ed076e2fc81da996f003c0458cb70a9116de31585b68bdf19842f745fb8bbe17ea2b4c569011533562bb808a98af022c1ea8c570ae9334e667831699a315842b6421b80c2086a667c6670bc9153e2a7860a8a9b18ac2a646818a06146a30ec6750c39199e33486668afb15f404546138c2618b43404ccd99320a92665c3db09e932960608ca48cef19e433b8c9e8aff02fc2bf45b38ce216ca2d5c6610b5515863308560999300e40458cbf01f5331e02e823700e533161528cc39932146a630c02b18c1326e64d851a8ad719cc2b545c38b860a0265ecc430c5d32ee33985b48bf332f42d545a783160ca22b4c5750ce215a22bfc065005202122a8c86f1106069c467454f811615442bf45478b4e16bc2a3854f0aba17e465d45798af2022a65dccbb00a117d633085f4998316bc31585f881ef013400180f68b8b19cc2e245838cc2160a65fc583197b19842bc45c78a9e171a65dc00706953296032813b194916063388580994f00e400f80b3020a01340458ca70ab916563258594996332c42d34cb98ce2169a2c8c6730b2117c633885f0996f19cc2bb4cb58b3605e2659c0f7009a1604658c6710ab931760358c5c995f153c2d74cad83161092320c6750c8132ae2d7808b0a9e15f20cbc19703a932a613f85c38116170c653c6710ae9329601780848a4b0b5c29246558cfe13842aac5550ca9328e281855b0a69311e1e184148bb7140c62345598ab2176a236c46d0a45156e2ad867680f701ec1ce4ca18a0a146264fc5030a6d327628e8c9b854e326633285cd8cea17322a9c6670aa61794189455b8ab6198c28e4c9784e20c4a64ac51106860fa2649c53f05a6149a648c53b08f61492233c53b08cd323e281851c991b143c29b4c8b8bc2175633c85d48b9f173c18a85530bc9322633b86790b95321e14b82a6990b03d415e4c838a7e197e17185268b1b197c28045578aae163230dc6790c35119e23385229903154c2ec82bc8c1b19e43064c7f8cd2173a63ec07b031204f20c3c18700f604f263dc0f507d531e613e8177062d099e133822e98ef129c1ca4c758a7a148a639c6770cf2193a638c50f05ee0aea637c19b05dd31b617682ef00d2066c134822e98d701ac1de838c98d30b6c1574c678a7a14aa632c2810b4e19c42e14c6386c62bb21a9c04506a5318601f80c7023601622c2c64b0b09317e02283bd06a531761df838c98b70f1c0534c598a7e14aa62bc6710c09315613284d898a710742974c51882e14ba627c5450a5d07361db837506a506ee0e681bb0035313628d843918971994318c6750c613126255852e8593056c0ae82c8988f146c29a8c458cc6310e33c86769883141c1f9851c85b314f416c8526987f142428e4c3d84f2139261dc19d04ce07a211cc2790471) (ReplayFast.packedGroup 6 0x2c646028caa9633151404e809b008a2c646e3810919b216cc67b8c009b8f30ac20d8b66963301140208b1908362d02602c251016a151404e809b008a01041888c01061a0ac42b285b302162cfa600cc01082e3012655c7590eba1a0428184bb188a14ca571c53d0a821514022836f1b8e0e9c1e5841b0eb21f345b383110bb515a6022803f0ad22b8c5748ae706d22b6a577cad705aa0c32571c03f15c62bc41ae8ae08d0b09440a08035056a0c440ea868519552b8e01f8adf86c60d7c56f4add8cee1a02557c045007e2b245678363159915a65718045008200fc20c856915922a445678a9f0242111a37ac045007e1b5e576835f15c91b46252852e8ad32b8c20c8041007e1b5c3688a97154a2acc5708141004e2bdc1058ac501721bd462841d784a2064c11b856900e60d042b685ab03ad1bd6021803f157e09440228ae9013a00d400b838f095612741c98aef045e2a2c1d486f48da32b8c36b8419082e02740228041007e005c5578a951546041c576820b158614bc255849d072608bc5448aad0d1a0b743684aaf8832010401f835f15262a84572814104162b0405c8c51007e010c55d8251155e027401a8017071e12ac24e839315ba08bc54383a9155a008c2b446f5955a15a236bc2ad1b763142368c6d105ca0b5437a86d71bdb14246f5ccc3190d2ab611a823715592bae3c4874104f21b82571c045007e2bd4575835f15c537a611a85689bcf19945d4c5cd190d2af6022804317562af45d44b7d96fe0dbc5be434f98520dbc6164331889209742bc85f5069e002c1988cc9056e0acc225c5190a02198a223c10707ca1a82076c251006a33542be8db30a9232bc225844701ae075428080ed0cc614643584de5870e18042d44de384162f426d0cda10cf537862e682aa9bbf13f41f44ddd8a0614ca6edc30d1805376625580830739375e240820b040a110c5608aaf1bab064c6d94dd3807e2bda6e8c6f50e3e069c3d94dcf8b9a0a926e6c429086d372e16b8db499cb00340028ce481e30a3c19440ed81e203b465b42d385a631626e4c4a90a5d371e022803f15ea0d946154cd7852e335a55ec045008600fc1b1836f1579371665982a48c6f18dc69d4dc385e20b326e0cacf020e2a426dfc2f7191a36f618985e90d0536ee0088017094e12ac0e74db98b9a0a9a6dbc045008200fc5958ac9020a2d626dac04300820b2a6d9c2510c89151e2a381d69b6309740eb4cbb879e32ec3044029805202fc02c4daf874236b61c383370bde180a27bc039029e15f208ac11501f913ce279852d09ed36ae68d851e9b530b441924da781fa0b326d2c3850909368e3328da18c6210da631c37f18c60e0a6cfc2d70a4d36762158436998b3674314843909f613fc6624d9d8ba219ac6a9c2a909fa146a0abc1571aa5366e17b83149b3301ac03484949b2f0c8c6cac27109c134b621584390c6f34b431b4d938c1a0faa231c463087536460c683289b1f310c29a4d7980ca019c6bc4d8d895a14d26c5c4cb09e136260e2843c9b03128c6c04d878872361631485d09af70194034828f1af5360e17082db01d135f603280671af93606035806507b60e626bfc42b087135f60c5813c990b14546424d7b894a0922640cc810cf932fe00e8cbf009d35e60c1813c9aef0194033813c9aeb14fc2934d7380c2093c2be4d7184b605442bc4d6f8a1614d26b6c157014d35ae0668159014d35a61e283569acf00b402c4d65896e291233bc6770cc5358e625851a9ac3342c2434d5f89c235762aa866a857f346c61f42b9857213f415f4d5b87fe0e1a6acc56f00e104960a381249aaf00740384d55894e10ea6a9c06904d2029a6a8c49d0925353e2a4855e997f157c2b5863a8b6b00e465f427f849e09fc2da821a9a9b129c21f4d4b87860d5a6a4c3bd06ad351e2438d4585e2350e10c82ea9a8331fc2f24d3f86060baa69ecd3d065131561e38c549a7b0ee42134d3b885210e269cc44f1a6f18643174d3585c631623e0c1bd055d1e9e29f852e8f0b12c429a475584d20c32387c53b19d51bbe24c852e8d571aac3e0853d18921bbc69a87a700ba01843c2861f0b7e1d54387823c9a6b1aac3e084770a4534ce2558d318a7a14ba3dec53b0a5d1d5635587c100ba018411d823d03420b7c634852b0eaa11ec13c87bc9a5f19242e082389a5b174c152479782d2108a3c2c05f00c61e143cb4d2b88121002239c473087534a62a0852e857b0a5c17b82bc8d8f18942dc46ab8f2e017c03184030d8e036c3558d290cca18743c2c40108121e12694cc410f09122625884889a4f062c1924d2580ae0e0a691c5c90c0d34862a1852e9a3f0a9c27e851c9a3b018c03084889a37333c18a4d19831206040534d1784f208ea68ac5c10479344e11284929a2308941754d0f833608ba686c06300c2341a685c6670c85342614483229a0f10ac245470f834e1c3a0c3c187014e019409e4ce5869633940284d05815e00942b44bc797922f341b68bc697930d841b38bc89a0712ac1cd4d018936125267fc083027933f6131829499f7055c0c74cf9864214ba2d9c1930b0e32c40ea457b87860d62276c3a50bfd13a608c80e8843b13b4274852e82930074026412581aa0492004c2590af616cc0a48009043905260a4812499ef0ac41864cf5860e029a1dcc26302ca0ee2675c4a30a5d)) (q (ReplayFast.packedGroup 6 0x16ce384852d00be018c253849d07b21c3438a841f1a1a101c32386210801169602e80610b4a1c6c252849909421b4c38a870d1a1a19242e0823a8b4b018c030849d0e2a122432485c100ba018411d84ab0da5156e24d843c8a9f13946ae851e8a8f33942a3434f86ca0d3a290c4b7096228ea10ec21d069d139e01f80bf18b5134e0c9825b03a90c46281831088a70cb41c3426788a635a20cec19d04cd13462a086d0888f134405284d287a70894123438f885234ec25b8d38867f168c2d4433187460cac1b4802501620cdc69183ce863f14142148da30a350c662248db0835f15b42d281ae8623156c29942b78b52075210dc21b0b6e35ca0a7c14f07ce03e20ebc279062d0526296839c823b357426f40f78cd6147a076c54f07a502260c981d480df12dc226404d896e0bdc6b740358a0e1472001c089080e010c020803f029203dc31f800300de0ebc2238035158a2bc454b8abf017a09441f38687040a13dc5598caf0326075415882b515b2013420f403580de111c20383e1006901be022803f080e01045748a9515da0f8c01ac41f0842148408e878d07ea1a82001c63f080e01140208003006a0dbc59e810907c61a8408e8420806b01141a78abd080e01046138bcd167e02dc1d28251029e08145be801f0136023c0228035083e10842a2811d031e04bc09d8b0f00ba08dc03740038c7e101c0218041075e08741b38365175e2d145e88205029e0f9c05a8003170a1a1c0818049032636cc20f833f0a4203b207bc041062203dc1b0836716760c4407b836106ce308404480f702920c4418f836106ce0adc0a7836706c200d45e480b500060124082820516ca2de467681d716190ade0218ba681ef0c44022804301ee2eac1b68ba481ef0c44022804101ee2cfc1b68b3881ef05241888045178e02240a78311013a011401a801704a203dc084810516ce314c6088ced071e340c5878c25093a0eac1178d05046a2efa07bc251062202d4044814f063e101c07b8cd905620adc159831907c61a8417282dd0f1a326c3824319808a300c02684230a5e047418c86990662139c2b44331895616cc356404d813a026c2a2830c80070ebc01a814f07ce1a1c05a82510bfe16d42ae800300990c7e3448311808a00fc34681490112101c04e8045008200fc00880170dea2b145748a97075e053c1f38a8709d60c4429684ab093a0e4c2118aeb0dc208bc18f8a8a862300fc27587890d0e010c55f8041152e011457480350a5e313c62985210e822a943c6827d06220cc46514a87807e2bdc37ac08902921bd42758407013a0114020803f0022005c5438ac3152a0f8c549852f084612ac24e83930dc22bac117831f15112a4e04e809b008a00fc2908545083a1e343a08aa307ea0c4457786a0950f0d6c2038043008200fc1d783e106be1a1c3c48ac1150e14842a2841d0e822a8413e820515262aec0a08d4d1bad2a1e01f809d0022005c2978423095612741c986e115d608bc543831f863e2ab20a4c045007e0524344868d95922b3c1af8ac68d1301143448be706da2f72344c36106ce2f7a31fc045155e18fc1b3868586ca2fc231fcbe7063b0dbc5f2414982920c72223c03f043a374c1b18af2829302240a4820b0a7a107431f8417007e2bdc0448041007e0f843c68aa715321a04223866505ba0b542e68705190e1ca231fc045007e2bb402285688c7333440394569982a0db4616441786c20d9c6104149880e0524211421d86ce087218ec271008a00fc105831d0c72105c3428ae6882f0d9c579431d9ba61a1410ec36518690526297809d011e0c7420f821d09560a52044c569029202241b0836717be082c61040898ad20524044841706ce0d8404e8043008200d400b852f183e2cec5d38bc908320e3c05a825116ca30640a084ab093a0e4c1d4822f161a18fc5de441786ce0d840bec365183505262b48045029205f41b6836f181d05f60228c2706d630420a4c045029230b42b48041008a052459f841708322d9c08280b317ce3044010804d0082011459f841916ce050408280b300862eac04e809b0ac6167c0be830f04162f342b283110562376a0a4c569082e10640448041007e05240908db70d420fbc29386b0829315a41b68045182a15a41b68417083202240228b630292082c5e34149808a010459c8141020a02cc0218ba50aca0ac415a8bfd0d120c3c0be852f0b3a0e4c2b0814916151a260228043174a094404e809b006a005c3308c170a5e0e3c255849d072630341178b0b075a2eec31fc01d1bd116ce13c868c882f0114615836d1825022602280890c7e16cc3428417179e082c6184685808a0d3c1058bcb06de2f3231fc36506ce18fc20b8c351bc62fc231fcbf5186e082c5e94089808602241b2836106ce18fc60f8545013a026c020841b082e2dac5a2856505620ad41868c068c7f2ec420b8bae8113011402185b301122eb420b8abc8b672f9c5f4836f082e2f92044c08904a22b8c05a80450b6630ac5bf8417040a0d3a2d9c10906de16cc0a68cd88b6714f42a2809d01360114600830d15ba0b54358408984a22b8c05a853d0a8a027404d8045011218fc6e3810906de16cc15882b5061a300231fc19304a202d42b286850c7e1a243408c4519192b8e0228041167e2d041b784171679022612880b50a7a15042a2808915c6) (q (ReplayFast.packedGroup 6 0x395a561c4af15852c363188b0c9cf7143c6e24dfd84f212c46fe84e08583387c17682690582388273ccdfd09bd39de0958e009a5f1434309853289c7282449b8a4f14e609e428684b11cee263c0d384e30a6a0bc417582191a5e395273bca4f0a1a24dc5048e7705e2375c17682eb01b204ac0ce80fd059e0b1273bc4b11c6b09e47074dfd896238d41fc8dfc9ceb11fc61c4e7385ee19c45a24e71882a39be1eb84269cc710ac0d382971cc511b629e846c9cdb025420a4dc387ba0f5c0534da785d60bb40ce812b1b4d0fae3068c4308120fac29b80eb1b8539ae28680f50d1a184e30983ea9c2b2a8c70a46778a0619da07bc0f708713346168854319a1364e6c986629b9f069c6e74dc5834e3712734c5f90cf533c614b8cf0838706d40e1801a98d30684634458d852e143c2c64e678b76178a725c0bd04fd03de31480f696fb2df472a421b849e086a6d9cdb30571112e284844a989714646258d7e9b1f363c3274cc785ee12c466346178116185c2094dc79b8e0b1a6e2c2971b8936f613c8dbc89c710ac33d867f0b7619042aa823f090a392c2714e6588121a32731c5010c5e35fa730c0f507e20d0c59f4e5f834e39226fdc2e31bf539762998e5b997a35fa725c06d070a392a72cc68d19120aa2678c1a719e1395e23f8522955b2ab472a4e259c4a395621584869c4b190c31a8c7f0cfe38941534e53834e2bbc11e4e51852e34b60d38d2c9c9f09e461e8e4d8bce0c4a725c3c9072d162e2e6858a9c930a5c31b45e78aaa179a723c4b11c1139161c283949c87199433186411886384a720c4b1168938fe16b85288eab0bbc3aa82ec9c7b142c5114e3b84f2138271cc6190c9d38de0a28d7084c309841754e358ca2193c3208c430a6614e427d8d469bfb19443278641188612246a28dfc9c6712c428785329c6312c4717c2791c1132867038d5d194111ce250847297cb12845f24e2d8962137a715c2790aa535866b0851a99e333c41524e298962176a713c2970a120aea712c4fd0a69388e001869c9c43005c0cf8227014d387e033801904d138760db843e9c3710c425784869c33116422a81e309ad2eb65d6839a9c2f09e41894be989422fa270ac4b11bb9384e21884bf1a8e35ba708c1e508ca115a707cdbd0a69383625886650cc61904621848907f23772705c4091bb938266af86809c0f12dc26f4e0588b2115c701c3c506a538060b282ec88c7129c2314dff881214ca577caef0b7937f6258848509f614d26fdc46f18b137e62378528994734fc1818ca29bef0d0c037411d8a3612dc08e4df594de28144998a65139e37ce13c81a719ad2eee5dd82aa9b9f1a04626866509fe373a6f8c1a7198937be01780849bd3321c4814de3990e275a6edc4ad09e130160b98c049baf274c17b8a089ba700bc06180849b8f06741754db780fe0e72134c2ef05da09a41174db1894634a26d7c4a31a41117e250845f0875368e21581a71525361e0f282cc9b0b361c1554d7386120baa6b8c0b91ba92b06560822e8aa7154c28d4d69861a0baa6b1c4ad04e213d26a0c1a71a730bdc66b4d239ac6367268ac4bf0a1614ca225c2970895342e0f282c699ef0d0c1f78cf70a39341630c866299ef19ac315844c99db10a42828c4c99cb0a5c289850099b30f6c5b24cd3886212fc5614c9785e2325a668c293064533366c282aa998f36f45a24cbb8142063a655c1a717932f2461f4c318a7630c2651c19d058d326e1ed8424993309ac1754c5b87b613ba618c47b0a4930960f28ce0983f141428d4c1b895a13d260cc1a70551305e21884bf0909304e18182ec981b000c3924c07897e2592602c2f70b9d30061e4841e97d311d421d4be588be10f2338c6710d052f760e0824697a304b41774bcf86160baa5e5c2eb02ba04b25e4c29719990ed61da838c978f0fbc4174bbf812a0e325decae30a392eee64c851e975b0e341da839c974f028c1864ba582e60afa5c2c2d105892df6321862d1b392de600187788e7b000c39e42bf85ee0afa3b6c0030ed90aa614b82a896d7376413883c90a9d2d9e669851c96cb150420f4b63851a09325a2c50f05ee14d25a0cb0b15472a8c33e4b3d82b604b259dc2f712ad2ce6666851e8b9f173c6434b1988c21152587c641161b194426f4b0b8a1612dc2994aef98fe0aaa575c4b1097e28f2571cde10cc92b1e6438d41062d19de33b851c95870d0c226431189620c42560c19b087d14862908a40957b119421e4abb8962328a557cde7187d2ab631a867f0a692a960e5843e9547199c3404aa1896e35ba54ac47508791c0600187009527140c6264a8b9a161222544c47108b52a1e145824c947712fc4cc470d84d6135a384c0b7197501be285806e8e0b0cb46d746f5807635c21a7c3c9069d139e03284e68dc3127c1e945698046331a20bc4170ad11a660c2842288a702c403843d581760f520aac3a108a503c62a180f0822b055408a468d85ee323231dc0ab0c751a2624d84908d0f057c09640318062073a32fc4490a8d19261e3864784d6029a31fc2e9064d18860d3823c8b6f16dc374849b0de116de254849f0f5116ce68681a71a2a1922295c2e50a5516962d9870309461c6c2d2852d094e12ac24e870d0da61c5413c8d0d08561bf432186410cce18b432884370962137c1b48c8f0cbe1c822dac62d0871) (ReplayFast.packedGroup 6 0x32f469d42d39bf60b8c23b82d31876084a654c0bd074a32a267ac42b0c5218d47428438961f12c467a832704e23822242cb0f09091976287865c9d5711245f54c818a1e32046464cdb817a336a2bac0370ae91c36247870c963f041458f4ea9973a0ad45ed4ea5816a0142544c04500862a220e9c1d3089d19361d881930c993a862a186ee9b27364c01a4e9d86c2307274dc043007e0a4c23e82169d33060c17081209d2f101c33b4e8d89c235766ae851a9d130c0c5c24d4f9a9e0142742ce55034208641234e83894a150c14784f09cff011402184589cf309c41914d13893e344a2a6c1930a9a134a1c7c50b071d340e0418d02995b15146564aa589562a92273c16509cd15a605785688d3314f434c464d8892193418c4e7786d600840274e6d8056016272ec46f0a452a562508a949a37346c28d426584ca35aa714c0a10146135a712c4a10875387e032806b0735381620b8af69bfb07947024df583be067a5d9c5031765375e20384229b8b0ad459a4da380ce01a41774bb997722f0c11a8b089b43317c22d4cf585e2176a0adc15b01f9114e012845282c30b2c163816101f92f560488e6c97671434750456596da2bdc5ea8b490aca2eca15ec50f05791976154865d0579301e0b181209673301c4b34aa388123252530c8070812201252fc5d90cf914e66218538928b127c11280830382092a472caa31bb90c161828cf489c7127c627412581ee36c403682a109c6049428180e5128a373c472412580da049427182a11d46297c52183f101b6217a271c06d0542138c0728b391b42298448f4da187de0fd406d87f094c3245448b894988123852271c42b00da04941508a611d4624b449084e31292143420484b11cf214cc1b48da096732ce46d185031b9e369e4c183ef12ed368e6d18dfd12f60fbc4b74b398a062ce40d38d7f0c5e310c3128d8513e20fbc4fe4d85896231b674187849673257c1f7895c94c301b4150812516723a8c5228a6107e2036c4304b39967204947518dfd09c52ce60928b391d46287259cc1250962039475184e31d3227fc28684091cb916b61e48169084d0e660d38d84824b36c4092431198ba0e62092c06d024a0a8407283110b5a239648e83ef125116b6281842b11ca146c33180db0a0216b414b88fa862301b409280e5062125164ba83ef13010c4615080db0621239647288f311c60bdc714494185ee176a488c67b0c62367247ac5ad122a0fd43f845ad87de0fcc3f74311862216b451283f5107d16b62d683f5100a394440a45ad885626cc4b6848b8a123712188c3ef07e620cc4098e51100504960728e7f1d3610ac0928913129223d448382b385ee0a5c2878e690f09049674d842b1d3a375c73d89b11bfa279a036c06d01ef1514297818b084e108c1c98e77024a04f206bc47d06f501b66d8806d0566035c24583110856147c07b86650cc6069c3208c43126a384c4a081e507d624aa245c0db0566035c488806c8623036c6d382f115750b060d38904856701b406b80e50a3e0acc33286630cde37d47448e8d0b9a310c2f482c112060bdc63642b3885603dc0d3844b11fa23ec48284090621035e03680e501ae0acc4c58c8f0cc619bc62185e912ce267406d8e248567036c1508e1f0916323c33785e91b4e0bc41858309062a1c040b48dc30842101c56e42a187b22514296839d072a04ec59c40d780da039406b8957133a259c47885090a3209e433785e916760c4a06bc42b1c3e01b428b80e51d0a1c0464786650cc6190462180db01c6140c17380ff003617e45978bf70322035c709848103c22e7415981d9054216b2742c3d9128a14b41ca8ea7167331742104945884e107c09d8c5d072d244628f86630cde310c2f489111672069c4a289331c4b31b41788da6922327ec48885071b9d31b61898c9f04f21024494448b92c23a14204895e873f000c36e40ed8432122a036cdb11d4a0394036894714e2267c5428a1b14be069c286840901da0b060d382aa81db17442e585bf188608e46a2853680db036c07680e51d4a3a74036812b02722eb4092c52d1ce23a5a036c2ed05de04f4178821900da394c4a484b11c4903b607682c1030203f40c48b2f026e0ac409782ed04d20bbc5a88309032206740928295173a164c5e182510cad0b060c08189027604dc63682c107ae0e741cb852d077e107a076c0e51d4a3a9c7548eab1cee105408080a5012a0e7c1eb83c7077e0c3414a8bdb17862cbc5ae8bed17e22fe412f814d017200e403184dd01d93aae74d84e31d523a9c21083b517ea0fe45f64ea981b60b9a753c181026e1d52752c53d1b3e39fa751c53d1b3d39fe29e8e7f1d2e04ac20a83d7026e109a750c50b14b53a6e4f28a1b05ee3a6a245c38509153a7e049809106193a764b589a111ea37f44c74e9b928e267c4f28a851be6286a73fc7551c02060473f4e9992d6069c4894e97826e108a74ac42b09093a4e10b8d6704250fae28683ea9d230f7c1c04e8f87b20df2746c99d128a32ac4f14c7b881231ea745c545031636a61818da89d13259c4888cab13593a1e07a8b2e9d0b0c444b44e839a8a395259ccb3909fe03da0e1c1c3055d3a0617b83129abf12c46af8c8e9cff04f429783930849375e504893713a629cc6eb8df29cfb0f242724df5940a273c17b8df49a8309e46a04e578a7a)))) (q (q (ReplayFast.packedGroup 6 0x19ac33189970bfa155462185d509ca137c13a827d09760ae41b882b105aa2e740ed82fb082219da1b8c11d0a7a267c28183ef0a32198c621854512ce255c346840913150ae61f785030e221c540e881e512ae2cec34682bb0572104427f83e70af231341b885610b0d2d5e1ec8cf8883b2ebc20e8b56863f0f2467c8c01132613d44ce8975079a0f2c08e853d133e15144b386810cd619bc31585e9063e3d3c25e84dd0626265c38a82f105f62cec17b85311a16076c0f28bb504162e427a7c4f5133a14f44cf86810cd618ac18f89970a8a259c2ed82f116763d360f28f4b858e0b547a4c2ed1e8b056c166431f8a0612dc18f8f4386ba3d0a600c4f5023a14f44cf852d133a300455e81c1132e12dc7048271049a020c6ee4c0189ea047429e899f0a8a259c4ce88f104f21a04704866f095a12dc2f489971d02300267cc11d0a8a259c29e899f09ea26747a288f104f233e44428f471326118c79989969e8f10cc0924f459bb2377272ec4790881047608e89671dc23772600ce1112ad047629784f5133a04744cf85030a3619ac2aa8c01187a12ac478411d9cba30044cb811d1e8a267a08ec4f5133a142c08e4f4589ea267425b850b1b1e367c59d4f21896e142c6c74e8785ca319a65bc185084903be07980ef196d35b61dd8d6c99b30fcc74344f589ea33626eec88519f3100c4c54c9b8a82326a27ac3db0a82128c2138f21133e1a044cf8169080e198c3378c430bd2377425684f504e233e418b89669e8710a42264f2189461504389871707b6109c23d84f8962f2c5c6134bdd89520a245ee45438a863c820f4c1e918760baa7a0c1a70c6d3cfe79f8a83097e2a1279fc4b1096e2a0276bc431097e113a0a1c145028619da756c42916163ab40374b0d89622c346ce4d8f9b1e137a27cced709f13cf60e8827104253cee07a858a9e7308b40cf4ccd999a34ea79bc2d70a5311dc294426d96aa2c840828ab883d309b40f44f358806245a645cc8b05753cce25b8e089dd7126c21f4ee5885219ec33e86310c663baa6c6c1a70c621734772843889f713ec6c68492822300e401b81109e3b05941e38414828305040bc47bd8a761ef265dc09319753b8e1d783e106923b8c1fb4d5b8756356a0e4c1c91e39054e0a9812c8b1704342c58c869e631504377452b8a7614aa797c49f044a092a5b1c4a5037e2d8a644c2a919122d12147c543094a0a3c27c4dab82e636aa796c51f021a155c3364f2b851a1294794c3db09f1393672684e09e4f06741664f258a5a0c8a791c3d90739349e2a28d269e430a3c1914b1782fa0dac5744ab395662c5a677ccef05493c7e25784de9e3b12a421f4f1b895a2d922e1c0b90b853c661c28d029e2f127c76a8247095a365278ac52d1e270e541cd80c5818a021255ec4a903822af22ffc3a502a217fa6b6c26f1ad913b605d84ec9e23111c26c83c109293c361c58f0c996318241e74ae180420dac57041d983b2007c6584ca787460d746534f0f856a0752786c49d092118f62b3860b0c79315e0a28c569e170084384437386e63372784c3a704be15e275ac3a31d69177e059810b009d16262c485df07ed0d361f3834c9e0f0e841968388996332c40284c57874a315a140c4dd05012bc60b180fc95c302dc0284365817a09741b283b082fb2bc40be8ae095e30d741b08af09e0b307c6828f02962f2d7454f8109162d3c0e2148450997f02ac65f4f018996115a005c00b06910576177815d05d53bfe0d086e09dfb032c7364efb82e639ca71ec50d1c793be61b2835d15c93bde29d85229b13129c6c44ef5894e387a690c0bd032932b603280690a5a092a3dec28d09e118fe2508d20862301ac0328396850b04c40bc4263894a1ef2124c24104c60bbc0ae80a6827b020c2558545031604f4124812b050a370c1888cac849318fc1244d0180d201ac6804ef3837235321dacdd9076a340a778c1c11a993bbe0de82469ddb0a6c1534eeb9a76113c0d08ee983a20842773c1d1089d06660c98199054907660c981d89987142466182a89dcb13fc1524ee38be21852770c18b08453b7e1128d3e9dbb10a46724e77816e39da76dc16508453b6640881a710a93b5e13284ee9cb7396c3c24ed5893e124a6b0c431095e3582769c2e31a1133d61388cf49da306846264ecf88ca3552700c1c1087b12a421e4265878e09920afc15f1c013b3614c82a68c27143430985369d9712c42434cdb874e336a764c5a90ad615a2220c4a708813b1e1ed83948cbf132c24843b18762197a762c0ab00a13b0e1db83569d830b440f282128c2318441f64dc1883e033c2114d5d88b213620d7cd5d09c9008e0118237035e15a258fc2ad06512b1613784d6956737040858105165d2a3e547810b020a2c92547cab3151d2a36546810b163d2ace0838ac4951b2acc0838a8c81f3035407c4229899e08a42494ebf87ca0fda75ec32f07520d2a13fc01d009d06560ca823304fd2f665cb82b517b13aee24f8d309d7314f42134eb7805603a21dec3bd06b13ad61b183ce96cb126c2494627805208422c8c4a5048d046608c80fe88270f7c5b241278826049c2c886269d6712743d34d97896e34ec65e863105e219446cb4e798bb639e47044eb183ca115a757c2f103a20b1a756c62b0cfd3a1623f82129cf30bc473c4c5985c611ec62c4cbd9542) (q (ReplayFast.packedGroup 6 0x1c9418682f70f5a3bdc3b847ad8886027c04e84db181a1364605473d96860d94001850517b233043d6851b0cde17a439e8e230eca2a3c59b81fd03821e041cf4b37808600fc2ad82151bba1db2547c365040a000c6a687648e7b2cdc23c8bd919821cf43d6478188da010401f8279151e075a39ec443013e027426c84b70e7a1e026eec271185d33065ec800319821d94712847d08ea1d9269bc045007e3a423d6c003008a00fc3b887ad08f20dfa5eccbd91a6e3772660c045007e33026eecb430006004459387710e0237c436e83db1bb203a269bc365059e026c0728755825a1d52660c47d06fd2f6660f866b0aaa199431884330a2e110c0228043007e136c69d81a11e6609c410a848106fa0f247034b4386ca0b545ec473d808a0104472873d07c20f8c5a14c2f8a0a30ba5ecc36500062c9c5ec82e50ef130be2578e8c97b709e469c4bd986ca000c593872505ba37b43804b37808a00fc1bf4b35810612ac1264753808a00fc3a94b31808a00fc1be4b2d837a08421b2c365164f011401f8e8e8f43100c3d04ac7816602d45b3436588da2cdc5bc8003008601041b282c505e2173c3b0850702d2346a3aec3f30ec1173e020803f0242010401f8ab31c450d9600187610e4a11b4020803f0eba0bc41b280f51c46037c090870102d2173a1b2c0030e4a11b459b8b79008a010c020803f16562a445908b2f07e60f847118b3101be048420c8cc10e0205a45968b3506ca2b1a3aec0030ec211b417b875c856b1d74022804317b20ad41f28b9c8ebb01043ae8b2707ca2f6a59bcdb518ce11ec2948b370eb2319c236803f0a1e000c3b88765181a2d1433f855509c209c42378ee50ed530360228043095a12dc22e876a8ebb011402180410eb92cde3ac8c0c95b710a41a184371a6e01ba3aecbd9166d1d6623f8c668ea70df43a3c3c9035d1d062848e8c8e7b0114020875288db1d043a3875909b6027c04e8045008211b439e8443096e13643a9cc2f07ce2d2a39ec04500821cf45a483e718591cf63a984710e7911b63a3875908da1d74281851d0cc6310c39e8b0b1bba14ca236c4db0e7a027c04e846d0ea6136425b8e748e8f1d1c56d875c8e8f1d04286851b0cc6310c6fa84090e8d37d63ac873d11ca2c2c6eec4ad15121d4a56dc7590e82136c39e809f013a11b43a984d9096e0114020847f18660f945a647598eb21cf41ef873d007e11f456d4dd7845a0bba6c5c88d195621ea394c5070a121ca21a7c34f15e63a746144aed9e7e302a1a7c34f1df22bb25e0c17716ce02d40894b0798be1a22582c4ad19110f2e25983cb09bd02be0578b07017a2c12057c0af01622f026b6cc21185a0d7461a42c9859204b2613cc2709ba2f326b0c4a50cf134f62558f229a3f109c0ac841e81af0f7c06b44878a3619943208e8d0466121a0cac505095e307c67c8ced1d1a19ac0ca8555017a137a67cc5051ac133561388efe90830fd41f7884096df04245b74673844a19ca324c0690c9119a602f8668999f0f8c07c4c45987e31145a24ca7807e00ac00d4ca189022fda5b9c9150fde23e479d88e686332fe45b98bf117ce0c645ce46718ce22a82645c2231be931ee111819e98230d4c22e4c0f99160c52600c2d711212f7e201898c933b267443c4bb588d6362a5abc31716ce178c27e8db8967725442018876962f01941224b03862a333c3404ae7909a2b7e20187e88fab1f54201880695b701141c0873c933f06cc0df801a933b100c4b0499782d2375a4c9c3150bc617942e686671a3d262e2828f049303310c6b7497588ee38024b3c08101d1255e0c98ec904b523c606e801a850b04fc14240cf819e35b2442c50b1dad1ef623d87bc84b7096c787434d875e0d32406c5051e0501b6219806c8e2f1514770452b88f614aa38ac1171d6d1c4e2518ec684ff02ac13f470d803a3b121e0c3c10e19054e09b81528e23126c21d465f8932197a323c50719ed12562868c7a878b124424a83c50c8d0a16056828481f3051c07c45fd86ea047e08f8efc8b63109c29683948633064c18c85b10bf611246538bde8b4709ac2478d0e82fb168c0be836715bd168e2d185fd06da0da457345fd981e0dbc56d45a3962e30422c3c53d083d15e625383d90729153e2568e1089eb09c473e44e585ae37e220ec5d90575104607a8f2c86e311c41c1412583ce067a080c125133e040472b8974820304944cf837105ca2034092899f06e20b5c4ab835b18ea11bc0804371824a267c18fc53d0a4d04762378c74820325d44cb811d130204046a58e60820304944cf811d02c6040416c80fc8573151469e8d26827b0f1c26b41259bba047420388e515ba13d44ce84b7132e0bc438987171e9a2cec4b38545027a33cc0928992835712dc2ed411d823a14f44cf85030a8a259c27a899d0e221c5418f8b5712ea30044c982b907ea1a04650854f0cca19ac331866f04e209e413a827d0c6215542ea85e909be12ec1b88cd50b4610440d58c710c8a37542178c4c835713fc14e8c4d086e0cd40d544118a7a267c340866f0bd20dc44cb895703ca23c44ba853d133e0fd42a289670a5a1c4438a8cd503b615ac5ce841d02e6221403a8083049a081458143718a8a259c0b782fb06290ae618f8b571802264c4c0880d09ea047429e899f12ea140c2a28967133a1c541f785191942) (ReplayFast.packedGroup 6 0x89466281a103b1151e6f886810cd615542588e150a8e1d02354c6810cc6310c28482f7168a1a341d986a90ee61dbc5178977081a373c2a98b0304aa170a354c6810cc6310c5a284ad05ee19bc2f485090f0a37b438b86a911cd1c7e34086631886176c3c284ad1a2627ba38bcd13020117ee515864901ca17ec51b4701895a068464445fb93da25c417b87670a1217ec34085db15ba154c5818663097612dc2068d710baa389a324c649136e26f4072894d0d0233146f8866b034223e42aa8b351b2a12b42588d1313751bb62518f288dbb22c44f68ba5105d1b3607a840919011ac62a984bb1c6d0c9e2a2818b064d1ab62a28d90838712c40e142b9831635f415c87168d5309e474046a1945e102451344cf899a133c05342b5856a1242166cb3d0599122e215848a8d3b05cc0eb468b84f2312448c4649911a100c4da463785060a2c05345fb947225c466189b6831f0254051818e8bcf2a342f38b5302122c522f3ca8d1539173e4bc880307e625b227ac4f51bb116fe518882d07e6287a2c5c1e1033d10461fc870485230a4420840038006192227cc003133d11b600188f0878b000c1e240cf8006033a15cc0030571109600184f88493000c12444118006339a132c00304c90c1600183048773000c6e141578006055a1cfc0031ad50d960018d18830f000c0c3433780060ee20ddc0030375029e00180a68653312433a8f46863730c44d942b598be1172125cdf1122d085e2df82390432124a0ecc4ab0106092a0e1c55519ea13820c6c4a50f7905fe1ff8a1e82f7194471d40e192121fbc5b9817310cd026e00181c2811f075c2f38e3a80f301e4339404584323c6a021c49f0a5d0106110801b8006006a01fc00300ca006a01ac13b01d1005e00180e10035000e04d800305c6026c6ba8002802310c45614003964e005c001809b0022062c2e7401796f200d40bf400381360b6c380800305a21c945bc801705120e7c2a2852f19560762008c011006a03a401f809b05b636d201fc0350022026c16d808f002e0a240428045008200fc00180430d621e3439c80f516562a4457e801d0e1a157c2e48b29015f0cac19b4043806a026c00b829304e21ca4021817f015e1d4c35640af806a05fc394801701360a4c13883f30ea61e22021c72900061474336855700862c9c3924043806a004404d82db011e005c144808500861a2c350809b00822cbc58482b5063604cc5ae404381360b6c00b8041007e2acc04d804302d20c6c754810c813f0fcc208409d8a8a06341924035813a0d9200bc035002e00fc02182151b76109204ec2e1013500d604d8041007e027474c80af07b2027c00b8034813f2de400b809d0136027c238847905a208143d98739042e2cd46e8409d802e0044074858b06c9005e04d82db0a8a0ca40c68011011e11b40bd8085013a005c31b85fb045e1a743d086cc8d3b05fc5dc839e8c6f0f6405745fb8136169e24e8c4e815f2cc405745479952137a212cc4f01350dfe0d08b34842f1efc724871e813f026c04f809d0086010401f821704223a6c23c847103421f343d987bf1a7618bc62184250e7213641bf8aa0884b026c0218041170a0bc465e437f896e37141c7403582fe026c02180410006388c3808761006a3a243924035806a198c2ea809b0a8a0a5c07a8c8506fe0bc419340af96f2026c2a280af084e06340bfc17f07ea0fbc350417f8eba1a72057c17f0342026c2a28045008600fc0088003084a162c1b280e9163e11b40e28ca50eca2f0c5f38acf17e22e740578ced04a20e8c2a3458b813600446c144258006026c072817b0e020b445e4872482ff026c2a28043007e004410882e105b603a40c58425064e0bc474b417b8a8a169a043c17f010e05ea236c09b008600fc1448b2c86ff05a42c543658136010401f818d02410d2e2578e3a84eb007438441d9894e1d9204dcb4306ca000c236809b0c6e0dfc354873d1c461dac10285fb06960f243b0850718820fcc0d7866b04f209d413e85550dba137c25581d918a21bb239ec003013618dc1bf86a908fe11c43df83d9069507660228041007e076457483e7152d0766022804300821cf45d58b3f16fe03d40ec473d808601041d883e716451bb60228043007e2bd45d883b118551aa63b884710f7517ee23784710ef10d2e001809b06fe17ec1a5878308e21d822fdc46508f21daa1a5c37f08da0d94283851b0cd615541058003069617ec71d8b310eda1b7410286e08bf70d2c1bf83650a0e146c33785e90416026c5a184ad0bf62a243548781095a0dfc1b2820b0136081454486ed0dc21ee22fdc37f06ca141c28d866f0bd2082c5a180031c461db410287810dc21b721a5c37f06ca141c28d86650c62082c04d8b4300060114021803f1662388c3b283f31afe348c39e84b3184e0cac1a5864d0bf62afc5d7856715c11cf61b2837f0416146c33785e91686388c3c0837f06ca146c33286410416000c3b286dd040a395410c85c486ff18dc1bf8043008a116c04f809d1ab90dfe04d8003008a00fc1bf876a8c6f026c31b800308d611f43b546378136000c69b8e7f0ed5026e04d8b270f5a1cf41b2800316f21d9416f82d7041608143808725052e18dc0d386dd166a2d0c00880e88f5b1cf404d847908ee2de204dc045007e0dfc39e800308da027404d8b791b96))) (q (ReplayFast.packedGroup 6 0x3be29f8ed2807300e4077403b80761532308c0371a9d092603282488297145430841278296049a288c0191c4113b60a284ec876309741d840118a22004204bc0970286267a3decd7f0e5b068407640978286145c1738841012d0a9e4eb8df11205025e767809684371ef44294097905e145c17e89eb0a3e19b42ab866b0aaa19942e68097155e3b3415384ff09fa2a344ec89a910320f2c5e0821b10a223fa10dc72d1352147c332864104622aec6af8ecb05f6086a546c51f0cca173415384ff17760684320806d01db07640768d02905f27ac5468143105d2a3604b8a8d00d92a3e1b58c3c951b0ed404b49eb9d9e050c4f58096885b0ccc216843693d704045dd8aaf0342275c4f1806d16d62cd204bc143012e267e238851705ce2fda04bcecf133e025c23589eb0a3e19943208aaf0f2e270c2838c9d09fe1daa4f5c1430a0614643328641133e025c23589eb0f2e254a4f5c143133e140c28c86650c82025c2358797101222045d289628f2f10ac3b54097933e025c28b82fd0286147c33785e913d62abc36a89d911fe20644d4869d11251b5628f866f0bd219ac2aa86650c8218c46f88d7f1b3a34340d2890511ee1fb443286d511f606a419983cb18f236ac0b98796951310ac22549eb8a3e19bc2f48a8713d623b44048881132a1a744b14a879296256447187ff0d3a21da4f5c9eb150e23c44b44a87974a1eec40749eb90f21eec443499f8286040404b851f0cca17347678de91be2378a420c46b17ed1e5e5ab8f2d04a603ba04bcabd0a2e134417e8143157a134442085170a3e19bc2f4866b0aaa199432085cd0c62025c28182e701fe2cbc01c8231133e2eec64e8aaf1d9a13fc14d8797135220644e189d918f203cc7658d5f0796086a3cbc1a1046206a46ce8d0d0666003c3cb858b0ada329c0178acf0c762c224cfc4d1157a050c4178c4b034222762558797005e2eb2420c101155e0b2444b409780d2025c5e8482f92a626543dd89628ee72f845f5835d17e51db60808aaf135a20743b68896898b02045b1407d895601f4543414382860b6e0de8da301ce1e5a164c4031092292c4e7809f02e62812134c15d1ad1068e34081c30cd5050e06c84651b1103666d880df105e26d407280d90a06146c33286410f5a165c22182c904d2050c4f189af103e241444c8c4b1b5605cc1788b6705da08dc09181348287146c33785e90cc6175416d88c111ba22a443987e701ea312c62282bf05ee3a040d184c5028605dc6d942db8806281c5d2884a8593145c4208827082109a63b988d281b30b6c44e82cf055e0b3c0da80d9059209a244ec2db105f0b3c0f2816085b7037c41785170822368c4f582db0a06146444e87398cde17a439c89ad103a275c481806d03ae05cc44b47398cd615542588739135238ec47f489d8a06146433785e90cd61554544899f00da146433785e90cc6183433585550ff220a44fd849514091fe617b889d187a21c46d587f8933f24ec4cf8a0c95131464331860d18861eec39c89f70f7a12545004a3b803607840cf82191caa12b460880a30ea927ae28183ef07ea20ec41f87390d0126d66d182da933f227461e49719126100c4e549198fba100c41c491789623a32478c5090a3219ac2aa86650c82312c21584b11abe1c7e38f8eca913b3a0426e8c4490cf03d41f64851896238ea417c0e5104d0b6e16d809a904f11c41bdc3d906f60e0c635857f072d1f3607f8cd88f7f297c3c247bd90a2390441347bb896231123dcc1011c8225923d9ca7b14ee12fc62247ad8f8a34343d747ab947604023d0c221033d1e5e2c5801a8f1b260c1f9880e8f1312ac4b38bac8f07206417b88268b1708842c544d78776135a3c0c8f7034e26a23bcc9d90f561ebc11884c68ee7100c5334677805208522e1c5030a69131e17b8c450cee131c61f866f0bd231141d982bf1d0205142e14771831e10820e2c1c51a99150e0db8440838f0ef41ca41b7838e06dc00d428f878e107a067ce83051e033c2a1476b8e82128c3b58ec68edf1504795476d82e62d9a3b5c4ad1b490fa60b98c410cde17a418a82fb05f219b42ab86630c1a19942e683f30a0a3bb40898bc1177a3b3400f8d4f0aea0d1420783e88ecf0a343704765860633423b0c3030ec113be24c84cb09dd1d866098d3f167a3c9a185c3090616029a3aec0e700351d4e3cb83148e8315042518c5a8ddb1504376473f851a358239ec8a308062802394c1e708b11c9618182d11a1519265a28d631d01151e10c8eca88231c9432486810cca19ac31886410aaa151c39e8729082224746f881008e7b247c6f889768e7721ec6f888668a8f1a0433286310c920bf4394873b0a8e290239dc7290d021c9432485031e8e1ce4459840314591ce63318c430cca19046c247298b4e0bf2392cce905f9104628184b11c2a348c6bf84df1d2a009c208471f9a42137a15cc2e105711c5e18282ea8d5b0b843564649936e1a0433285cd0c921aa66438970864f09c41934649946e0bf42a28675146a12c416d8e788a8f31a46bf42fd85fa151c44e840313d5151e32482fd05ee2b7435086810cde17a417b85db095a12c474082790a8e17ee79a88668a8f151c2018d131459151e68988b285ff344c13c891885fb03942fd86490a121aa44f8873f0e7625746f889090e3e0bfc17e854713de) (q (ReplayFast.packedGroup 6 0x15dc04b85030a321cac323881b0cd618ac00887aa8e5710c428185190cd6206c2aa862b13060d2c42044358eda08441a0857701c2025c6d8851705ce140c28c866b0aaa18ac240872b002210d403680f510a51cae036872a8edb0394070472b924a0d2c52943418aee038404b850301ca1cac5f485190cca1734643866318860d02395c06d0e4f2abc4c847239bce25ca36acaaf12c9131e28185190cc6183441489fb098e284a313c4bf0c8d15de1da80e0886b03fc59943418f722662179c1a1048e093461d86268423038428185190cca17340f4c0e50795038604b85030a3219ac31586650b9a145c0f4857705ce038417984350422268c4a588f7135626946f88011055626a44d7833583422a52108c0970aee07a407085030a3219ac315851705ce0bcc108894d1366204c39389b90e460fa2108c0970aee07a407085030a3219ac315851705ce0bcc21a86d5042211d45fb42118a2e0b9c10888190fda37c43ff42118a061464332866f0bd219b42ab866b0c5617340b98dab062e09c412983351dda32741558bc10226043427f81a1008e053410881d10e3211441a183410e56332238cc9011be2275219ac4a306691b5604b85030a3219ac31581e90aee145c17380e105e6199421a866f0bd22a1c3fc84310daa17e414c8719102a004440f47198866140c28c866f0bd219942e6859702e636ac18b82f10556008c09a812305d91b5628185190cd618ac36a8a9c886b145c17385030a3219b42ab866b0c5619942e6810113ba20744d689c7137632740b9834305561db408984ff08a2068413880471dd10bce281886510ee223c44a8897111a1de46f883430862224c228844d08ea0d5475540e18aee025c28185190cd618ac22582f301c22abc4ae8be912be2594008896881c30bcc04b85030a3207a42bb843508961c640708be90cd6155442c8831069620d242cc66f0bd219942e68c8702e6075c4bb471985e610d40f48577012e140c2258be90a3219ac315871910b210c440d880f0022201242ccaaf10151c6628c866f0bd219ac31586650b9a321c0b987191082075c04f8982908323a400888f28e3326640eb88ee8dbb0f6c2518648886b15dc21a8aaf10f110d604b85030a32198c2bb87190dba10c421a881b10f510d621a80970a06146433185770e3207a436e84310cd6217440d8be9110d206e67286628dbb2abc4414435812e140c28c86630aee1c640f4843510361b746c580e090371464332866b10ba36c446988731b1a221a38cc719116515de0e281e9012e140c28c82f30aee36c428185190cd6155431586650c62104454e8d9d0ef2206c4d5899f135d206e28185190cd618ac2aa86650c62367433785e908061fe44cf89d08ff3240440d869d13bd1de644c888f002222522bbc66b0c56275c4dd8db115190bce0f480970ef236c428185190cd618ac20887f905e615dc4f584310a3219ac2aa862b0cca18c46ce899f13fa1ece25f8cf68aef28544788a0a85e7104428185190cd61554201884105e615dc3fa834b10a515de28c866b0aaa18ac33286311b3a267c42542f38a0614643328403082219bc2f4866d0aae19ac2aa862b0c8218c40b98dab062e044417a82f30aee1ecc33785e90cd618ac00881d7124915de6bf8d9d1a1a10b44cf885904ee08cc6838e55075a15da42cc09f1255210628185190cca19bc2f4866d0aae19ac2aa863110821eec42c484182e6210449c81d714ed21066ce809f0226249c5478a588ff31fe445188a5032a22a23fcc50310821fe242ec5550c5612bc0088e3b10d1210672185188ff31eec46c47799b6207a404b85030a3219bc2f4866b0aaa10443bc8841101a1fe442e48418cd618ac4fd8a13141a297450c480d82e60c5c4208279013e24a23bcc5190cc61c6630687e511ae22fc263c34310cd0cd62a0895312aa253c21583350c8d10d64418a89119d0cd61ed8c1a83d3134428b843505ce0cd40e080970a06146433685570cc61834335862b0ef2131c0f48431048a26f44d789591132272440f834319ee36ac64e85311bbd07a628b82e70382255440d8895135605cc0898b57008e09c477981e90421131e4068aaf04621c6c4b48719098d20360e085190cc6310c335862b048a2abc3dc4245886233e42578c2f0432113c138824503a2189a3bcc5030a3219ac3158101155e26ec4ee89e3138e0d0c64e84ff00dd10d60e48335812e140c28c866b0c5619942e6841115220cd454e87790797321c08043358a2e025c2408a9105ce104428185190cd618ac33286410b9a18c421a8a8d085a35fc6ce8d0d066a0f2c4d78959113227244ef881f1dda0d0c6d5803b10190f2e28185190cca18c46ce83350c8234346bf842d0cde17a433685570cd6155431583cb133e255440d8895135627140d2817318f236ac18b810d04a600e221ac5190cca18c42258d9d15662afc21a834315870d545f54435886a260a55fc43513312ace28c86650c6236743318c430cd61554315899f15121ee2225caaf020110d65e4843508952a4604b8a90953b27644ea89d70022270a548c1bd0822145c24080e700fa01641aa8e04951b27744f189c714bb10a46fb47798ef2282c4f5ca0f002227da3bcc7bb0ef1267e2578f431e3d210642e88dd14ba20be0b9809e8823145c208473f81763ad22a6c47d0e7d) (ReplayFast.packedGroup 6 0x142428d8663188619943188db1028606846bf821a8287039c1bd83d9055e050c10781c986fa0ef42bd8f15083d06ee284851b0cca17340b8cc870fa9038606c816b00220a847a38bc710750366008816b07e60fd407085090a3619bc2f486650b9a036448a8171115a05cc0eb8db1144d05c60728c8712d90366008816b07e6036407085090a3619bc2f486650b9a321c23982a102e207240dd81730806075c52641bb8d7e06ec6a641c99246100c434417190fa260c34e88e881c300441f9850913ea146c33285cd190e257c0728403113d0366008816b01c2039428481c90a3619bc2f4866b0aaa0fcc0b88db101b22964493869d1179038600883f507e605ac28b80e1122a173c2458a2081c300441f982a101c1072600883f302d60724072816e8393257c485848b13ed05ae0b581c904220ed400881d3048b03cc28b84030b7e0fbc41c41d38a12146c3318c430422074c6248541043508460b581c900220fd4122829d0422142428d866f0bd205da0e9c16b0a12074a14ec50900220fcc0b583b503a622ea108c16b039200441fa8211048b1344208421180220fcc0b5850913ee074e2158c4d01ce06841578143048905de0b98d9a82d70ed43c4410f90060fbc40240f38fba0fbc3ed40e18a12146c33285cd190e05da04fc313017612d425982f51969025e27a8b3480a33bf41b08ad0803f04645a440118022038404f801106b6025c281851902d6007c39a873313ba20744e38051112e0fa408084510e7236c44f14051813e007c4eb809713ba004428b80e505ce01b42a689e3088e12dc5fc401f813e01444b88051003e004404b85030a3219943188d7f0342131c1bd83d9055e083c1be835918d6063c2d8405181ca007e0b5809f00220d6c04b85030a3219bc2f4866d0aae19ac31586650b9a043c028895311261cbc40c89c313aa05cc6d58bc104220c5c08982ab021a094c00f80f30ae90146087851705ce05ac04f801106b6140c28c866f0bd219943188d7f1b3a009c5fb80e90f1211f4015802f150e2b3c5848df1158e18e4028416b813e025c28189ad02d6039444581958806269a0b5c5190cca18c44d48d7f1356252c3c0819509a226ba04fc09f021f0a84008409f8022027c070c479012e318c220820317ed027e008850301c205ac087816f0e7a146433286311b3a35fc01386411a1a19ac315821103a60d6c336855701fe065414e809f0806209214ec7d9115203d414f416f913e100c4fa410f821e0044070816b0a060a740b785190cd6155407f82c9080620bc42242c990da1f841a580f511a60a7e23e8b4882df140c28c86650c6236746bf80270c823434335862b0422074c1ad866d0aae15540b7829f08061fcc1a58db110950a7e3e9834b1b621f9a14ec5190cd615540b8417790fa100c4bd417182e2100c491834b1b6229320b8c869069636c4460416b82d60b24453416b8022043c0b5817105921f920b8c0ff0a06146433785e901ea1f345a4847d0416203446e8b2504f221c20b5c8bf107e2e944fd410f812e00442288788813f03d404f810f02d605c42ba416f81ea027c087816f02ee15d2108c43109820d1c22641d38862130c0e940e18022025c28180e109ee131c10888a50806280a108c5190cde17a4108829d119e213c49c817303ae36c453b429d8a3219943188d7f0856367401386ab06b6146433285f9053e0a7430887e30806211a308c5190cda155c331860d01ea027c1f6810f02ee0cac30844f78a2e0b9c27b872715121f3440544f7955e25fa263c097002211463e080e7048b06f46d1824503f20a9e3d0801a848b318c00d81f70f4108464fc88bd174a20f2070c8d71426295c41788568023038404b85030a3219ac2aa862b0a2e084400889a3137226ec15380e505ce091447c834b17d226f2122c1c117d209144de42a7936e1044268806c8023084407080970a061464335862b0a2e1db417384c7054e1c8c22889a500220d0c39589ae88a3025c28185190cd618ac07082110a2e1db417384c7054e1c8c31385550f560d0c3958211098e0a9c21880970a061464335862b0a2e1554070876d05ce1c8c31387ab0686114432384c30ef219942e6819903aa32bc2608011120a1cdc27b47ab91f60d2c5f489c88ef3253c008834312b21cae23a8ac28c4f10c428181c117d2091431389c88e471c8c395877911ee37c44d447798862140c28c866b0c561de41a184510cca173432384c1098606640ea8caf00da1cbc47f84f78c8e0d0c28c86630c1a32541f684f70a6209dc2a94779938637c447d472b80da254a391c4310a06146433287b30c8218c43de89c2854f131c108876d01c2025c28185190cd615544d68101054e3bc4481857717d2278a2bbc4b71c750a9e28185190cd618ac33285cd054e15dc1468b350dab06841554577951a275a263c2110eda038404b85030a321994320863113ba25544d584c71de224042bb8be913bd15de28c866b0aaa2142263c9dd13aa1c64225cd7f086b10ac396421181c208440728435155e257221ac09701c215dc10880e50a061464391844b086a2fa4218866b0aaa206c473834b12ed10d66d8841086830bdc642421181c2025c28185190422131c07286d50682131c218850319ee2ce42188503103614621a0c4311036257a108c43517d21db410883410862))))) (q (q (q (ReplayFast.packedGroup 6 0x344a12dcd3b130218ba0f5c46b0a820bf412d865f099607ac6d0431d9a22325c37042fd89322ed216fc29308d63b0216ec945076900fe017803e85b702ec62b4035805e00d2124c0c304910b3e1128f16859b127c1128d1302ba133c228425b87be096a162c11515e2108a157c1df1e710a5616a8bf6836b0c0c69f819d036903ce07983f507e622b2130c2cd05d9096e23484ee83ef141c6c941f1833e006a0f1c225021d01465f58be100a21dca0dac2c505d9005e6d181b5002e0aba0e2ccbd1d5e0e3a0dec5031c5506c6214844e818b137c04dc3c90591005e167801680ab09c46ed40179b6207144da809b05be0b7402a8017036206f411080c4837b06f44da8269050617120eecd2109c106c60088f3f036207744308a1d13ce39cc0b98f4711c107760088f3f03ba03940fb81f104b620840f1890684b70bdc02686710cfe05cc2aa8e3b0ff907de42d89e11df6236a0f8c8df113621d47208c730695078e0b9808e83bb00440ee80e5115507762018a0881cf31cc71d401781ce368c4da809b055a005c79c822d03ba09a2073c9b51b46039c3aa815d032708b400d405585b60152062cda30eb9015604d82ad0326031402a81f083630044260845514fe24fc4ed8a111b7a2d1202ac9b51d4e078c238809b03ee015412d845b0362135c09e842084b7368c1a885fd002e10840af851083ef26d47538471042a0984261838108420d4420a41f1818a064c23889b503c615d422b41e383c60674134419381ca026c15680c5032612741ec839d1b3215fc14a875c8327064c1ec80c483270dc4062c0e501360b7c17e848105ba26d40628011088e3cfc0f88afb0052082410181f716262f5c5c58bb701fe00ac0c98ec9169a016412d8e9f09ed07c64da82fd01360b7c06282dd0022173c79f84470902308c1b68412818b026c16f82fd05ba26d40628029023e0e6c24084a50a01031604d82df05fa120416e89b508f207c461d831d005e150c1cd80c5093a0d3a2a1c49f1ddd11e604d82ad05be0bf4240821508f2374c12084c7850611ca23cc09b05be0bf416e89b5063b120418e839b88f210442638a4513e628fc45b81730ce10c7624e839b1a920fa217ec0e5136a026c16e82fd00560164048875485fb039417e429583c231ea130c0d119fa098414a42fd85fa16fc2a1831c88ab284417b89da863b337470c83bb08a90bf62a189b501360b7c16e82fd0b7e0c742e7c479148a22dc4f989bf148612c477d45bf8136368c156875d03c23ce217ec09b136a0b7c17e85430af70c7466e83e88af3100c46a44c1898229fa2bace290ea9150e04d820503f2368c3ae8f390a85153642f84b110c1104e00884128a87368c4da875d03c21d540518e29182106c60528ac5193106b60528ba6800b06b400281b08a4311bc22a441d8a1e14d420e867c8a0335b42808c1d06c63052280c36906be30a227bc48115d913d61ec849d0739026e6d1809a898f0bf44f982f7137d06d60da875c898702840488294898312c453e44b58c5a13fc21c44b3880629b2252cd49072d11ce24e845087d30fa4702431d863a11cc1b6836915e511ce572836f18390d3e1ca8d49069d0c766108c3506d62bda162c15b058903c618e8472819f033c078449790861024426448b95d61482243cb9d02122c8223ecc5f1c06125a23cc411106d11ce5f38685159d11467888492882f2db457b81051691033e6bd80ce88273cfc2238c3887d3105c36b43ad94aa102453443878962363a18ec31d159a0d8c564431d86ce0c721bdc06b072d0d6623c8542868f341428d432d97aa108206bc54107be104c06b8d1f188d0c5e1fa83ef1075071e02b83d9038d0b263208e451d29086e28184b1090d072620285eb070d027e252809e81b3341c72a832d075a36b204fc28d03ca11ac33b824c8023027c00880d9112e100c4e740118436004406f81c9013e03644b841c9813e0b2400881c901b6037434086650c6235fc0d08663188619047098da314761c644aa42f5994a02141ee8426859305c400841c79a4a0df42558471038d074e0d08cc4813f074c04f85091bd6040204fc1d3013d0a7e25384630af20f6479183bd0afe0df214ec0bb1969027e04f821b83d2004204fc01101b6027c6f681779102100c4c3409f802205dc10d829d01b6142428d86650c82040c6868ded02e2091404f840312f60fbc0e48410813f142428d866f0bd219ac2aa88630d6e075c71d8279013e30f214ec011043614240bb851b0cca173464380db0f7609120e4c3d901ba036c02b8827039109165ef888682e3036c6d1817108d9086e0bb85410a12146c33785e90cc6310c36e42119dea3bcc23641e9894e3bd470e846c82ef05dc0e9c0df002105de06c8176837710ac28041778a12146c33285cd190e26720b8c221021f2f2c17740d981b6004600880d9021e20741f989c6821f142406c810f1052146c3318c43107e3994424410f80220fcc06c850913f6146c332866f0b9a17a40f48177117d03862018a4a81b30364070810f0fae100c40b410f81c20364008881507de0a8440940e181c2004406c83f3111e100c4e040e1802203641f983f5054226ca06cc0d901c2043c284851b0cca17340e28170821f038406c801101ca0a84087816b9986050e0d08d4c81c3036400880e1048a05ac06c80e10376) (q (ReplayFast.packedGroup 6 0x2b8c28d42478466322418d423387ce38f42608a21034208cc12385351c1e19ec32083d3152a289a1e9c27107ce288c13c8e1b122a289425483d2848f08cc1f384c11442288c17882f71366131c2ee8a2704f2245468882468bbb06842608a951441131e17b89b3046606842608a2107ce288c54a8a27098e156c123c2471449131e23b8e091451091e67c8f37145108ce1f38e3d0982288410c82331c1e0bc41754233843206841388233122a12a412340cf85c6033a260c4c1144a177448a81a7098e39444d945dd898228942fe89e90bba28944d985bf145203bc1788610819f11ec0674611852e0f9c51184bf1c7a10a473485348bfb130451283e7144612fc71e84290bba26cc14b8e69168917761f38e3d144617745148e430a3517761f38e3d144610a461882d7144e177433f84ab0385177625f87851c260bc432182c70c663b9a263c3e7144610a45498a2918620b5c0e28a2689830f9c71e8a23085213045148df1122a131c7688766898313044f484c7093230c429d847b13660bdc2ee8915034e322402a8cd68bbb1d9c380818c898f13044f483e71446289c25b817b122a131c2ee417b9b1a05ea2eec3e714461b840d08cbd09970bc468844c187ce288c2608a290a7e0b8c7508a271b2e06840d38915098e1b82260c3811be23b7c48a43e789820f9c6fd89e887cf13041f384e513650f9e1f384ad0996175e00b896c89972d145d4867a8983130426583e7095a28a4208852183ca176c1788f4a8997130451083e7095a132c51285211452140c2ed851b05e219943208d431ca9148613184c114420f9c2568915002e25b40d38521136632244f483811bf628a2290c915002e25b42608a211be21394514445986a61162260c309157a245422f8a27098228a46fd89e9136611942208279002e25b40d08d38898326cc00b8d4d12da115e0d08cc287cf115c513845f07ce28a4510822908ae289c26085d688af0f9c514801712da115c48a85211be22882290ce11002e25b44d982970a4219942e68143054914861f386811451115e2eb849f157a136c1f38a290bae10440f282b487cf175c1f38a21002e25b42378dfb0a42115c4f48c5f03ca124432f89b3093e289c6a089148baf005c4b685d7145217742fe8a211c22330c4d945fd944a10ac54945dd8bae28a4512801712da06846a68a21034e2454340866b0956177423581c3144d17765148d4d144216fc0f2845b18be33742ee45d7944a005c4b68dfb13d2175c510842b08ce289c27282b31365175e6fd89e908de289400b896d157a384422b89151366074414b82f718e217c42eb8a270b9a0aa40d081a717ca28822f8c50f0f7e0aea1f3cb071631072e1f083e7169106e60e581b90035173e12880888b7f0e040084109820e0424553457f8336005c0e744c7844a131a0a7c54519e5002e2c085f107ce0ebc005814e86af352c1ab8ec30ee115d61dd84d88a873b643fe4485860615141688d090909107e7798aa500350d2e1ec841f0696347c27d84148a2321ac2048868877b0ef47618394890b313c24e81b4861311946fe42cd836e3532145cf190909085e10b8e3a80f3344418482cd051601e2280cbb30a6d13ee24e838b07ae0e5227bc4b1122214d226bc0e3003513060f284c0898706cc6454217895a085a260c46b1e0112960408d3c88ab133c15a40c589620312034c069162d0b9e0ef8160838f005c69e81c712cd09a624e8db7037508a611483811e620042114c381002212740ca8269002e1154252822908660f6417344a5802e1154252843304520b9e20883f507de23d46f8880484d3088c6298dd8844735dc071801b09f2088c0ec42298702004424e8517032a115426082e71b32038c00d8229045a09a2173c01705ce10cc65044c187b212961c08011093a0654791839502760e2c210847982be105222ac0db0329026e2588785070e026c33d44278e0a3a521c0c54506520652065c059019601ea1a8c1931aa106ee1c0801a832b005c0dd801106a206546f68426849308943708f2f05d606b412444278a12146c33785e90cc6310c21385090a3619bc2f486631886127422a82250806258474082f704e213ec76886e088ab142428d866f0bd2091420189611d0209e4475442790f2221c7408b4504f212b46898862832b06ec59d8df1084e065400886810cca19bc2e685e908aa11a615581a10639115620188fc884f06ec6f88011111621943408cc50cde06842f4831c86a313441a844138852191a1cdc22504d10e0611682ea86a3035c0dd801107b6150424e86810cc619bc621860d0bd20e041cd84ef06a10e6e00883db093a11ac340866f0bd2198c3068c430a820d421c0c6810cde17a43318c4307b615040dd8011093a37c459d864913390d461c0835111f10e061cd83ef07010e6e485864911f50e061c08649121a243c551890a870323f44808aa311f50dc623584ee86a31924484434f845a043a1a5c3d9083e109c62e8ca5072d06ee6748017061e36bc1a88371069e1a0433286311afe10ac33585550c820d2c34086630a0623cc14b81ba869f1a0433286311afe10ac33585550c8224141a788e286e30d442d386810cca17346f4810086a3169c6d786810cca18c46f88101085635fc10d8244869f12c47238ecb034a392c26f434b89621c7c72342fd895a) (ReplayFast.packedGroup 6 0x2fc580828717362e540038b9701922e3c17984530ae6182c66d8ba317420ddc1334007850e2e6c1d180c716aa2e7417980910e7e182430385f50ad600f4003834907ca2c8408b80fc807b02fc58080c716aa00de0548091025a01c2000cb9f00022e5c0618b01006e2d540638324806f017401e828717360e9417980a904ea01cc1438b9b074a033455c80c9171e094c1278b93171a00dc30386010ad601d45cc832f1ab60b8203ac0a90126123c2b48b711a1e08c4174813100e903361438b9b074a0bcc0548cb1003a0bcc2b0828a80e72e8c0398b8f01922ae40668b55007a0bcc1438b9b01220b6c18c83d50c12158413f810301fa09b218cc073171e032455c828717360e9417980a9097232c417980910bea15841a6827f1642040c07e42db96aa01741438b9b074a0bcc054827589da337a039c05d007a0a1c5cd83a505e602a412a84dd19b60b6c303860516aa15ac2ff8669018e2e4c5a78ab9003a01ca061c0bf15720a1c5cd8b9f05e62e541d28f0a80030a1c5cd8b9f074a000458080bf157200dc304856104e900065cf800101862e641908ab901922e3c12a824f17462e342478c6a82ab1584386413182622d3a061c28717360e9417980370c12181c2b0860102aa2e3c06180cd01922c045aa8ab9003a0a2e2ef8b9c82ab0a1c5cd8253049e2e4c5c68b9502aa0ffc170427595c22e52000c28717362e7c1d28275160202fc060803715722d541438b9b05e602a41458000806f0bcc1438b9b01520f3a000c0370c1218142b084ed0002013a13ac28717362e7c1d282f306322d54063827515710c9655c8321803a0a1c5cd83a505e61c2218cc169050e1082179c28717362e741b48b9485c30ba45a7412d825e04c40968b4e85271a1c5a74291997e15a4118823516e2168c5c6428b82162e72039c073046a0ba45c642878122024c04683b884df10ac041839d07920a2a02acd3900aa32220ffc51305ee12dc70741f583422f6a0c3c5ff19bd04f64a281e2813b027425988da813b04f43e1809d05e20bac0c38a7903e7135c0eec221045a3d1a0c3c7c31a9a066c26b409d9b62061c4a1809d142e2a0c13c83130bc2310c5368a5b081214020c3c4ab0106027450b87c305ba061c3398f2f04e2068469c807913c1061e53c8a8315022ecc04d409d99d202720c1c7850cfe15545568e5b03ba0e1a04ec5a71502005c0a78a79128602744f0899b14b614547314053850e014c1dc8cb6813b0b44181809d090904f600b899a82330e6c688826f1a2503c628684b11bfd02de00b810080cf0ac407a8066810f0d6c1aa406786b60d5408c8b3e80cb19d4080405385c2014c78e8d2680a7019c106828705c2060c0328bf305c2014c106808717d60d8c14382e1030601940f98187010f0b840434067816e014c170828703060194078405383060b84143805300cb349c0b28067066d014e032805303060b8454f820d16bd019602982e100ca04f456480b79af202da09ec065041a0b845f580878786349c0b28d7905210196032805305c20a1c149832f027a021c0fa820d03e607fc5ba8ba10c9a2fea0facad308922b440fa8ab8810f0194081812f061e3af42fb859f010d061e0ff8318827b31542218ebd0be618041d4832f027a120c1c440b783060b841e18c0705210196029818705c22b2c1068bee80a7040c1708183016e014c2b1859f061e04bc043810305c2060c17980b700a6157c2b5812f1aae0c8419283c70522019457f432583060b845b04321825e040c170818305e602dc029855f0ad6355c1908b5915fe0f0c03282908643060c17083b116aa07d45af42f3808e060c1708c06816f02cc05b8b5a830f0b8403583bf05220594693409993ce0e044ec406780ce02640c342bd85a20c0c1908f25057a1c943b28d3f04560bca190c325064219d2192c2bd05a21c943b28d3f04560c0c192852d05e712442ba8394857b151469f848d0a5d06e61798d968247068479e40a5857a2914340866318861994320861d07ce11046a6877503720bc4175819b05da048c51782bd148a0e14520822f033a384c052826b182228f21c2c2331c1612b42988689070a1002220c2bd148a1a8456e43e7857a291422088b5002e0f9a23ac409046511860ec822109ad0af615e88b50883100c51742bd8a7a0af41948a36868303d46428c810bb2101c2f287528577143c15d8a5f19190af629482d704660d044de801712ee0b9441a80f508ee0b8c4f882bd0cba15640d086830ab6122c5a2434188c2110400b8977137a068415485cb0baa0a5c11982e51bf620d41a089f087cf140c28d8665146e25dc6f8891f07ce140c28d86650c8218c451b89771be2247c2258a4087cf0f9c0d08de087cf020c79743279aca28fa119c5d7046627a42608a210c7e11d42548a2714520f9c51184b70bb60bc471e823313d20c9c74644a9915a100c50f4475846627a42608a2107a711dc69a423387ce288c11984b7097e289c51284c11442091e23a871084670f9c71e84c11442091c51383d3145208cc1788e0f04f225d448a42338466091c51384a91a22245471d86510b76350c11c44a9846632244d98247144e0f4c51484c114420f9c22382d71b8e07045bb43d387ce288c34085db0cd60bc42aa8e3b122a0bac688821919f22892123c23307ce38f41238a290637))) (q (ReplayFast.packedGroup 6 0x8fc15585cd0bc604cc0eb40bf834e2bba059cdaf1a9a1202058c28906060b442a28322815f0f641a581491bde329419640ad869e11b2055c98f190e274a00ec01700170074005853d023a367c3ff880b101e320c40082f70ce216b47904089896e297471c84de803b204400288090d2a0b32005c4a30d2a2fa42a083db1012001440885871d7211ec21240058a2e0074002801d0a2e16fc005880b020210ac044880f1526068416f40a98956068a044c2290112007628b80a90039022628b8101000a151425882d11cf100160028810801704042158811183e19943318641188612fc005401d90220074400838101120b440da4089902200740428800803b1fac408801d0d0219ac2aa80891b6238ec40740a99022023626582fd0bb50226340866f0bd2140c34986910fd6127440384031a5229844078add04f206bc0eb84bb097a0bec14e4085857a0e0203ac30506160042039c475146101c600b897880b300cc0744057844e35ca027c4b1095609ba023c01712b100fe2678d12805b0af4080402b8e3a0914016898d008e1a04331860d005626541148983007e10241ec8add05e209a201fc98312ee140c551899903ca00fa023c24501b61e32016c02d048900fe4c18da70a320fac331402b848a00ac38e8d4d130626342048add05e200cc0dd403d87ba01ea01bc4a701ba084401acbad010a2efc789402d8d0219943208631020200ac4ca844b1e8d00ae340866b0c56140c08082a112ee260c6698ecf13310096017813901d10076187800580220ac408088010a061a04332866b0cc618c4320862b0aaa310c002801d101235fc2158025101612fc4428d6f1a2a113460b84d3075e0cbc1fc8de4804b040400287eb0d02199431888010022190433585550cc6310c00e88091afe10ac10d880f00221a0433281011002190433585550cc6310c002801d101210ac235876b020100763f5801d101638442568e3b08be203a00ec1011a2a305c1fc8806800b1a043318c430cca19043188101003a00146bf8809157a384c405401d885610c44048abd101500163408663188619943208101000a12b40054005834208c400886810cd618ac332864105620404400801d05e20be41758219004a202c25f88851caa022419f8004804b07947a4401d8d02198c621850302021e142ed880f097e0a34405846b03ca13cc10a81cd08b5002e6a385c28013127469840078a0a0d1c227400385ee383a000c00b172e00045908003022a10840b18c468007002c5cb83b707b20d4a000c00b172e2e545ce800106d200d45cd400181d6002c5cb8009000e2d3c0018001157200ac00b80e9039a10841e1805706a500065aa8b95173a002400e8001008e00b409085630b3e0a14580802f1bde1f040744003972a0024000803d173e106c0ac84191736013c55c8037004a2c041d38def1746090c001819f007d013e015811b002e03a201ec007169e2e7400e83e30b12333a003c153007a2e7c5ce83e300162e5c5ca801d16aa10840278ab9005a001c2b1404f86ea08ca01ec0090d0d00b601085de80172e545ce8009003a0d7c0168b2107ca3afc30a8581001603e41498b9e805b2e541958b9d06be007408a8b551dc62e7c578811715720084059802d009d00de00e8b9d06de09fc2b3860b0ac6167c2af856b015600241e783a5074e0e845cf8ba317321a1c0358291169e2e3c142807316a9009600e863d1ced002600e8b95006e2e6c0128b0102762d5409c8b4f027e04bc05d81790b3a158473b8ab90b42182c2cd8db1173a10842d883690e7e0f3c5cb83a71746139c1e08b93171a00242418c6a806f2e540128b0102762d5409c8b4f027e04bc00e80371572008405981790b3a1584027836d173900de0128b0102722d3c017812f00022e7401b837500b2045c59080d507220e4c5cc8c51173e0ffc1f183ab024d00de5ce8b95004a2c0409c8b4f172e0d7c1c883d907262e646288b9f07c205fa012cb95004a02c405580ad17362ae45aa83d918c100965ce812f00e22c840128ab9022e00f2012c025003a0db401b407180ea0f941f18b97173e0f0c012812f003a01c42b7859f028216bc5aa4075804a04bc6ac812f003a16142cf80f902822d3c09b8b54806f09fc055865a806b0dcc5d0402d806e157a00ec01d16aa00b455c8115090d00b60168b9b02063bf41bc8ba0805b00b400e8b550206005c01a402d972a2c04058802d06b60d741b58b9715722e84103820d16e22e3c11b856904ce15c45d185c704aa0a02016cb01079200b403a837b1572009400e8b5500e61c2203ac02d15722e3c58081550ada180c304863b0ad2336c118823516e22e8c5c6819b0b4609ac1178b9909063c1a016cb01011a00b45b88ba1004a01d41068b8f0ad215b42b985ef0c16336c5d18267015e2e5a046cb010206000402c8ba100eb0ddc5ce8331172d01ce1d383a5174609945cf401d803a040c01ec16101fd00de2e480ae80030004580828717aa0304210401d973a041c59040078bda0fda000c0071572024401b8b95011a02540008093003a2d541cf8b8f000e2ae45ce82f3050e2e6c13f8cbf0aba159c1188237046a17ac3058b71171a0f446878ba30906123c7838b98806f040c07e8486803b001c55c801d173a0bcc2ef855f0ad600da003c091017e031c5808b55025a) (q (ReplayFast.packedGroup 6 0x30c45f4872e833f1cdc79b87ae8247005c0a48159024630c40cd871b02e6058a091c0170b4a05240ac86fb033e002c0b981630e3611ec383812301ea1c0c1f8847b003e32420cfc01705ca37e429586ab01821c6a0cdc2d9001505260a4819b029206d40cf86c8836b0524360805d02aa1aec0c186b500c2345c2dc861b00be018c69586bc833f060c0a486b502b201740308be908ce1b143558621034e10a42da85bc8337005c35c41839a6605660a481590d9d05260c1806300be05242dc861b03361e8a0a4c183033e1bdc0aa875f00ba018468b87cf17d21ed43108148833f060c02d808305ba1ed43d1819f0c3e18d468687c709f23cba0cfc18300be018c0cdcd2b0f1d063602e80610f8a345c3ab416380ba01840b14187802e1bf20c1c53d1892055429e8cf31a62128c29e86750652018c02e80610dd21d3c3d787a91a2e1b1c244417f9d0e11ec23b87ae82f31a9c5f486ae82c7345c73381d682ab320c0aa415988061e8a0aac5a70f8e151400b8721189233cc37b87b502a7017403085b28293005c390407f802e257a035c49d072a0e7403f806a8213128c665406b80d6006a05ac0b504a231942e740dd882e042406e4141833e135a070cc5f19ba0e5a06eca9902162c6a06bc3e909d605f2043c10301ea0d0c1f8808701fe2cfa01bc01712fd00d610880db094e037401a400581ae00dc15080db01b20fd407283b5000a37c447a40d9803a0fcc11940d7806e0a8409880a981aa036c18b4037806e02a41f9850707de146c3318c4301ae036406f88af1b6203c405240df838e02ba06cc8b301b21f9206bc3ef07e6100c06b8a2d109203660b880ae81af100c283851b0cca190431883ef07e6348c6bf8d0d004e036410c80df0d4620b406b80f91095037e0ca83ef01be038405780f3849625ba070c50701ba146c33286311afe06842558e1f08da077c0f840a9806e0384054840301e60fd448c80df12f637c40b8892281e71df43bf823301ae03e452640a981c200dc0a080f301ae02bc05488c08283050400b887c82831afc2368015032a33140d081df1be221a435f82a6806f05040a48037117505262018037148d05060a083ef0292100c01b80d50f221e4c06b80f914cd05260a486c3115e0d644624149806e035406b894911a500de01b801700b1050607083f307de050420188d1006e1f920a0ca2d14ca1e6c20f829e81c3038445f413f95522dbc58e413b9afe040202cc0591a99048e33c83df0eb208241c140ef818e2a82066cd330fe2007438787fb0a7a04746cf87f70fda0334067c5cb190d033630c8a5c803b033405280cf1066007412380d4803b0334052801d106e14ec06786ef1065007606680ef003a068405280cf106637c43b387ee81df005c662800a819b0074066883701de0354340866f0bd237c43f78cc50342033441b80cf1066021418e882281df050c21980cd106e330c00640cd81de03346498812819b0ac4077853f019e20cc1718dfb1062048c3f7849f019a0a240dc80d4824703bc6fd8831136a002c14b80cf10663d0406a849b0f4d03be4118017001603bc17b812301aa37cc3f7813b04e2033c4198d130e021b8209dc0cf1066143c17e80028247033c419897508ee1fbc0fa855a81df03bc3f780170016204c00682d7034e0502077c0cf1d7620ca067c017001603bc411813b019e11dc219800d024602942588cc7191209e40d0843d0fdd048e09180cf0866005c005800d01de208c09d84770a76128409f84ad097e13c441881fd17c904fe19a8c888247033c2198017001600340778823027611dc0918c910149048e14b82f70962331c2f88123191103be09d83d3019f04ec24180d5027e05241878dfb019e03bc418848b014a0bc42858182829304ec00b800b01aa10ac4118149014a0acc7518812829305240d08823027e035409d8c31051a063440984ad05ee143c55682190b210526411813f002e002c09d8149014a30c40c68b051025052609d8823002e002c2588c8910260b5c06a8141838a1394418413f81aa10ac00b800b02761fbc09f88231cf6204c61880a5096205ea09fc017001603540d3813b0a7e0b8c6fd8831027e365c052413f98b204ee41b869f0d3636c405280f98d0212c4723866b0bb62394129855501f2137a09cc2ad00b104de231830882670af465141319dea0b32096c1b30b15049e01589a082431334786405186b60142017c02f05e9046e1dd828e822f0af43b04115865233cc06a400d81aa03f4006402193e609e4490400d81aa129c5f4843f08761194100820503de081c245844700022b4c5e28be300423a94128855d0abe32e42e481d5001a0ce207ecd01059903e605e83a5030d038e07181ba81ab36c407c80d5136d03e607c8475145503e607c89ed0562104451c80a501fa172c6218e331d6628d207ec0f913da26d435440f981aa104451c80f9023a28ca07cc0d5082228e429e89b7014a1a2c0ff40d59d4628e405285030a3619bc2f48663188603e406a82f10606176c3c289ed095a28d417f831281f322c42018a2a81ab1da4176812b05d628ac10c8e0d146a09a411583b8819b0a245ee81c105a503262378eb0818f10a425b867b0cfa19fc31886330aaa3734037835d09bd030e1a18b688183144c25b82f71c69011611c80451c7502fe05f81a704f2) (ReplayFast.packedGroup 6 0x3b4253843313e610fc03981a11cb200320a9c6430cfa31b2076c0ed116e03e62018a3080a7014c35640ed8a8a045205cc50d01aa02943bb809d064e2c2c2148ead0cf619f433f83450c6217e4319858d0aaa34ec14c829b036213840d4825101f100660c38930802700640098d01039d00de01b815314a100de01b80b9013a1a0433286310c82060c52b842b1afe06840768154830700dc05c809d0d0219bc2f4818d13f2005c4bf81d30639055645e8403149102e67518037095608a4698809c80ab2d1434683b305ee0a5c2f485d30ab20c4c18a82a918e202e40a28154806f00dc493815314a237c404e853d02a62944493818d13f2015452c80bf065222f202ac15314a2060c00b897f124e069c23d8c31138a01547288a5680ab14ec0c689f9093201520c1c15314a2249c04e80171be225fa0a9c183031a27e400b897f1e6e271464385cb0b9a310c2f18152832711dc743418d990600dc04e818314a20e0434086651b1a02c44934183813a005c0a8897e82a714f434689971b35054634086650b9a02f60a182aa80df2d040a88f331c0e094c13d83a503060c02003c4b708520ac4340800716823ccc67685db0cd6173c31585550b5601bc70383a3017a054a0c3c1e5184a3d120c1c58f0279052663f86671aa503e60a482b6805b00b407c417f805a32d201cc02d007105e601685fe82c700b430b4159805a3c2201dc02d007505560168dd482a700b437a4149805a1522045c02d011504f6016857c801f00b40074123805a1912085c02d03b5041e00b8133056202940f28d0b00020bc40858df912f227cc490800d020e069c2f185e10b7617346218239054a066412b819709fa16a43c2864a821737e40104107862627ca073c0e705620032073c0170266110c05281e51a16000417880e712ba06f447340e7805a02946f88cc51212140c2ed8add0d622c0a04fcf310216027c00b86810cca1904080842b08d61daa04fc10b01ce041c08181a708d6027c34086650c821e5c48e410b8d02198c6218017021604044b98d15046610244b7410b8d02199407381a70a82128c1ed8c49123a246c25f82c881cf150400b86810cca1bbc0734107802e068479880e70cca0552073c631027635fc6c684d1123902ce1f88a9715d203d41a189cc811b263449a8df114cd018e677823880c30c1c09582ec80bf238425888de80b7016c255805e80b7005c03187fd10aa016c415806110be002c2428e511041018e02d814f1055018624e805f80b6313c415405b80b636c4430405b80b6005c005805f10aa01843fe80bf1e8e1fa2030c05f10aa016c42f884d0806013c3f4405f909a017c16e8ade80bf1ff426d805b10be2134421854d01ce03c202dc49d00b634a4430405b95ce1acc02d8855027a1ff402f822d09ad017e13c8b65095a393402ec2f101c5016e02d87fd04f2005c219854315ce002c3598bdb104207cc573849d0d662f3c6b982eb07720bc46db831306a2125c2f084ad0a71016e57384db002e002c359822503b2068424b8e5900f22082021c13f020e042c54d402d824600b43328680805b00b43408122805b005c021805b0b7600b402e80610b4a1b4c68b8d290e35010e02d86631886005c021822502461c1c28384cb0291016e2e686d50086017c02d8063002a3bac26b85bb00ba018404686210dca100c35a408d8f26100c36240639b72016c0218193052e13fc021805b1dd60234031801a811b048c114872e80c7048c021805b1e7204941a881d10d5612b4003405f805a19bc2f485cd08d2010e021812300be0234686405f8246017c34086650c3a018c3cc8d2b0f0d010e091802d061e016c02187a90d0219942dd80b3031a107c37840b380862fa43d4408d8c86199c0aa4043811a048c02f80631b621a04332861d0f3a34ac3c5402d824600b428d8503024500b602186650c8200b40a78daf02461ebc04287ac805b010c01680b2829314d42568ed481671994320806300c2122433285cd0b4e1cd400b83ca805b048c3328641008602cc68681491be2005c01641498086199405986411a1a02c409180850de102ce332814902a6052405985b7189d02ce33282bd1a7e16ec091851700ba0184118819d047608f413881a105a21c9472e80b30425054e320812300c233e468e854f0d55052615e808d0f51010e0c3804302921b6a046c12300c6018454586808087010c3ad812300c601840a986650c821224046875682a7048c28d85070e85010e00b86fd17d21d3c2a0812302a637c402186da82a7005c37e8be90e9e15043ab81530da21b6a0aac0050a3d0526030805d1ca604c43a74123824605240aa84030e91048e0c1812302b2005c36941598246060c0ac81630de605e4295868e82f3048c0c181630de605240ac805f00ba05cc09a859918fe321c61886d882c7048c0a4818302b2017c02e81630d1e05cc09a859918fe321c75186d882c7048c0c1815905b21b641728e870eb237e423b86df0d560bdc07786e882470564091816302f205fc0cf8ea30d2d067e0ac805d024601840b181791a2e047435585b9188601320bfc05d00c2345c2e0865905ca37e42bb86aa82f3067c0da817f02f106d602e806119e1067e0cf87370a561a5a0cfcc3105b21aba0b1c1230292056402f805d00c205cc0b18e53026a166463f8c87033e)))) (q (q (ReplayFast.packedGroup 6 0x30f471d8e1705aa077c0ba816d02b2097c32b80008093003c0b88844801f005c081800f001a008e05784a501d1007e09889ca801f003c00f80ab149e008c0338a0902e60d6c081808914e60124538808706a6012c04e848101660d0c2578c3319761352043c01f001e008c04481030156293c0338a0902e60d6c0c7804b06aa02ca025c00f003e021c0448a73004629a4033804914e2012c25580ab149e28242868c050136274c17881e504c102ce1ad80b28093007c00780230112012c25580ab149e019c50481730f4a0d6c0818049012a028c0c78121017202ce04e84810185012600f800f0156012c02487a501171b841128249179e18da044c4d10097007c007802314d2019c0558a0902e6021c49b81a7055617442e686290bc634ec0eb809d14e611ac1ed85410e821c4c277811b0719012600f800f004629a403380ab141205cc04381a1055617442e686290c6a178c024893703ae29cc69d809d03d611ac3cb8a708093005c0df810301d1008e033801f0156003c5048173010e2fa45398d4d03420aac2e685e303ae070449b400f80ce021c28183f5011202cc0b98bbd13262d9c28e8aaf193a094c33286630cda0a6414d85970c1a155c0888113021a008c024804b029a04d409485930b2a160c007808b01f60cf42078dde8167140c0558a0102862ef2044c3f500ce021c05586810cca19ac33686310b2e17346c68de10aaa155c7768ecd034206a40448173121a13442558a0703460b3c50240898222044c0868089085a003a044c56d0b2618ec09a81470251021e00f8017131e140c1fa80ab12c2147433785e900ce05cc5b38271057e2544043898717d226340eb8ef111d5021e055801712c20c54178897b010e1504176898d030e001c4c440878156005c4b08c4911d6075c4c686ed021211ac25684131311019e043801f119a140c00b80ab11420fd428e866f0bd2199443f8067026e23146c6886b0112232c66281a109560c740d188c8811311ac3b74087803e23341fa88b9119a231c03382b10686140c28e86650b9a005c43f8087118a104c4c5825d033207542a585a8810f005c0a8887e80cf005c43f80dd01a9007e00f88b907e202ac1ad8103023a0d5c463834317ce019c600401f81b2007c29e835b0206047416283551d4614f429385230e1e083c23b8087180a27044e689d101662b6c1b58088810f272c523808714c5036600f80ab023a280c0588e3f13ea021c4d340b18156280c29e84771b3e28044d38e5f1892243200fcea30e1e005c4a880ab12c2013400b897b12a203d41f8801f18cd01364c6847708de261c4c480c7009902ae0588117015502c605880aa81a7050c18d40ab81a60364641814f14d2005c07180e714e212ac0e185d10155039e27180e3990603640a78a69126e005c4c789d30a8a394433a8a7081bb05ac44840d9829e03560ca801701ba261a069cc8301aa034c539819514cd034e06980d901aa065406ecded1395036606a80d3190629a42688c83126e274c14b8ea11a5a29c206acc8301aa2fa453940d581a62fa40b589d081a7005c641898d131e06545f48986814b04c4523405580aa0ac40ca873c80ab0ac40ca8509014a005c28d86630cde310c02a8176814b005c17b81ab0a122b7468d840702d2326c04fc5171bda049a049c9a9002223fc13c85030e62154c0d782f1079209a2047c41d181e0aec1d984c9028a188c09e4077809e3d1a013c1650619008601084b114e9008625f84b714f500764cb8314801b0034698800d00ee005c013801d00422574296800d093a12ac08a810111ce21ec258808f02e6066a013c021004e00844a6801d0042257466382790956239a013c49d0201008601084ab003a009c48481a7093a128c4f780a5096234b46bf84fd0c5a054a013c00d004e01de38780a4804f12ac03b849d123a10ac01382b311f1009e00682d7004d01de0bd80bf095612c424e8f47116501ce25b817a804f0c7c0064021894e035200ecc83001b00840398017001a035434086650c62007409d81011b3a009c34086650c62198c621866b0aaa190411980d31b62029200ec02100e6003406a85bf0d0219ac2aa8cc5034201dc04980db003a027c04b80a481a736742588e2d01e2109a049c02100e6003406a807700db001403640779be21a0433585550cca17ec25580931166031403b40939be217ec2018a2d0ec600b403bc4d101490036010807300ee10cc0b5800c80ef2fa405280170dfe00b40804073804204c46d88411057a04c40398021002e03540f1873b080603ca039c1311b62036c010849d01b214bc010841100e608cc6d1801d01da01dc0498e6d01a63d2467e8e9305860372069c1df09ad024e208809501a6038c049845105d231f2069c1e508b101de01084110d0219ac2aa80a50902079407382b51e92082c1078205095a1334157801b09be0c2c1e4807701a503b60c08189083602e4076848103ca1152076cbf7186e30b40e5815b05860bb205ccc5f078901ce01084111b4601e2038c04d00a9008603880f9116e03b44f98a3101b600741198021137e0a5c17b86cc804303e445b80211b62055406a80a50ef601e40278a428043055406a80f9116e3d1c24e892101da27cc6d880a501aa069c5ed89bf004208cc03980b9020e079416a8f49056a0bc42568e4c82ab) (q (ReplayFast.packedGroup 6 0x6413c88eb04e2000400e81d106fe0e3a00ec009000625440038c31131a006413882d7003a03bc12d800d03423a1200cc009000625440038c31131a0b5c00c89890a1612dc27086530c9e18cc62181b11d5e35ba00ec2f1058d006627280068007005c0048003131a001c01988eb018204744c440038a1e001c23d87410dda12b413880028013002400080070a7a061434c8e6f08f1002600e8019003e00740048007052e0bdc29e83410149007600e870f000d007601c80070a7a007400c811d0089007600e8c18808b00e44e88073139900e601c8033125e001c01dc53d0652000201cc0070a7a3724004801911fa0a5c47e82f7000e14f41a08922801300e4000800909063d1c01d400990920024003403b8262211201cc6a5000e00040418263007221243398f2f04e2068469c8079102d00e6003800104c6212c16e804f108900ce6998006805b355423b800680333a8c003cdb1000d003e26184d6800f000400c82dd005a006400780070d02199432086310002005c0808039086a261a016c0010032003c00386810cca1904318802d14de112c533402d801e000400c80070d0219ac2aa802d14ca33140d08096805b003c3408001003219ac2aa8e2d0792376200cc007006600ec00c802d125e3d1c000402d801e00b46f88a011c62299200cc143000e00cc00780450032391a022c00f005a1a0433785e90cca16ec5028045126500660078503005a001c34086650b9a00ec01986631886190400c8279140a0a943c284ff05e2151c1754019801e140c01680110d02198c62186650c8224cc3c282f11c260064176403b8066003c0168007002e25840808e3111d500e609d8986806700cc00b898c8067003c0038a6f0d02198c62186650c8200cc7098a6a8067003c016800700220a8c09b808c800f003c00b80fd000e0234003879f00660002003c00f009608a4000802d001e012c0268df1000e24343a58078800f003c025804d1be21a043318c430cde000402481a9034a01c401d88fd0dc6001c498852103ca1a0433286310a0604bc25684bb097a3ac422e8471067600342168f4d05e22b742a9827d0d02198c30685030a62346c0a2816302fe0fbc01c83ec8077003c340866b0aaa00ec04b8000809b003c00b802d12c20134033895105fa2502033c04d002e1c2c03c8000809b00b400b8961001e1a0433785e90cd6155428188eb04f215dc7158e8113120bc47a68950809703f43ca8001009600ce03c80328097003c340866f0bd219ac2aa802d140224bc13c8e1703ae38bc2bb8c3d1d020bc417c82fb0a6212b425d8a630176272c6858eb1021607941058b9108ba057c623403b8342003c07e802d007601246628a008093003c07e8001198633143ca89cb029216f42f28079125e011611c8d451c2d00ee0d0800f002e00b44b0870b093a1a0433584f9007500fe0df801a8077155410b88ea80670464016cda3005a135c000402d829e005c00780330e4a07841c089cb130e00b422b8f38805b1c941c08001031629942a28b0f005900ce0a78033029e003c000818b0d02151433286631b521904621838114c6384c5324033802a003c04281bb14c60bc40d5802d9b5e299a007c00f1b6229ca011c30b05d60bb4115812b014d003e0078a690f4a0b32007c033001e14b400080230c621e94016893701063764797867301a206846298d3b19fe0274095803e805b00b40114033800201dc538402d802e36344c740238ca200b400087a5012e24dc7a381f3001e14b43d280010046137c71d83c9141201ec1ca838b0e2d00b6019800f0a5a000433d865108661e9401689371e8e15fc0dd82f11542027424984ad0a6a38ec2878a090e4a274a016c00f0a5a0004041804f14e20894339827109c2008e2568492801f00041948cf314d100066d88001007629cc466802d0046003c0f48a69017e05c449b403b8046003c16c8db100762744448853d005a064c4e580bf189223f201dc53d005a008c643801d85ee172c2e68c430bc60074346402d802e003c000898f05b225446d8802305ca3a1c3ac804d0019008e055801712c2003c0008a0905ca3a1c6fc80b0801f003c01188450002016c29e8d4d0272149a011c00f0046212c000870f00b5008e00b80ab001e002c412800100b61f7c05f802301990006007804501561a0433280491b1a00043f984ab104a012c66281a10cde17a4335831d03862122000c0ab0a0601140ca86810cca01246c6804b198a068403381a90b9a10cc02a846d02e21b8c77682d503be00041578933000a348c55d802d066600ea033c6e700d212ac138874719c5012e02286810cca01246c6800f0096212c26887f28097011421980171b6205c40464049802e01246d8898c809301140ca80170e16003c005846d00960684033898903ce0494110804880cf01140038194809701140ca80170e16003c005846d0d0219943188d3b1312079c0b88049802e003c00580ab12c20654340866f0bd223ac70b82f119c1011628180170156003c0248961130e002c5f48d4d131a068428d86650cd616ec2aa80350422011447540498a06012406988c4809301247788be90156003c0f4884b104a1fcc13c816b102e04dc7998846809302ac007805501aa28043ca8791108a1a04335866f0aaa17a42368191009224bc6d88a6703ae) (ReplayFast.packedGroup 6 0x129c63b80cb18d600b202ccdb1009a004c027803b04f20c4c2f18d8d016d00ce00b812f1b62013401d8013009e040405f8005006a0162002c0050065017e002805e80b7001402d406d800a0272035c0050d9501a600287d080cf00143e54065800a2612030c00511c10176002887480ab001446f4053800a25aa028c00512b5013e0028a1a809b0014542404b800a2792024c0050f91010600289b0807b0014489403b800a251a01cc0050df100c60028906805700144f34029800a22aa011c005125900860028888803700144614019800a226a009cce9000a151400388df001300147a38cf3006500166d8813100721a043358555003a00ec00980050012001c451886d11a609e471d85030aee0064256802b119d001600e8039000a070400d800d00260c5c0108bf703de0582010c0050382007400680090072004c00d8317037e0ac400b81ed03fa0814101802109d21592010c0050382007400680090026006c18b8203040a2bdc255803b031e0d4c629821c803700140d98da308d90016624807d195a3bc401c80050986008400e800d0a2e11b400d8e6d0af613142404021807200142618cad003a12ac0f2846d1bfa006c0b0808104160932002c005195a2272002c4ab0a2e3bc400e800900720ef40108481000a003400b804d01ad008601c801d000a00341f482950095002601480090956020c59a8dd91c3e0a0c1eb836504462eb2004cdb102620074006801301b60c5c0108a530262004c00e86810cc618340068009004629da004c01d00121a0401e8662804304c4009801d001a036c18b80090d02198c0108925006200f449c4031803a1a04331860d001a008e55180008043008c010402b83ca127415a40218262004c018801d001a036c18b80090d0219bc2f4866b0aaa00ac70b8e3b05e23d341348020805704c400e80090d02198c01d80130e9a007c0158a0b007b07941f58000804704c401d80130062007400486810cd615541e483d707ba00f402080231c5a2832020c03d07ba0f5c1e48131002600c400e80090d0219ac2aa8c3d004638b449d403d80620f741eb801d0012008c009813114f60f741eb801d00121a043318c430cca190403a8e131e9a29da018c1310d0219ac2aa803b00260c443a886eb1b020f2461e87b08053036c01880db003a00341018029040e0384028403180620074004803d03ca37f41028160807b128c098801d001a145c240857a806304c400e8009001a005c70f803d01b6359c0208049175a00c417382050af5012600e800909f6008a020ce1f09f100ee674803b007100ae340866b0aaa0ac403781aa8027004c6d1802b095633140d08049049a17140408040809300ac66281a10026368c024846109562eb4120810e809b1c5402582d5052a07ec165404b895600a45d6402b802e012408086810cd61554332801309561344062802a809301240f18012809308a4009800f9b46003a01dc2d10265004e114803b00da368c7988013008b007426b81dd055e077c02b8c6f08fa11cc0ad8729040a0b2a01dc0450026007447a800d0002065434086630c1a310c20188690a222a8c64f81f7007621ba022c013003a003434086651b1a005c00583f5032a1a043328d8d0cc618346218001080621f42048aa3193e07dc441803b85e203ac6c3401381b6065401d8013093a3664157846c8027036c01d8017002602b201dc0db032a10cc28b801d000236c416a8005194207941658b3d16a20ff41fd8bed18ba2fd201cc01d001100ce0008579007200cc5084039800215e452a83ad0a1a00e449f803b008a14dc34185e9062609e47988a7e808b00ec3db805c807700e449f800114aa29f46d88a7f04f212c432a80f08067151433a803280731edc01bc4d7044206cc0ec40338a8a01843db805314fa36bc53f84b110aa0c3c01989db003a003452a83ad01ea0fc469740339d162842016c17d06fa0032012c0cd0fe9007e00f853d002e257c09889f7004a11bc01b802d1216397c6cf89a4805b34cc00f4025803e14f42928025023a00da012c9a5003e14f400b895f026227dc72f8c491215007e4ff802513ee145c00f40258d0219942e68017017a257a00fc07f13fe05bc00f89fb0d0210ac33286310c8236346bf872d1215007e4ff816f1be2242c3a2800f0451007606f80db05420f6407284f500d600946eb401991a6245c4684011834e3332004c13104520024008801712c637b44d44011803a002400b801900223cc4284801f11da24f428d86630cde310c038401f85ee1424715809e803b002400c89710022024c79889d88033002400c805512e1006600480110152323c3318c430032270c00082fd1c1500662818009002e004417b851b0cc6310c000801d003225f200eccc319aa154a00cc409191900260048381001a0c5c0048381191e0064331860d0002100c07b88bb092a1f8200cc5450702145c4b8818b0cea275c5878ceb0131002615c80090702003400c8ded07de270a00cc381155e25c2004c9b51b620e044ca85450012062c5878064801326d41c08176800f100c000c02d000e0024000803b1401002664180068007031c5854001802e00240008131130d000600b8003001225440038c31131a000425684b701922622000c00900062544003800109ca2622000c009000625440038c31131a))) (q (ReplayFast.packedGroup 5 0x2476e80ce801312dc00481311b6200f2004c0090a16111414b8cb3190d002617b829700120aec0b48040806b047c01a405d841e00d202dc20b00690166102803480af2e1c5a38bd318122c444ab8bb080ab07e401a404f803e011201cc039006900c601880348083101c013c03f0845009601f8dc0804300fc020804f0042055c21140218042009a001c0250005014e0108cfa80a300843c1404f804206b2026c021031d012e0108cba80933bdc001404598ea000a021cebb000501060108e9e807f14f4001403d8042283a01dc02112d100e61728002806f00840c785ae806b0c7c001403185ae000a015c47f0005008e23b80028043320c00140198046006456b80211805006600c800d15b1008e5ff8ad500522ff200fc46f0005006e23d8002802734cc00140059db6003a001c0050005002614b850f181d001609880090009003e7388422800b005c694800f003e00147a384830002004c0118031034e006c033802b052e143c72c8e7b1a720bdc205840d085e10a413b82730246023a018c0010026049c02882791b7e10240324023800a003c6d18f4701b6008a00fcc4f001e00147a38da30002004c029801d01b6016c00f80230081007e6c6860f003e005424a40239a520112009c00f00263d1c09880048027003c01c80130002127401a801d01b6016c0028f31007a008c20480151cd601140184035836e10fa004c52d001e12740044013989e127400785450011003e6748037025600ec01a8013001e1984689403589a200d424182dd00ee001201dc2eb006e04ac6d1803a806f0bb401f8091014600da01fcda305de00ee10f84ab01060ee41ce4037825605740ab8cfe806b01a401b4033808604fc5a5810515f100361b0800c80530d9c006402186da003200cc35f001900561f8800c800f0d0c0064003802e001c24e8c4f000604846cc80191d9e0014000840300c2008401480150036017401f808a8037069c0bd84ad0926086411c8063096a16f200ac49d1b320054096835100ba12b40bd4019800e000c2a083db06e1001e6d88017000e0084030801d001a04c400280130856006c035800300be14340198333006a18bc21c81a700ba33a4255802901360bdc1788f4d003100d62868c430c4a03c42998e95081e0722019c50d085610dc5868b7d09ee18bc1e68259188603c429981790809000e098800500da0004201801b0002100c00e800d0812000c6d880608027004c1da800108060152009c013009e0124019805509ae00d417882f700963d1c00482eb00ae00142968ac0806b36c401980550092135c00a801d009a00ec009804f1c9e0f2402c8005006a) (q (ReplayFast.packedGroup 4 0xe401880ff00b2015402e802d0002050426b8227077200840c0815f0256059a000c05d003e0d540168025007200c402c801b0046005c01f8013005e0014029804d009600dc00484d90002002c001800700a1000600b805d003e0d54000805b007200c407f805900aa008c201800d001e001c00a887c800f069c003400f802a21a2006c0151175001e00e853116f62ad40068b80800b005c000805d003e0d5401c803101fe016400d8023007e39bc00780050142006426c80110bce00cc20180068023002c00180510022100c3f14007800e1542012c091012a10540124015802a102402b401d956e2e0c0148b888013013c1aa80350031001e00e802b0076009c018801d001212dc01c801b00b2008c02d8055008e207c4ec89c9000e00545bf8bcd1756069c05a403b888600ec1aa4027803a00ac2218355003a008c0138031003a002425f84b7095a006c02389e313b2344c1604027803a016400e805d00aa009a01dc02b0039009e55584491561007600e8009006212dc02484bf0e22278a00ec009006212dc02484bf13c6276400e8043120900760048429006212dc0248399008d002600b801d001212dc6d8803a803b002400b80390016007417b84b7007a260c07a8015000e184c0a584070bca0c540b48026807b12b400d87408013) (ReplayFast.packedGroup 0 0x8a00ac6d1801f06aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22554 : (runProg 6 (evenMask 217) (s22554,get4 s22554 0) p22554).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h84 h93 h94 h98 h102 h106 h107 h108 h112 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u105 := (R (R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110) u122 122)
  have u74 := (R (R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110) u122 122)
  have u123 := (R u121 (R u105 Z2956 105) 121)
  have u113 := (R u121 (R u105 Z2961 105) 121)
  have u89 := (R u121 (R u105 Z2963 105) 121)
  have u73 := (R u105 (R u74 (R u65 Z422 65) 74) 105)
  have u10 := (R u74 Z440 74)
  have u41 := (R u105 Z2083 105)
  have u109 := (R u121 (R u106 (R u105 Z2115 105) 106) 121)
  have u97 := (R u121 (R u106 (R u105 Z2117 105) 106) 121)
  have good : Claims4 f s22554 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4786,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1009 84),(R Z5626 u109 109),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z2321 u41 41) u61 61),Z7777,(R (R Z2321 u41 41) u61 61),(R (R Z2321 u41 41) u61 61)⟩,Z3663⟩,⟨⟨(R u102 Z292 102),Z4946,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1205 u20 20),Z5864,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2713,Z3885⟩,⟨⟨(R (R Z545 u73 73) u107 107),Z5217,(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,⟨(R Z1574 u29 29),(R Z6961 u28 28),(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R (R (R u57 (R Z2948 u41 41) 57) u58 58) u61 61),Z4266⟩,⟨⟨(R u112 Z788 112),(R Z5386 u107 107),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R Z1869 u108 108),Z7549,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z3422,(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4811,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1054 93),(R Z5674 u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u112 (R (R Z2502 u108 108) u110 110) 112),(R (R (R Z7813 u52 52) u98 98) u108 108),(R u112 (R (R Z2502 u108 108) u110 110) 112),(R u112 (R (R Z2502 u108 108) u110 110) 112)⟩,Z3739⟩,⟨⟨(R u71 Z330 71),(R Z4983 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1256 u29 29),(R Z6785 u98 98),(R Z1256 u29 29),(R Z1256 u29 29)⟩,(R u126 Z2809 126),(R Z4014 u107 107)⟩,⟨⟨(R Z597 u108 108),Z5256,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1652,(R Z7217 u28 28),Z1652,Z1652⟩,Z3115,Z4307⟩,⟨⟨Z864,Z5415,Z864,Z864⟩,⟨(R u7 Z1981 7),(R (R Z7595 u28 28) u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3475,(R Z4642 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4873 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,Z5702,Z1105,Z1105⟩,(R (R Z2612 u98 98) u122 122),Z3803⟩,⟨⟨(R u71 Z362 71),(R Z5026 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1372,(R Z6831 u98 98),Z1372,Z1372⟩,Z2837,(R Z4091 u109 109)⟩,⟨⟨(R u7 Z710 7),Z5304,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1771,Z7275,Z1771,Z1771⟩,(R u126 (R u112 Z3304 112) 126),(R Z4434 u107 107)⟩,⟨⟨(R u84 Z903 84),(R (R Z5473 u107 107) u109 109),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u71 Z2019 71),(R Z7692 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3534,Z4703⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4901,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5814 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2694,Z3854⟩,⟨⟨(R u74 Z483 74),Z5054,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u84 Z1437 84),(R (R Z6859 u98 98) u108 108),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4218 u107 107)⟩,⟨⟨(R u71 Z748 71),(R Z5344 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1822,(R Z7452 u28 28),Z1822,Z1822⟩,Z3353,(R Z4478 u107 107)⟩,⟨⟨(R u84 Z947 84),Z5501,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2194,(R (R (R Z7746 u28 28) u52 52) u98 98),Z2194,Z2194⟩,Z3614,Z4745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4793,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1013 84),(R Z5630 u109 109),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u63 Z2413 63),(R Z7791 u108 108),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3691⟩,⟨⟨(R u7 Z315 7),Z4950,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1219 84),Z6724,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R Z2743 u54 54) u61 61),Z3967⟩,⟨⟨Z555,Z5235,Z555,Z555⟩,⟨(R u93 Z1590 93),(R (R Z6997 u28 28) u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u57 Z3022 57),(R Z4283 u109 109)⟩,⟨⟨(R u112 Z799 112),(R Z5392 u109 109),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R Z1894 u38 38),(R Z7563 u108 108),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3430,(R Z4610 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4834,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1062,(R Z5678 u107 107),Z1062,Z1062⟩,⟨(R u57 Z2509 57),(R Z7825 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3754⟩,⟨⟨Z334,Z4988,Z334,Z334⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),Z6792,(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,(R u126 Z2816 126),Z4030⟩,⟨⟨(R Z625 u29 29),(R Z5281 u107 107),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1658 u94 94),(R (R Z7249 u28 28) u98 98),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R (R (R Z3121 u108 108) u122 122) u123 123),(R Z4334 u107 107)⟩,⟨⟨Z884,Z5437,Z884,Z884⟩,⟨(R u7 Z1990 7),Z7613,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3500,Z4679⟩⟩,⟨⟨⟨Z156,(R Z4879 u109 109),Z156,Z156⟩,⟨(R Z1126 u94 94),(R (R Z5791 u107 107) u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2632,Z3809⟩,⟨⟨(R u71 Z366 71),(R Z5032 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1390 u89 89) u123 123),(R Z6841 u28 28),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,Z2848,Z4111⟩,⟨⟨(R u7 Z719 7),Z5310,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1787,(R (R Z7288 u52 52) u108 108),Z1787,Z1787⟩,Z3319,(R Z4439 u109 109)⟩,⟨⟨Z908,(R Z5478 u107 107),Z908,Z908⟩,⟨Z2030,(R (R Z7708 u98 98) u108 108),Z2030,Z2030⟩,Z3559,Z4716⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4928 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5826 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2698,Z3861⟩,⟨⟨(R u74 (R Z487 u73 73) 74),(R Z5199 u107 107),(R u74 (R Z487 u73 73) 74),(R u74 (R Z487 u73 73) 74)⟩,⟨(R u93 Z1487 93),(R Z6865 u108 108),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2920,Z4231⟩,⟨⟨Z758,Z5349,Z758,Z758⟩,⟨Z1829,(R Z7472 u52 52),Z1829,Z1829⟩,Z3372,Z4492⟩,⟨⟨Z969,(R Z5589 u107 107),Z969,Z969⟩,⟨(R Z2210 u41 41),(R Z7751 u28 28),(R Z2210 u41 41),(R Z2210 u41 41)⟩,Z3619,Z4749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4797,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1017 84),Z5641,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u63 Z2420 63),(R (R Z7799 u98 98) u108 108),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3719⟩,⟨⟨(R u71 Z320 71),(R Z4958 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1225 84),(R Z6754 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R Z2766 u113 113) u125 125),Z3985⟩,⟨⟨(R Z571 u28 28),Z5243,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1614,(R Z7031 u108 108),Z1614,Z1614⟩,(R u57 Z3032 57),Z4297⟩,⟨⟨Z811,Z5403,Z811,Z811⟩,⟨(R u102 Z1954 102),Z7585,(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z3443,(R Z4625 u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4844,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R Z5685 u109 109),Z1076,Z1076⟩,⟨(R u57 Z2518 57),(R Z7830 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3776⟩,⟨⟨(R u7 Z338 7),Z4996,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,Z6799,Z1341,Z1341⟩,(R u63 Z2827 63),Z4042⟩,⟨⟨Z654,(R Z5287 u109 109),Z654,Z654⟩,⟨(R u1 Z1675 1),(R Z7254 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u63 Z3231 63),Z4348⟩,⟨⟨(R Z890 u20 20),Z5441,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u7 Z1996 7),(R Z7627 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3506,Z4684⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4890,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1135 7),(R Z5802 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2637 u52 52),Z3827⟩,⟨⟨(R u71 Z370 71),Z5043,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1425 84),(R (R Z6846 u28 28) u52 52),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R Z2872 u127 127),Z4190⟩,⟨⟨(R u7 Z725 7),(R Z5319 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1797,(R (R Z7358 u28 28) u108 108),Z1797,Z1797⟩,Z3328,Z4448⟩,⟨⟨Z917,(R Z5485 u109 109),Z917,Z917⟩,⟨(R Z2053 u38 38),(R Z7723 u108 108),(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3568,Z4724⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4933,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1182,(R Z5833 u109 109),Z1182,Z1182⟩,(R u84 Z2702 84),Z3866⟩,⟨⟨Z499,Z5204,Z499,Z499⟩,⟨Z1553,(R Z6874 u108 108),Z1553,Z1553⟩,Z2926,Z4239⟩,⟨⟨Z769,Z5357,Z769,Z769⟩,⟨(R Z1843 u52 52),(R Z7491 u28 28),(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z3378,Z4502⟩,⟨⟨(R u84 Z1001 84),Z5595,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2251,(R (R Z7759 u28 28) u108 108),Z2251,Z2251⟩,Z3642,(R Z4775 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4807,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z5647,Z1023,Z1023⟩,⟨(R u112 Z2489 112),(R (R Z7804 u98 98) u108 108),(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3732⟩,⟨⟨(R u71 Z326 71),Z4963,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1244 57),(R Z6762 u52 52),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u126 Z2800 126),Z3998⟩,⟨⟨(R u74 Z575 74),Z5252,(R u74 Z575 74),(R u74 Z575 74)⟩,⟨Z1638,Z7195,Z1638,Z1638⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),Z4301⟩,⟨⟨(R u1 Z825 1),Z5409,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z7591 u28 28),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,Z3454,(R Z4635 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4868 u107 107) u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5696,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7851 u52 52) u108 108),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3784⟩,⟨⟨(R u7 Z342 7),(R (R Z5021 u107 107) u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1362 u28 28),(R Z6808 u28 28),(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2832,Z4059⟩,⟨⟨(R u74 Z683 74),Z5298,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R Z1735 u38 38),(R Z7265 u98 98),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z4362⟩,⟨⟨Z897,Z5449,Z897,Z897⟩,⟨(R u71 Z2012 71),(R (R Z7648 u28 28) u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3527,Z4694⟩⟩,⟨⟨⟨Z189,Z4895,Z189,Z189⟩,⟨(R u7 Z1143 7),(R Z5808 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2663 u113 113) u123 123),Z3832⟩,⟨⟨(R u74 Z478 74),Z5048,(R u74 Z478 74),(R u74 Z478 74)⟩,⟨Z1430,(R Z6852 u108 108),Z1430,Z1430⟩,(R Z2876 u127 127),Z4195⟩,⟨⟨(R u71 Z740 71),Z5324,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1817 u97 97) u107 107),(R Z7446 u28 28),(R (R Z1817 u97 97) u107 107),(R (R Z1817 u97 97) u107 107)⟩,Z3339,Z4458⟩,⟨⟨(R Z941 u20 20),Z5496,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u112 (R u102 Z2067 102) 112),(R Z7734 u28 28),(R u112 (R u102 Z2067 102) 112),(R u112 (R u102 Z2067 102) 112)⟩,Z3575,Z4738⟩⟩,⟨⟨⟨Z287,Z4939,Z287,Z287⟩,⟨Z1197,Z5855,Z1197,Z1197⟩,(R u84 Z2708 84),Z3881⟩,⟨⟨Z515,Z5210,Z515,Z515⟩,⟨(R u63 Z1562 63),(R Z6880 u108 108),(R u63 Z1562 63),(R u63 Z1562 63)⟩,Z2930,Z4248⟩,⟨⟨(R Z780 u48 48),Z5361,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1863,(R (R Z7542 u98 98) u108 108),Z1863,Z1863⟩,Z3385,Z4506⟩,⟨⟨(R u84 Z1005 84),(R Z5620 u107 107),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u46 Z2297 46),(R (R Z7765 u28 28) u108 108),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3649,Z4780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4787,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1010 84),(R Z5627 u109 109),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z7778 u108 108),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3665⟩,⟨⟨(R u102 Z293 102),Z4947,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u84 Z1209 84),Z5866,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2719,Z3886⟩,⟨⟨Z546,Z5218,Z546,Z546⟩,⟨(R u93 Z1580 93),(R Z6969 u52 52),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u63 (R u57 Z3019 57) 63),Z4267⟩,⟨⟨Z796,(R Z5387 u107 107),Z796,Z796⟩,⟨(R (R Z1870 u98 98) u108 108),Z7551,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,Z3425,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4826,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1056,(R Z5675 u107 107),Z1056,Z1056⟩,⟨(R u112 (R (R Z2503 u108 108) u110 110) 112),(R (R Z7817 u52 52) u98 98),(R u112 (R (R Z2503 u108 108) u110 110) 112),(R u112 (R (R Z2503 u108 108) u110 110) 112)⟩,Z3742⟩,⟨⟨(R u71 Z331 71),Z4985,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1288,Z6786,Z1288,Z1288⟩,(R u126 (R u102 Z2812 102) 126),(R Z4017 u109 109)⟩,⟨⟨Z599,(R (R Z5277 u107 107) u109 109),Z599,Z599⟩,⟨(R Z1654 u94 94),(R Z7223 u108 108),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R (R (R Z3118 u108 108) u122 122) u123 123),Z4321⟩,⟨⟨Z871,Z5431,Z871,Z871⟩,⟨(R u7 Z1984 7),(R Z7596 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3489,(R Z4643 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4874 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1121,Z5703,Z1121,Z1121⟩,Z2613,Z3805⟩,⟨⟨(R u71 Z363 71),(R Z5027 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1373,Z6832,Z1373,Z1373⟩,Z2838,(R Z4092 u109 109)⟩,⟨⟨(R u7 Z713 7),Z5305,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1773,Z7277,Z1773,Z1773⟩,(R u126 Z3305 126),(R Z4435 u107 107)⟩,⟨⟨(R u84 Z904 84),(R Z5475 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u71 Z2021 71),(R (R Z7693 u28 28) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3545,Z4704⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4921,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5823 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2695,Z3858⟩,⟨⟨(R u106 (R u74 Z484 74) 106),Z5193,(R u106 (R u74 Z484 74) 106),(R u106 (R u74 Z484 74) 106)⟩,⟨(R u84 Z1438 84),(R Z6860 u98 98),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R (R Z2902 u54 54) u64 64),(R Z4221 u109 109)⟩,⟨⟨(R u71 Z749 71),Z5346,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1823,(R Z7461 u98 98),Z1823,Z1823⟩,Z3355,(R Z4481 u109 109)⟩,⟨⟨(R u84 Z950 84),Z5503,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2196,(R (R Z7747 u28 28) u98 98),Z2196,Z2196⟩,Z3615,Z4746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4794,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1014 84),Z5638,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u63 Z2415 63),(R Z7796 u52 52),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3696⟩,⟨⟨(R u7 Z317 7),Z4953,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1220 84),(R Z6727 u108 108),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R (R Z2744 u54 54) u61 61),Z3974⟩,⟨⟨Z564,(R Z5238 u107 107),Z564,Z564⟩,⟨(R u93 Z1591 93),(R Z7009 u98 98),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u63 (R u57 Z3029 57) 63),(R Z4284 u109 109)⟩,⟨⟨(R u112 Z800 112),(R Z5393 u109 109),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u102 Z1900 102),(R Z7566 u52 52),(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z3433,(R Z4611 u107 107)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4836,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u93 Z1064 93),(R Z5681 u109 109),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u57 Z2512 57),(R Z7827 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3756⟩,⟨⟨(R u7 Z335 7),Z4989,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z6793,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,(R u126 (R u102 Z2818 102) 126),Z4031⟩,⟨⟨(R u93 Z628 93),(R Z5282 u107 107),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u1 Z1663 1),(R Z7250 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z3123 u108 108) u122 122),(R Z4335 u107 107)⟩,⟨⟨(R Z885 u20 20),Z5438,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1992 7),(R Z7614 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3501,Z4681⟩⟩,⟨⟨⟨Z159,(R Z4880 u109 109),Z159,Z159⟩,⟨(R Z1127 u94 94),(R (R Z5792 u107 107) u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2633,Z3823⟩,⟨⟨(R u71 Z367 71),(R Z5033 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1391 u89 89) u123 123),(R Z6842 u28 28),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,Z2852,Z4113⟩,⟨⟨(R u7 Z720 7),Z5314,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,(R Z7289 u108 108),Z1788,Z1788⟩,Z3321,(R Z4440 u109 109)⟩,⟨⟨Z909,(R Z5482 u109 109),Z909,Z909⟩,⟨Z2036,Z7713,Z2036,Z2036⟩,Z3563,Z4721⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4929 u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5829 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u84 Z2699 84),Z3862⟩,⟨⟨Z493,(R Z5200 u109 109),Z493,Z493⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z6866,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,Z2921,Z4232⟩,⟨⟨Z759,Z5350,Z759,Z759⟩,⟨Z1831,(R Z7479 u108 108),Z1831,Z1831⟩,Z3373,Z4494⟩,⟨⟨(R u84 Z997 84),(R Z5590 u109 109),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z2212 u41 41),(R (R Z7752 u28 28) u52 52),(R Z2212 u41 41),(R Z2212 u41 41)⟩,Z3620,Z4768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4801,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1018 84),Z5643,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z2423 u48 48),(R Z7800 u98 98),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3722⟩,⟨⟨(R u71 Z321 71),Z4960,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1226 84),(R Z6756 u98 98),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R (R Z2767 u113 113) u125 125),Z3987⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z5245,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7036 u52 52),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u57 Z3033 57),Z4298⟩,⟨⟨(R u1 Z814 1),Z5404,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1966 102),(R Z7588 u28 28),(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z3445,(R Z4627 u109 109)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4845,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1077,Z5693,Z1077,Z1077⟩,⟨Z2560,(R Z7832 u52 52),Z2560,Z2560⟩,Z3778⟩,⟨⟨(R u7 Z339 7),Z4998,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1355,(R Z6802 u108 108),Z1355,Z1355⟩,Z2828,Z4044⟩,⟨⟨(R u46 Z667 46),(R Z5288 u109 109),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1715,(R (R Z7255 u28 28) u52 52),Z1715,Z1715⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4353⟩,⟨⟨(R u84 Z891 84),(R Z5445 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u7 Z1997 7),(R (R Z7628 u52 52) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3517,Z4686⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4891,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1137 7),(R Z5804 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2645,Z3828⟩,⟨⟨Z386,Z5044,Z386,Z386⟩,⟨Z1427,(R Z6847 u28 28),Z1427,Z1427⟩,(R Z2873 u127 127),Z4191⟩,⟨⟨(R u71 Z733 71),Z5321,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1813 u97 97) u107 107),(R Z7407 u108 108),(R (R Z1813 u97 97) u107 107),(R (R Z1813 u97 97) u107 107)⟩,Z3333,Z4450⟩,⟨⟨Z935,(R Z5486 u109 109),Z935,Z935⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z7727 u108 108),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,Z3570,Z4734⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4934,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1184,(R Z5835 u109 109),Z1184,Z1184⟩,Z2704,Z3868⟩,⟨⟨Z500,Z5205,Z500,Z500⟩,⟨Z1558,(R Z6876 u52 52),Z1558,Z1558⟩,Z2927,Z4243⟩,⟨⟨Z770,Z5358,Z770,Z770⟩,⟨Z1850,(R (R Z7527 u28 28) u108 108),Z1850,Z1850⟩,Z3380,Z4503⟩,⟨⟨(R u84 Z1002 84),Z5596,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2252,(R (R Z7761 u28 28) u52 52),Z2252,Z2252⟩,Z3644,(R Z4776 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u97 97),Z4808,(R (R (R u65 Z34 65) u73 73) u97 97),(R (R (R u65 Z34 65) u73 73) u97 97)⟩,⟨(R Z1044 u29 29),Z5648,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u112 Z2490 112),(R (R Z7808 u98 98) u108 108),(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3733⟩,⟨⟨(R u71 Z327 71),Z4964,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1245 57),Z6763,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u126 Z2803 126),Z4001⟩,⟨⟨(R u74 Z583 74),Z5253,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1640,(R Z7200 u52 52),Z1640,Z1640⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4303⟩,⟨⟨(R u65 Z843 65),Z5410,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u110 110),(R Z7592 u28 28),(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R u102 (R Z1975 u98 98) 102) u110 110)⟩,Z3469,(R Z4636 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4870 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5698,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R (R (R Z2607 u98 98) u113 113) u122 122),Z3787⟩,⟨⟨(R u7 Z343 7),(R Z5023 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1363 u28 28),(R Z6810 u98 98),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u63 Z2833 63),Z4071⟩,⟨⟨(R u74 Z689 74),Z5299,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1765,(R (R Z7268 u98 98) u108 108),Z1765,Z1765⟩,(R u126 Z3301 126),Z4421⟩,⟨⟨Z899,Z5450,Z899,Z899⟩,⟨(R u71 Z2013 71),(R Z7660 u98 98),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3528,Z4698⟩⟩,⟨⟨⟨Z194,Z4896,Z194,Z194⟩,⟨(R u7 Z1146 7),(R Z5809 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2664 u123 123),Z3833⟩,⟨⟨(R u106 (R u74 Z479 74) 106),Z5049,(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,⟨(R u84 Z1431 84),(R Z6856 u98 98),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2878,Z4203⟩,⟨⟨(R u71 Z742 71),Z5325,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1818,(R Z7448 u28 28),Z1818,Z1818⟩,Z3341,Z4459⟩,⟨⟨(R Z942 u20 20),Z5497,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u112 (R u102 Z2070 102) 112),(R (R Z7737 u28 28) u108 108),(R u112 (R u102 Z2070 102) 112),(R u112 (R u102 Z2070 102) 112)⟩,Z3579,Z4739⟩⟩,⟨⟨⟨(R u102 Z288 102),Z4940,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1198,Z5857,Z1198,Z1198⟩,(R u84 Z2710 84),Z3882⟩,⟨⟨Z519,(R Z5213 u107 107),Z519,Z519⟩,⟨(R u63 Z1563 63),(R Z6883 u52 52),(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R u57 Z2939 57),Z4255⟩,⟨⟨(R Z781 u48 48),(R (R Z5382 u107 107) u109 109),(R Z781 u48 48),(R Z781 u48 48)⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z7543 u98 98),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,Z3386,Z4508⟩,⟨⟨(R u84 Z1006 84),(R Z5621 u107 107),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u46 Z2299 46),(R (R Z7768 u28 28) u52 52),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3651,Z4781⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4790 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1011 84),(R Z5628 u109 109),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),Z7779,(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48)⟩,Z3689⟩,⟨⟨Z294,Z4948,Z294,Z294⟩,⟨Z1210,Z5869,Z1210,Z1210⟩,(R (R Z2740 u54 54) u61 61),Z3923⟩,⟨⟨Z551,Z5219,Z551,Z551⟩,⟨(R u93 Z1581 93),(R Z6982 u28 28),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u57 Z3020 57),(R Z4278 u107 107)⟩,⟨⟨(R u112 Z797 112),(R Z5388 u107 107),(R u112 Z797 112),(R u112 Z797 112)⟩,⟨Z1871,(R Z7557 u108 108),Z1871,Z1871⟩,Z3427,(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4830 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1058 93),(R Z5676 u107 107),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u112 (R Z2504 u110 110) 112),(R Z7819 u108 108),(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,Z3743⟩,⟨⟨(R u71 Z332 71),Z4986,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6789 u108 108),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u126 Z2813 126),(R Z4020 u109 109)⟩,⟨⟨(R Z620 u29 29),(R Z5279 u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1655 u94 94),(R Z7244 u108 108),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R (R Z3119 u122 122) u123 123),Z4322⟩,⟨⟨Z873,(R Z5434 u107 107),Z873,Z873⟩,⟨(R u7 Z1986 7),(R Z7605 u98 98),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3491,(R Z4644 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4877 u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1123 u94 94),Z5705,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2626,Z3806⟩,⟨⟨(R u71 Z364 71),(R Z5030 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1388 u89 89),(R Z6835 u108 108),(R Z1388 u89 89),(R Z1388 u89 89)⟩,(R u63 Z2839 63),Z4099⟩,⟨⟨(R u7 Z714 7),Z5307,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1779,(R Z7283 u108 108),Z1779,Z1779⟩,(R u126 (R u112 Z3306 112) 126),(R Z4436 u107 107)⟩,⟨⟨(R u84 Z905 84),(R Z5476 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u71 Z2022 71),(R Z7696 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3546,Z4711⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4922,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5824 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u84 Z2696 84),Z3859⟩,⟨⟨(R u106 (R u74 Z485 74) 106),Z5195,(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,⟨(R u84 Z1440 84),(R (R Z6861 u52 52) u98 98),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4223 u109 109)⟩,⟨⟨(R u71 Z751 71),Z5347,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1825,(R (R Z7464 u98 98) u108 108),Z1825,Z1825⟩,Z3357,Z4490⟩,⟨⟨(R u84 Z952 84),Z5504,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2198,(R Z7749 u28 28),Z2198,Z2198⟩,Z3616,Z4747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4795,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1015 84),Z5639,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u63 Z2417 63),(R Z7797 u98 98),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3716⟩,⟨⟨(R u71 Z318 71),Z4954,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1221 84),Z6750,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2755,Z3982⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R Z5239 u109 109),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R Z1604 u127 127),(R (R Z7012 u98 98) u108 108),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u63 (R u57 Z3030 57) 63),Z4291⟩,⟨⟨(R u112 Z803 112),(R Z5394 u109 109),(R u112 Z803 112),(R u112 Z803 112)⟩,⟨(R (R Z1923 u97 97) u109 109),(R Z7568 u28 28),(R (R Z1923 u97 97) u109 109),(R (R Z1923 u97 97) u109 109)⟩,Z3437,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4841 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1067 93),(R Z5683 u109 109),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u57 Z2515 57),(R (R Z7828 u52 52) u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3763⟩,⟨⟨(R u7 Z336 7),(R Z4993 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u74 Z1328 74),Z6794,(R u74 Z1328 74),(R u74 Z1328 74)⟩,Z2825,Z4038⟩,⟨⟨(R (R Z647 u73 73) u109 109),(R Z5283 u107 107),(R (R Z647 u73 73) u109 109),(R (R Z647 u73 73) u109 109)⟩,⟨(R u1 Z1666 1),(R Z7252 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z3201 126),Z4345⟩,⟨⟨(R Z886 u20 20),Z5439,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u7 Z1993 7),Z7615,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3503,Z4682⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4881 u109 109),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1128 u94 94),(R (R Z5793 u107 107) u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R Z2634 u52 52),Z3824⟩,⟨⟨(R u71 Z368 71),(R Z5034 u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1393 u89 89) u123 123),(R Z6843 u28 28),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,Z2863,Z4114⟩,⟨⟨(R u7 Z722 7),Z5315,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1790,(R Z7292 u52 52),Z1790,Z1790⟩,Z3325,Z4445⟩,⟨⟨Z910,(R Z5483 u109 109),Z910,Z910⟩,⟨Z2049,(R Z7714 u108 108),Z2049,Z2049⟩,Z3564,Z4722⟩⟩,⟨⟨⟨Z247,Z4931,Z247,Z247⟩,⟨(R u71 Z1172 71),(R Z5830 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2700,Z3863⟩,⟨⟨Z496,Z5202,Z496,Z496⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z6867 u52 52),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,Z2924,Z4234⟩,⟨⟨Z761,(R Z5354 u107 107),Z761,Z761⟩,⟨Z1833,(R (R Z7484 u52 52) u108 108),Z1833,Z1833⟩,Z3375,Z4498⟩,⟨⟨(R u84 Z998 84),Z5592,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z2213 u41 41),(R (R Z7755 u28 28) u108 108),(R Z2213 u41 41),(R Z2213 u41 41)⟩,Z3633,Z4769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4804 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1019 84),Z5644,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R Z7801 u52 52) u98 98),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,Z3725⟩,⟨⟨(R u71 Z322 71),Z4961,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1232,Z6757,Z1232,Z1232⟩,(R (R Z2770 u113 113) u125 125),Z3988⟩,⟨⟨(R u74 Z573 74),(R Z5249 u107 107),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7188,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u57 Z3034 57),Z4299⟩,⟨⟨(R u1 Z817 1),Z5405,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u110 110),(R (R Z7589 u28 28) u98 98),(R (R u102 (R Z1971 u98 98) 102) u110 110),(R (R u102 (R Z1971 u98 98) 102) u110 110)⟩,Z3446,(R Z4628 u109 109)⟩⟩,⟨⟨⟨Z88,Z4846,Z88,Z88⟩,⟨Z1079,Z5694,Z1079,Z1079⟩,⟨Z2570,(R (R Z7844 u52 52) u108 108),Z2570,Z2570⟩,Z3780⟩,⟨⟨(R u7 Z340 7),Z4999,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1358,Z6803,Z1358,Z1358⟩,Z2829,Z4055⟩,⟨⟨(R (R Z673 u10 10) u30 30),(R Z5289 u109 109),(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨Z1728,(R Z7256 u28 28),Z1728,Z1728⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4355⟩,⟨⟨(R u84 Z892 84),(R Z5446 u109 109),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u71 Z2007 71),(R Z7630 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3519,Z4687⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4892,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u7 Z1139 7),(R Z5805 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2660 u113 113) u123 123),Z3829⟩,⟨⟨(R u1 Z398 1),Z5045,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1428 84),(R Z6848 u98 98),(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2874,Z4193⟩,⟨⟨(R u71 Z736 71),Z5322,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1815 u97 97) u107 107),(R Z7413 u28 28),(R (R Z1815 u97 97) u107 107),(R (R Z1815 u97 97) u107 107)⟩,Z3335,Z4451⟩,⟨⟨(R Z938 u20 20),Z5494,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2055 u48 48),(R (R Z7728 u52 52) u108 108),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3572,Z4735⟩⟩,⟨⟨⟨(R Z271 u38 38),Z4935,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1191,Z5853,Z1191,Z1191⟩,(R u84 Z2705 84),Z3875⟩,⟨⟨Z503,Z5206,Z503,Z503⟩,⟨Z1559,(R Z6878 u108 108),Z1559,Z1559⟩,Z2928,Z4246⟩,⟨⟨Z772,Z5359,Z772,Z772⟩,⟨Z1851,(R (R Z7529 u28 28) u52 52),Z1851,Z1851⟩,Z3382,Z4504⟩,⟨⟨(R u84 Z1003 84),(R (R Z5617 u107 107) u109 109),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z2262,(R (R Z7763 u28 28) u108 108),Z2262,Z2262⟩,Z3645,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4809,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1049 u29 29),Z5650,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u112 Z2500 112),(R (R Z7810 u52 52) u98 98),(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3735⟩,⟨⟨(R u71 Z328 71),Z4979,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1250 57),Z6779,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u126 (R u102 Z2806 102) 126),Z4002⟩,⟨⟨(R u74 Z584 74),Z5254,(R u74 Z584 74),(R u74 Z584 74)⟩,⟨Z1649,Z7201,Z1649,Z1649⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4304⟩,⟨⟨(R u65 Z849 65),Z5412,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u110 110),(R (R Z7593 u28 28) u108 108),(R (R u102 (R Z1976 u98 98) 102) u110 110),(R (R u102 (R Z1976 u98 98) 102) u110 110)⟩,Z3471,(R Z4639 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4871 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5699,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R (R Z2608 u113 113) u122 122),Z3789⟩,⟨⟨(R u7 Z344 7),(R Z5024 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1364 u28 28),Z6811,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u63 Z2834 63),(R Z4087 u107 107)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5300,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1767,Z7273,Z1767,Z1767⟩,(R u126 (R u112 Z3302 112) 126),Z4422⟩,⟨⟨(R u84 Z901 84),Z5451,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u71 Z2016 71),(R (R Z7663 u98 98) u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3530,Z4699⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4898,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5811 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2665 u113 113) u123 123),Z3835⟩,⟨⟨(R u106 (R u74 Z481 74) 106),Z5051,(R u106 (R u74 Z481 74) 106),(R u106 (R u74 Z481 74) 106)⟩,⟨(R u84 Z1434 84),(R Z6857 u98 98),(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2888,Z4206⟩,⟨⟨(R u71 Z745 71),Z5340,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1819,(R (R Z7449 u28 28) u108 108),Z1819,Z1819⟩,Z3351,Z4462⟩,⟨⟨(R u84 Z944 84),Z5499,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u112 (R u102 Z2071 102) 112),(R (R Z7741 u28 28) u98 98),(R u112 (R u102 Z2071 102) 112),(R u112 (R u102 Z2071 102) 112)⟩,Z3611,(R Z4742 u107 107)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z4943 u107 107),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1202,Z5858,Z1202,Z1202⟩,(R u84 Z2711 84),Z3883⟩,⟨⟨(R (R Z541 u73 73) u107 107),(R Z5214 u109 109),(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,⟨(R u63 Z1571 63),(R Z6907 u28 28),(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R u57 Z2941 57),Z4263⟩,⟨⟨(R Z783 u48 48),(R Z5384 u107 107),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R (R Z1866 u98 98) u108 108),Z7547,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,Z3388,(R (R Z4589 u107 107) u109 109)⟩,⟨⟨(R u84 Z1007 84),(R Z5622 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u46 Z2304 46),(R Z7769 u98 98),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3656,Z4782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4791 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1012 84),(R Z5629 u109 109),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2401,(R Z7787 u108 108),Z2401,Z2401⟩,Z3690⟩,⟨⟨(R u7 Z304 7),Z4949,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1213 84),(R Z6723 u98 98),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R Z2741 u54 54) u61 61),(R Z3939 u107 107)⟩,⟨⟨Z553,Z5220,Z553,Z553⟩,⟨(R u93 Z1582 93),(R Z6996 u28 28),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u57 Z3021 57),(R Z4279 u107 107)⟩,⟨⟨Z798,(R Z5391 u109 109),Z798,Z798⟩,⟨(R Z1893 u38 38),(R Z7561 u108 108),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3428,(R Z4607 u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4832,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1060 93),(R Z5677 u107 107),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u112 (R (R Z2506 u108 108) u110 110) 112),(R Z7823 u108 108),(R u112 (R (R Z2506 u108 108) u110 110) 112),(R u112 (R (R Z2506 u108 108) u110 110) 112)⟩,Z3752⟩,⟨⟨(R u71 Z333 71),Z4987,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R Z6791 u52 52),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,(R u126 (R u102 Z2815 102) 126),Z4027⟩,⟨⟨Z621,(R Z5280 u107 107),Z621,Z621⟩,⟨(R Z1656 u94 94),(R Z7248 u28 28),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R (R (R Z3120 u108 108) u122 122) u123 123),Z4323⟩,⟨⟨Z882,(R Z5435 u109 109),Z882,Z882⟩,⟨(R u7 Z1987 7),(R (R Z7608 u98 98) u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3498,Z4675⟩⟩,⟨⟨⟨Z141,(R Z4878 u109 109),Z141,Z141⟩,⟨(R Z1124 u94 94),(R (R Z5790 u107 107) u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2629,Z3808⟩,⟨⟨(R u71 Z365 71),(R Z5031 u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1389 u89 89) u123 123),(R (R Z6840 u28 28) u98 98),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,(R u63 Z2840 63),Z4103⟩,⟨⟨(R u7 Z716 7),Z5308,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1782,(R Z7287 u108 108),Z1782,Z1782⟩,Z3318,(R Z4438 u109 109)⟩,⟨⟨(R u84 Z906 84),(R Z5477 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u71 Z2023 71),(R Z7705 u98 98),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3550,Z4715⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4925,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5825 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2697,Z3860⟩,⟨⟨(R u106 (R u74 Z486 74) 106),Z5196,(R u106 (R u74 Z486 74) 106),(R u106 (R u74 Z486 74) 106)⟩,⟨Z1443,Z6864,Z1443,Z1443⟩,Z2916,(R Z4224 u109 109)⟩,⟨⟨Z754,Z5348,Z754,Z754⟩,⟨Z1827,(R Z7470 u108 108),Z1827,Z1827⟩,Z3359,Z4491⟩,⟨⟨Z958,Z5506,Z958,Z958⟩,⟨Z2207,(R (R Z7750 u28 28) u108 108),Z2207,Z2207⟩,Z3617,Z4748⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4796,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1016 84),Z5640,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u63 Z2418 63),(R Z7798 u98 98),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3718⟩,⟨⟨(R u71 Z319 71),(R Z4957 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1223,Z6753,Z1223,Z1223⟩,Z2761,Z3983⟩,⟨⟨(R (R Z570 u10 10) u28 28),Z5242,(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨Z1606,(R Z7018 u108 108),Z1606,Z1606⟩,(R u63 (R u57 Z3031 57) 63),Z4295⟩,⟨⟨Z805,(R Z5395 u109 109),Z805,Z805⟩,⟨(R u102 Z1953 102),(R Z7578 u28 28),(R u102 Z1953 102),(R u102 Z1953 102)⟩,Z3441,(R Z4615 u107 107)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4843,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1072,(R Z5684 u109 109),Z1072,Z1072⟩,⟨(R u57 Z2516 57),(R Z7829 u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3775⟩,⟨⟨(R u7 Z337 7),(R Z4994 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1336 u89 89) u94 94) u122 122),(R Z6798 u98 98),(R (R (R Z1336 u89 89) u94 94) u122 122),(R (R (R Z1336 u89 89) u94 94) u122 122)⟩,Z2826,Z4039⟩,⟨⟨Z652,(R Z5286 u109 109),Z652,Z652⟩,⟨(R u1 Z1672 1),(R (R Z7253 u28 28) u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),Z4347⟩,⟨⟨(R Z887 u20 20),Z5440,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1995 7),(R Z7623 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3505,Z4683⟩⟩,⟨⟨⟨Z163,Z4889,Z163,Z163⟩,⟨(R u7 Z1132 7),(R (R Z5794 u107 107) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2635 u52 52),Z3826⟩,⟨⟨(R u71 Z369 71),Z5042,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1422 84),(R (R Z6844 u28 28) u108 108),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2864,Z4115⟩,⟨⟨(R u7 Z723 7),(R Z5318 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1791,(R Z7322 u28 28),Z1791,Z1791⟩,Z3326,Z4447⟩,⟨⟨Z915,(R Z5484 u109 109),Z915,Z915⟩,⟨(R (R Z2052 u38 38) u48 48),Z7715,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,Z3566,Z4723⟩⟩,⟨⟨⟨Z268,Z4932,Z268,Z268⟩,⟨(R u71 Z1175 71),(R Z5832 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u84 Z2701 84),Z3864⟩,⟨⟨Z497,Z5203,Z497,Z497⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z6870 u108 108),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,Z2925,Z4235⟩,⟨⟨Z764,(R Z5355 u109 109),Z764,Z764⟩,⟨Z1836,(R Z7485 u108 108),Z1836,Z1836⟩,Z3376,Z4501⟩,⟨⟨(R u84 Z1000 84),Z5594,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2250,(R (R Z7757 u28 28) u52 52),Z2250,Z2250⟩,Z3635,Z4772⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4805 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1021 84),Z5645,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u112 Z2488 112),(R Z7802 u98 98),(R u112 Z2488 112),(R u112 Z2488 112)⟩,Z3729⟩,⟨⟨(R u71 Z324 71),Z4962,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1239 57),(R Z6760 u108 108),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2771 u113 113) u125 125),Z3991⟩,⟨⟨(R u74 Z574 74),(R Z5250 u109 109),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7192 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z3071,Z4300⟩,⟨⟨(R u1 Z823 1),Z5408,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u110 110),(R Z7590 u28 28),(R (R u102 (R Z1972 u98 98) 102) u110 110),(R (R u102 (R Z1972 u98 98) 102) u110 110)⟩,Z3452,(R Z4631 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4847,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,Z5695,Z1088,Z1088⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z7849 u52 52) u108 108),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3783⟩,⟨⟨(R u7 Z341 7),Z5000,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1361,Z6805,Z1361,Z1361⟩,(R u63 Z2830 63),Z4057⟩,⟨⟨(R u74 Z679 74),(R Z5290 u109 109),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R (R Z1734 u38 38) u42 42),Z7258,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4359⟩,⟨⟨(R u84 Z894 84),Z5448,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u71 Z2010 71),(R Z7632 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3524,Z4688⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4894,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u7 Z1141 7),(R Z5807 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2661 u113 113) u123 123),Z3830⟩,⟨⟨(R u1 Z401 1),Z5047,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1429 84),Z6849,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R Z2875 u127 127),Z4194⟩,⟨⟨(R u71 Z739 71),Z5323,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1816 u107 107),(R Z7419 u108 108),(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z3337,Z4455⟩,⟨⟨(R Z940 u20 20),Z5495,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u112 (R u102 Z2058 102) 112),(R Z7732 u52 52),(R u112 (R u102 Z2058 102) 112),(R u112 (R u102 Z2058 102) 112)⟩,Z3574,Z4736⟩⟩,⟨⟨⟨Z284,Z4937,Z284,Z284⟩,⟨Z1196,Z5854,Z1196,Z1196⟩,(R u84 Z2707 84),Z3880⟩,⟨⟨Z514,Z5209,Z514,Z514⟩,⟨(R u63 Z1560 63),(R (R Z6879 u52 52) u108 108),(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2929,Z4247⟩,⟨⟨Z775,Z5360,Z775,Z775⟩,⟨Z1854,(R Z7530 u28 28),Z1854,Z1854⟩,Z3384,Z4505⟩,⟨⟨(R u84 Z1004 84),(R Z5619 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z2264 u42 42) u48 48),(R (R (R Z7764 u28 28) u52 52) u108 108),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3647,Z4779⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4810,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1051 93),(R (R Z5672 u107 107) u109 109),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u112 (R (R Z2501 u108 108) u110 110) 112),(R (R Z7812 u98 98) u108 108),(R u112 (R (R Z2501 u108 108) u110 110) 112),(R u112 (R (R Z2501 u108 108) u110 110) 112)⟩,Z3738⟩,⟨⟨(R u71 Z329 71),(R Z4982 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1251 57),(R Z6783 u28 28),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u126 Z2807 126),Z4003⟩,⟨⟨(R u74 Z586 74),Z5255,(R u74 Z586 74),(R u74 Z586 74)⟩,⟨Z1651,(R Z7211 u108 108),Z1651,Z1651⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4306⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z5413,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1977,(R Z7594 u28 28),Z1977,Z1977⟩,Z3472,(R Z4640 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4872 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5700,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R (R (R Z2611 u98 98) u113 113) u122 122),Z3801⟩,⟨⟨(R u71 Z361 71),(R Z5025 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1366 u28 28),(R Z6814 u108 108),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u63 Z2836 63),(R Z4088 u107 107)⟩,⟨⟨(R u7 Z707 7),Z5301,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1768,(R Z7274 u108 108),Z1768,Z1768⟩,(R u126 Z3303 126),Z4423⟩,⟨⟨(R u84 Z902 84),Z5452,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u71 Z2018 71),(R Z7669 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3531,Z4702⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4899,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5812 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2693,Z3837⟩,⟨⟨(R u106 (R u74 Z482 74) 106),Z5052,(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨(R u84 Z1435 84),(R Z6858 u98 98),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4207⟩,⟨⟨(R u71 Z746 71),(R Z5343 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1820,(R (R Z7451 u28 28) u52 52),Z1820,Z1820⟩,Z3352,Z4463⟩,⟨⟨(R u84 Z945 84),Z5500,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u112 Z2073 112),(R (R (R Z7744 u28 28) u98 98) u108 108),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3613,(R Z4743 u109 109)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z4944 u109 109),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1203 u20 20),Z5860,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u84 Z2712 84),Z3884⟩,⟨⟨(R (R Z543 u73 73) u107 107),Z5216,(R (R Z543 u73 73) u107 107),(R (R Z543 u73 73) u107 107)⟩,⟨(R u63 Z1572 63),(R Z6936 u28 28),(R u63 Z1572 63),(R u63 Z1572 63)⟩,(R u57 Z2946 57),Z4265⟩,⟨⟨(R Z784 u48 48),(R Z5385 u107 107),(R Z784 u48 48),(R Z784 u48 48)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z7548 u108 108),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,Z3390,(R (R Z4591 u107 107) u109 109)⟩,⟨⟨(R u84 Z1008 84),(R Z5623 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2310,(R (R Z7772 u98 98) u108 108),Z2310,Z2310⟩,Z3661,Z4784⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22554 ok22554)
