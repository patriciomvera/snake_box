import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s33502 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008922873824018516) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 7896161338824648720460) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15101206735) (lf 134704133898320) (lf 15101206735) (lf 15101206735)) (lf 132507192090855)) (node (node (lf 86321394720901) (lf 8486511163792654336024) (lf 86321394720901) (lf 86321394720901)) (node (lf 7449468967) (lf 134700912934920) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348821) (lf 972874286870757402) (lf 53332287348821) (lf 53332287348821)) (lf 1117028512710705334)) (node (node (lf 100615582834835) (lf 7896161319033439420456) (lf 100615582834835) (lf 100615582834835)) (node (lf 13624729795) (lf 1130517865746268182) (lf 13624729795) (lf 13624729795)) (node (lf 6510338135) (lf 8191327255104513048646) (lf 6510338135) (lf 6510338135)) (lf 3178789)) (node (node (lf 10805829787) (lf 981896881033134156) (lf 10805829787) (lf 10805829787)) (node (lf 120410416439491) (lf 134701315325990) (lf 120410416439491) (lf 120410416439491)) (lf 1099004218327990436) (lf 3441003))) (node (node (node (lf 1597587) (lf 1053968763756265483) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 8486511196778003169364) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107603027) (lf 8191029983444245594120) (lf 6107603027) (lf 6107603027)) (lf 202317723713616)) (node (node (lf 385041) (lf 126455381196902) (lf 385041) (lf 385041)) (node (lf 132503030833297) (lf 1130522262853320712) (lf 132503030833297) (lf 132503030833297)) (node (lf 136904298930391) (lf 130852622024808) (lf 136904298930391) (lf 136904298930391)) (lf 2105589)) (node (node (lf 48929945346069) (lf 9150666016837537234984) (lf 48929945346069) (lf 48929945346069)) (node (lf 13758931077) (lf 134700510019610) (lf 13758931077) (lf 13758931077)) (lf 1843297) (lf 3342663)) (node (node (lf 123705863938193) (lf 1026938374865059926) (lf 123705863938193) (lf 123705863938193)) (node (lf 114912724082885) (lf 134703463399494) (lf 114912724082885) (lf 114912724082885)) (lf 131407143297191) (lf 3473785))) (node (node (node (lf 11074117765) (lf 819754098428919832) (lf 11074117765) (lf 11074117765)) (node (lf 92919873962120) (lf 8855464093750886432854) (lf 92919873962120) (lf 92919873962120)) (node (lf 1098999269854716114) (lf 891789699013197836) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 974931)) (node (node (lf 1187857) (lf 128655343976554) (lf 1187857) (lf 1187857)) (node (lf 104465886920854) (lf 134701986709516) (lf 104465886920854) (lf 104465886920854)) (node (lf 52232909840411) (lf 8191291208715307974694) (lf 52232909840411) (lf 52232909840411)) (lf 3195139)) (node (node (lf 972865490711134344) (lf 1117004869317623884) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 14430101703) (lf 138002669240400) (lf 14430101703) (lf 14430101703)) (lf 141302345441441) (lf 3490133)) (node (node (lf 15235113123) (lf 1035953270701211748) (lf 15235113123) (lf 15235113123)) (node (lf 8707854109071898083468) (lf 138001998397510) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 66528037642281) (lf 963853892201398296))) (node (node (node (lf 9740061028098481635332) (lf 8486322012608304431128) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1053937981860438178) (lf 9150621011627589025888) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 122610110881943) (lf 104464343285782) (lf 122610110881943) (lf 122610110881943)) (lf 2007221)) (node (node (lf 1543675923) (lf 954862088324022312) (lf 1543675923) (lf 1543675923)) (node (lf 137451504222362) (lf 134701583253524) (lf 137451504222362) (lf 137451504222362)) (node (lf 9224362949183415074970) (lf 999913478297469008) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162383)) (node (node (lf 837756402579759250) (lf 981884786405228598) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 972891882010476680) (lf 1103492970386636836) (lf 972891882010476680) (lf 972891882010476680)) (lf 15772475619) (lf 3440993)) (node (node (lf 125905424130181) (lf 8634103147273783115830) (lf 125905424130181) (lf 125905424130181)) (node (lf 13893198023) (lf 1130517868967493702) (lf 13893198023) (lf 13893198023)) (lf 16175177963) (lf 126455380754443)))) (node (node (node (node (lf 286739) (lf 1117009264881107028) (lf 286739) (lf 286739)) (node (lf 127005338443943) (lf 8265105227498765598796) (lf 127005338443943) (lf 127005338443943)) (node (lf 16174948557) (lf 138003205652568) (lf 16174948557) (lf 16174948557)) (lf 132507192058031)) (node (node (lf 112711552868493) (lf 8855464059666025971736) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040468655) (lf 1103475376321282056) (lf 16040468655) (lf 16040468655)) (node (lf 53332287348761) (lf 999890387479543846) (lf 53332287348761) (lf 53332287348761)) (lf 1693419988264484952)) (node (node (lf 118209782161559) (lf 8855392010868080934952) (lf 118209782161559) (lf 118209782161559)) (node (lf 15235375299) (lf 137999447965722) (lf 15235375299) (lf 15235375299)) (node (lf 123710025195735) (lf 936859780147445834) (lf 123710025195735) (lf 123710025195735)) (lf 3211559)) (node (node (lf 10671579287) (lf 1080976072835465292) (lf 10671579287) (lf 10671579287)) (node (lf 1053955576194228418) (lf 138001461362730) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 61029942616135) (lf 3309935))) (node (node (node (lf 1409359877) (lf 98966516727832) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 8855464092651374805076) (lf 57727112241161) (lf 57727112241161)) (node (lf 14295916739) (lf 8781388844198808289288) (lf 14295916739) (lf 14295916739)) (lf 141303419363537)) (node (node (lf 81605370723245044590002182) (lf 112162266906700) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8855234388183685070992) (lf 137997836943368) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 136903762043033) (lf 8191264186018032074788) (lf 136903762043033) (lf 136903762043033)) (lf 2007261)) (node (node (lf 1677893641) (lf 116560313548884) (lf 1677893641) (lf 1677893641)) (node (lf 125908377247941) (lf 134701315784742) (lf 125908377247941) (lf 125908377247941)) (lf 193520556818512) (lf 3375437)) (node (node (lf 1008894837821505680) (lf 1117010367412633686) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 130305886871749) (lf 134704134488144) (lf 130305886871749) (lf 130305886871749)) (lf 1108012517094375590) (lf 3416479))) (node (node (node (lf 73735) (lf 963869286505037848) (lf 73735) (lf 73735)) (node (lf 1342097980609806346) (lf 9150666042126304673878) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1761367) (lf 972859988789870612) (lf 1761367) (lf 1761367)) (lf 2007267)) (node (node (lf 9731940489) (lf 1053959971018719318) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974220062870) (lf 1103489670241091596) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1558295504352788506) (lf 1071947978162110502) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3318163)) (node (node (lf 1270064574955216906) (lf 1117009267364134996) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 8486466157489704943750) (lf 138003608764510) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9445746397716005191840) (lf 3490135)) (node (node (lf 10773348921001831055364) (lf 1053968768722354278) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6376005711) (lf 138003609010270) (lf 6376005711) (lf 6376005711)) (lf 1630363545429098570) (lf 12080873607))) (node (node (node (lf 10268844169) (lf 8265096191712208519192) (lf 10268844169) (lf 10268844169)) (node (lf 97318390292645) (lf 8855473108646722584676) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609976631495) (lf 936845489583292438) (lf 122609976631495) (lf 122609976631495)) (lf 8121147479)) (node (node (lf 14161207443) (lf 1026919682362081320) (lf 14161207443) (lf 14161207443)) (node (lf 105015844192414) (lf 16845176852) (lf 105015844192414) (lf 105015844192414)) (node (lf 14832853197) (lf 122057602695262) (lf 14832853197) (lf 14832853197)) (lf 3293455)) (node (node (lf 981886983952621714) (lf 1053942380443287606) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 118761216049288) (lf 134701181108260) (lf 118761216049288) (lf 118761216049288)) (lf 15772442787) (lf 3375461)) (node (node (lf 125906229436549) (lf 1035940076964331596) (lf 125906229436549) (lf 125906229436549)) (node (lf 16040714439) (lf 138001997692998) (lf 16040714439) (lf 16040714439)) (lf 16175177957) (lf 123157383012448)))) (node (node (node (node (lf 1106053) (lf 1035945568885194763) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 9150611993433217990732) (lf 127005875364007) (lf 127005875364007)) (node (lf 132505178579089) (lf 1103512765488545886) (lf 132505178579089) (lf 132505178579089)) (lf 1080995317913796782)) (node (node (lf 112711552966797) (lf 819747501627588648) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226791) (lf 138001461084168) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865689) (lf 936856485370658884) (lf 66526426865689) (lf 66526426865689)) (lf 136905708437720)) (node (node (lf 118209782210711) (lf 8634058103580927934504) (lf 118209782210711) (lf 118209782210711)) (node (lf 13758931139) (lf 138000521707546) (lf 13758931139) (lf 13758931139)) (node (lf 123710025162911) (lf 1071967769371410506) (lf 123710025162911) (lf 123710025162911)) (lf 3162411)) (node (node (lf 14966579351) (lf 1008922876843917396) (lf 14966579351) (lf 14966579351)) (node (lf 1679437) (lf 1130517867088445482) (lf 1679437) (lf 1679437)) (lf 108203214782563847118798918) (lf 3457393))) (node (node (node (lf 2483134469) (lf 1116978479696379928) (lf 2483134469) (lf 2483134469)) (node (lf 7046766601) (lf 9150666041026793046100) (lf 7046766601) (lf 7046766601)) (node (lf 14430134419) (lf 96766150901768) (lf 14430134419) (lf 14430134419)) (lf 141303419117745)) (node (node (lf 1695889) (lf 123157383184480) (lf 1695889) (lf 1695889)) (node (lf 16376045732) (lf 1130488178260787212) (lf 16376045732) (lf 16376045732)) (node (lf 14564368537) (lf 891817190964641830) (lf 14564368537) (lf 14564368537)) (lf 25636552814)) (node (node (lf 88520954929289) (lf 125356406571108) (lf 88520954929289) (lf 88520954929289)) (node (lf 8412670172895966150788) (lf 16845766816) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 123710025212065) (lf 3490125)) (node (node (lf 2617548835) (lf 1053962171652587610) (lf 2617548835) (lf 2617548835)) (node (lf 114912724033677) (lf 138003608895582) (lf 114912724033677) (lf 114912724033677)) (lf 66527500755045) (lf 3441023))) (node (node (node (lf 1122439) (lf 1035926880543096856) (lf 1122439) (lf 1122439)) (node (lf 129204361732267) (lf 8855473103149164445786) (lf 129204361732267) (lf 129204361732267)) (node (lf 52232641372183) (lf 114359947362324) (lf 52232641372183) (lf 52232641372183)) (lf 2023635)) (node (node (lf 10805715081) (lf 1080989265364385892) (lf 10805715081) (lf 10805715081)) (node (lf 335897) (lf 1103496267310956556) (lf 335897) (lf 335897)) (node (lf 121510733373595) (lf 130854635831406) (lf 121510733373595) (lf 121510733373595)) (lf 3211529)) (node (node (lf 120407194837147) (lf 1035951071141085280) (lf 120407194837147) (lf 120407194837147)) (node (lf 14564335815) (lf 138004682506350) (lf 14564335815) (lf 14564335815)) (lf 1859683) (lf 3440987)) (node (node (lf 99517413499043) (lf 1117021362528911466) (lf 99517413499043) (lf 99517413499043)) (node (lf 7449731147) (lf 138004682752110) (lf 7449731147) (lf 7449731147)) (lf 130307900137643) (lf 819747500218302504))) (node (node (node (lf 106507) (lf 9150539907251877609496) (lf 106507) (lf 106507)) (node (lf 792728653582860428) (lf 9150666050922397696102) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 135804116066455) (lf 936853186164686870) (lf 135804116066455) (lf 135804116066455)) (lf 7986798679)) (node (node (lf 1237015) (lf 1116991674909655080) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 1103472078725873686) (lf 1597507) (lf 1597507)) (node (lf 15101304989) (lf 1071965575716913222) (lf 15101304989) (lf 15101304989)) (lf 3211543)) (node (node (lf 120957017759898) (lf 123157786034272) (lf 120957017759898) (lf 120957017759898)) (node (lf 99740291179273090748661770) (lf 134702926446630) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1603338648727339076) (lf 3506533)) (node (node (lf 8412526037914533249156) (lf 1008926175781453914) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 62128917192781) (lf 1103503968053215306) (lf 62128917192781) (lf 62128917192781)) (lf 15906676909) (lf 131953476034672)))) (node (node (node (node (lf 1204359) (lf 1035951068658057312) (lf 1204359) (lf 1204359)) (node (lf 8486322024707362447494) (lf 8855401042256591503444) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 132506252353681) (lf 87970057191432) (lf 132506252353681) (lf 132506252353681)) (lf 1974385)) (node (node (lf 918828892453732493) (lf 1080956280015552552) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 132503030849709) (lf 1103492968507588616) (lf 132503030849709) (lf 132503030849709)) (node (lf 14564384981) (lf 111061412675658) (lf 14564384981) (lf 14564384981)) (lf 2056379)) (node (node (lf 7896026205551422750854) (lf 8855464068462118993960) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125907840311491) (lf 1130514567479771162) (lf 125907840311491) (lf 125907840311491)) (node (lf 1008928926708973726) (lf 999917871512141912) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3211591)) (node (node (lf 123705863954589) (lf 1080980470881976404) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535388872717) (lf 1130534359763107882) (lf 44535388872717) (lf 44535388872717)) (lf 131407143526567) (lf 3375481))) (node (node (node (lf 4630814725) (lf 8855193843688383250456) (lf 4630814725) (lf 4630814725)) (node (lf 97318121808009) (lf 8412724221582542372950) (lf 97318121808009) (lf 97318121808009)) (node (lf 48933972254741) (lf 8781623031379431981064) (lf 48933972254741) (lf 48933972254741)) (lf 9445818464107209818288)) (node (node (lf 1433759) (lf 131953476206704) (lf 1433759) (lf 1433759)) (node (lf 105015642742935) (lf 1130493675819008012) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930329) (lf 7453376409769309945894) (lf 136904298930329) (lf 136904298930329)) (lf 17249018081)) (node (node (lf 87971199107208) (lf 136351522848888) (lf 87971199107208) (lf 87971199107208)) (node (lf 12027736550504854511622) (lf 138001998151750) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 141302345490593) (lf 3375445)) (node (node (lf 11476967587) (lf 1035951071677956192) (lf 11476967587) (lf 11476967587)) (node (lf 8117504253868195217548) (lf 138004682637422) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 66527500754985) (lf 94568201642008))) (node (node (node (lf 1122313) (lf 7822239225953552613400) (lf 1122313) (lf 1122313)) (node (lf 102816082649251) (lf 8486529217773582450784) (lf 102816082649251) (lf 102816082649251)) (node (lf 103367511432038939215052822) (lf 108858631045140) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1126035163149254866)) (node (node (lf 14027071633) (lf 98967590600744) (lf 14027071633) (lf 14027071633)) (node (lf 105015911211163) (lf 134699570495500) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410684874907) (lf 936859784979284042) (lf 120410684874907) (lf 120410684874907)) (lf 3178765)) (node (node (lf 102815008776339) (lf 1117024660526923888) (lf 102815008776339) (lf 102815008776339)) (node (lf 14027366537) (lf 134702926430244) (lf 14027366537) (lf 14027366537)) (lf 15504023779) (lf 3318163)) (node (node (lf 95119098552453) (lf 8634040096878999814198) (lf 95119098552453) (lf 95119098552453)) (node (lf 14027448523) (lf 1103503967650562116) (lf 14027448523) (lf 14027448523)) (lf 9224444023324234498250) (lf 1035920280117379083))) (node (node (node (lf 1155085) (lf 9150548914451132366872) (lf 1155085) (lf 1155085)) (node (lf 1062946280693858444) (lf 1103464381204840456) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9076770979996205891734) (lf 936831192845123606) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16712130743)) (node (node (lf 84023517546404981246148614) (lf 1053944578661236776) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 13356277955) (lf 1130511268676403222) (lf 13356277955) (lf 13356277955)) (node (lf 8265136760400524181660) (lf 909835983359918150) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3326231)) (node (node (lf 1302559) (lf 131953879056496) (lf 1302559) (lf 1302559)) (node (lf 129206509478091) (lf 1130512369261789222) (lf 129206509478091) (lf 129206509478091)) (lf 125909316706469) (lf 3178857)) (node (node (lf 88858040197222780681601030) (lf 1053968769125007462) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12396716473473078771728) (lf 1103500669920936016) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 7584211051) (lf 1035927978913873974))))) (node (node (node (node (node (lf 286725) (lf 1026937272333533268) (lf 286725) (lf 286725)) (node (lf 100616656707747) (lf 8265096220299510841420) (lf 100616656707747) (lf 100616656707747)) (node (lf 16174948559) (lf 138002668781648) (lf 16174948559) (lf 16174948559)) (lf 132507192090831)) (node (node (lf 112709673787525) (lf 8855446045267516456984) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702699) (lf 137999447818248) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882133) (lf 891797395594592282) (lf 66526426882133) (lf 66526426882133)) (lf 2039929)) (node (node (lf 118207768879251) (lf 8265096200508301541416) (lf 118207768879251) (lf 118207768879251)) (node (lf 14161600707) (lf 1130525562327777302) (lf 14161600707) (lf 14161600707)) (node (lf 53332690001951) (lf 972886378143219782) (lf 53332690001951) (lf 53332690001951)) (lf 3195173)) (node (node (lf 10805829783) (lf 1008918478797406284) (lf 10805829783) (lf 10805829783)) (node (lf 129207314800843) (lf 1103512761730449446) (lf 129207314800843) (lf 129207314800843)) (lf 9003074083391570215076) (lf 3457387))) (node (node (node (lf 1597603) (lf 1080990361923141643) (lf 1597603) (lf 1597603)) (node (lf 57727112241189) (lf 8855446078252865290324) (lf 57727112241189) (lf 57727112241189)) (node (lf 6107619411) (lf 104464343171080) (lf 6107619411) (lf 6107619411)) (lf 202317723664464)) (node (node (lf 647185) (lf 136350985846904) (lf 647185) (lf 647185)) (node (lf 132503030800529) (lf 1103503963624030216) (lf 132503030800529) (lf 132503030800529)) (node (lf 123709622509721) (lf 792724804888477732) (lf 123709622509721) (lf 123709622509721)) (lf 2105581)) (node (node (lf 1677910025) (lf 100067639132214) (lf 1677910025) (lf 1677910025)) (node (lf 15369674949) (lf 1130534358689366042) (lf 15369674949) (lf 15369674949)) (lf 53332690018385) (lf 3195211)) (node (node (lf 123705863905425) (lf 1035945574119817302) (lf 123705863905425) (lf 123705863905425)) (node (lf 121510062301387) (lf 138001998282822) (lf 121510062301387) (lf 121510062301387)) (lf 1108016365720846534) (lf 3506553))) (node (node (node (lf 13221601413) (lf 102266662223896) (lf 13221601413) (lf 13221601413)) (node (lf 96768366002312) (lf 9150611998930776129622) (lf 96768366002312) (lf 96768366002312)) (node (lf 1098997070630109380) (lf 8191327223218675843084) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 811091)) (node (node (lf 1140957193) (lf 1035940074951065676) (lf 1140957193) (lf 1140957193)) (node (lf 135252682399910) (lf 138000521592844) (lf 135252682399910) (lf 135252682399910)) (node (lf 1558297154224275530) (lf 8191327237512327004198) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3219847)) (node (node (lf 118757994471560) (lf 963886880033259604) (lf 118757994471560) (lf 118757994471560)) (node (lf 15503843527) (lf 134704671227992) (lf 15503843527) (lf 15503843527)) (lf 141302345375905) (lf 3359063)) (node (node (lf 1017906985415508131) (lf 1053967669210726500) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 1695823) (lf 138002266832970) (lf 1695823) (lf 1695823)) (lf 13282160193960349040680) (lf 1008889888475185176))) (node (node (node (lf 9740061028098951421958) (lf 8633895965198249279512) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1053944579064430763) (lf 8855491120846208843872) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 135804250415303) (lf 936836693490270230) (lf 135804250415303) (lf 135804250415303)) (lf 2023543)) (node (node (lf 1812111379) (lf 963869287578779688) (lf 1812111379) (lf 1812111379)) (node (lf 105015911309487) (lf 16845881364) (lf 105015911309487) (lf 105015911309487)) (node (lf 9224371956382669815962) (lf 999917876343980120) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211535)) (node (node (lf 981871590655615122) (lf 1008906384169500726) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 114362498449544) (lf 1103496268921569316) (lf 114362498449544) (lf 114362498449544)) (lf 15504007363) (lf 3473761)) (node (node (lf 99517413499013) (lf 8634112154473037873206) (lf 99517413499013) (lf 99517413499013)) (node (lf 14966972619) (lf 1103503967784779846) (lf 14966972619) (lf 14966972619)) (lf 15906726117) (lf 136350985674872)))) (node (node (node (node (lf 548883) (lf 1008923973335646294) (lf 548883) (lf 548883)) (node (lf 127005875314855) (lf 8486466156383682871372) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027432081) (lf 1103512765085892696) (lf 14027432081) (lf 14027432081)) (lf 131407411994831)) (node (node (lf 95118293049477) (lf 9150611964845915668504) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745452199) (lf 134701986676744) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882073) (lf 114361021759568) (lf 66526426882073) (lf 66526426882073)) (lf 1153058410315284696)) (node (node (lf 100615985488019) (lf 9150539916047970631720) (lf 100615985488019) (lf 100615985488019)) (node (lf 8338874188302428700867) (lf 1103472078994309146) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025195727) (lf 8191327257303536304202) (lf 123710025195727) (lf 123710025195727)) (lf 3227943)) (node (node (lf 12819095707) (lf 1117004869854494796) (lf 12819095707) (lf 12819095707)) (node (lf 1053962173398221003) (lf 1130512369530224682) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 61029942616103) (lf 3375473))) (node (node (node (lf 2483101701) (lf 954848893110747160) (lf 2483101701) (lf 2483101701)) (node (lf 2751766537) (lf 9150611997831264501844) (lf 2751766537) (lf 2751766537)) (node (lf 14295916691) (lf 792724803009429512) (lf 14295916691) (lf 14295916691)) (lf 141303419363505)) (node (node (lf 1187975) (lf 116560313417812) (lf 1187975) (lf 1187975)) (node (lf 1080961229026328720) (lf 1103512759717183496) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15101272277) (lf 972867686445547556) (lf 15101272277) (lf 15101272277)) (lf 1941725)) (node (node (lf 48929945329673) (lf 117659825176662) (lf 48929945329673) (lf 48929945329673)) (node (lf 117111747289221) (lf 137999850668070) (lf 117111747289221) (lf 117111747289221)) (lf 1585320401457315920) (lf 3391821)) (node (node (lf 1008894837821472912) (lf 1008926175378800730) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 112713566560397) (lf 138002669371472) (lf 112713566560397) (lf 112713566560397)) (lf 1108016365720617126) (lf 3359103))) (node (node (node (lf 188423) (lf 981883685014552600) (lf 188423) (lf 188423)) (node (lf 10994736874783047434250) (lf 8486511200076538052698) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 52232775721031) (lf 999881586956746772) (lf 52232775721031) (lf 52232775721031)) (lf 2007251)) (node (node (lf 10805715085) (lf 1117010365802020950) (lf 10805715085) (lf 10805715085)) (node (lf 450601) (lf 1103490769752735756) (lf 450601) (lf 450601)) (node (lf 12765570287405265141786) (lf 118760007925848) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3482023)) (node (node (lf 10404368998033136959498) (lf 1117010366875762774) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14027382981) (lf 16442982504) (lf 14027382981) (lf 14027382981)) (lf 9445746397716005126304) (lf 3277145)) (node (node (lf 95119098552483) (lf 1080990366486626406) (lf 95119098552483) (lf 95119098552483)) (node (lf 7449747535) (lf 16443228264) (lf 7449747535) (lf 7449747535)) (lf 1630363545429098538) (lf 117658214260822))) (node (node (node (lf 11342585993) (lf 8412670144302153367576) (lf 11342585993) (lf 11342585993)) (node (lf 97318390292621) (lf 9150621013826612281444) (lf 97318390292621) (lf 97318390292621)) (node (lf 118211661586583) (lf 972874286602321942) (lf 118211661586583) (lf 118211661586583)) (lf 974951)) (node (node (lf 14161240211) (lf 1035926881616838696) (lf 14161240211) (lf 14161240211)) (node (lf 105015844126878) (lf 1130488178931875862) (lf 105015844126878) (lf 105015844126878)) (node (lf 14832853149) (lf 972886383914582086) (lf 14832853149) (lf 14832853149)) (lf 3195157)) (node (node (lf 88521223397517) (lf 1080963978207559734) (lf 88521223397517) (lf 88521223397517)) (node (lf 1663051) (lf 1103512761596231716) (lf 1663051) (lf 1663051)) (lf 8634112179769926238370) (lf 3391845)) (node (node (lf 6641602578041397330052) (lf 1053954475473846348) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16040845519) (lf 1103512763877933126) (lf 16040845519) (lf 16040845519)) (lf 16175177933) (lf 125356406268004)))) (node (node (node (node (lf 1204357) (lf 1117010364392734806) (lf 1204357) (lf 1204357)) (node (lf 6715398561535624495238) (lf 8265105231896812109908) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16175079633) (lf 1130534363252768862) (lf 16175079633) (lf 16175079633)) (lf 1080995317913600174)) (node (node (lf 774704907479523460) (lf 981877088213221416) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16040452263) (lf 1103489669972656136) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769369) (lf 972885282389688388) (lf 66526963769369) (lf 66526963769369)) (lf 140754200461528)) (node (node (lf 6715326495144419672198) (lf 8412724196293774934056) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 14295802051) (lf 138001461231642) (lf 14295802051) (lf 14295802051)) (node (lf 122610245099727) (lf 8191327260602071187536) (lf 122610245099727) (lf 122610245099727)) (lf 3195179)) (node (node (lf 14966841503) (lf 1026937275353432148) (lf 14966841503) (lf 14966841503)) (node (lf 44535388921925) (lf 1103500667370799146) (lf 44535388921925) (lf 44535388921925)) (lf 108203214782563847118798886) (lf 3482023))) (node (node (node (lf 4630618117) (lf 810740302104297496) (lf 4630618117) (lf 4630618117)) (node (lf 97318121824421) (lf 8486484176279750525014) (lf 97318121824421) (lf 97318121824421)) (node (lf 14698569923) (lf 8191246156226359771144) (lf 14698569923) (lf 14698569923)) (lf 1153054011731837136)) (node (node (lf 1302663) (lf 125356406440036) (lf 1302663) (lf 1302663)) (node (lf 1999029) (lf 134700912967692) (lf 1999029) (lf 1999029)) (node (lf 136903762026649) (lf 999903582021730342) (lf 136903762026649) (lf 136903762026649)) (lf 25636552798)) (node (node (lf 119307817394327) (lf 126455918198886) (lf 119307817394327) (lf 119307817394327)) (node (lf 1630279) (lf 16845881504) (lf 1630279) (lf 1630279)) (lf 123710025179345) (lf 3178833)) (node (node (lf 2885984291) (lf 1080983769416859738) (lf 2885984291) (lf 2885984291)) (node (lf 121510062301325) (lf 16443113576) (lf 121510062301325) (lf 121510062301325)) (lf 57731273498665) (lf 3473791))) (node (node (node (lf 1237127) (lf 1053941279052611608) (lf 1237127) (lf 1237127)) (node (lf 102815948431523) (lf 9150621008329054142554) (lf 102815948431523) (lf 102815948431523)) (node (lf 103367511432038939215151174) (lf 122056528871444) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2056419)) (node (node (lf 11879456905) (lf 1117019161895043174) (lf 11879456905) (lf 11879456905)) (node (lf 991273) (lf 1130517865075179532) (lf 991273) (lf 991273)) (node (lf 122610245066955) (lf 936857585956028486) (lf 122610245066955) (lf 122610245066955)) (lf 3227913)) (node (node (lf 102814874558611) (lf 1117015864433901664) (lf 102814874558611) (lf 102814874558611)) (node (lf 14027382921) (lf 1103473179177041956) (lf 14027382921) (lf 14027382921)) (lf 6913040483) (lf 3473755)) (node (node (lf 125905692565667) (lf 1117024661063794800) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989319) (lf 1103490773510832196) (lf 6375989319) (lf 6375989319)) (lf 131407411962059) (lf 954855489039663144))) (node (node (node (lf 221195) (lf 8043744270026546003992) (lf 221195) (lf 221195)) (node (lf 1062946280693907620) (lf 9150666053121420951658) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9076798002144061571270) (lf 972881983183716374) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7986667575)) (node (node (lf 47832447000599) (lf 7527091329569755938856) (lf 47832447000599) (lf 47832447000599)) (node (lf 4765294659) (lf 138000521674774) (lf 4765294659) (lf 4765294659)) (node (lf 14832804045) (lf 999917877283504216) (lf 14832804045) (lf 14832804045)) (lf 3227927)) (node (node (lf 990879889489084556) (lf 125356809289828) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 99740291233317385788735498) (lf 138001461329958) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1603338648727339044) (lf 3359079)) (node (node (lf 8412526040113556504708) (lf 1035947773545726042) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12396644407632502292496) (lf 1130525565817438282) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 15906480301) (lf 136351522545784)))) (node (node (node (node (lf 1335431) (lf 1035951066443415563) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 9150548947436481200212) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8855446076609906966672) (lf 972852292208459784) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 62129856913489)) (node (node (lf 918828892453707908) (lf 1116985077034582056) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 132503030849705) (lf 1130514566271811592) (lf 132503030849705) (lf 132503030849705)) (node (lf 136903762043093) (lf 114359947558992) (lf 136903762043093) (lf 136903762043093)) (lf 2105595)) (node (node (lf 1253401) (lf 9150611973642008690728) (lf 1253401) (lf 1253401)) (node (lf 125908377182403) (lf 1130517866014703642) (lf 125908377182403) (lf 125908377182403)) (node (lf 1008928926708908190) (lf 8781650096957661364312) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3227975)) (node (node (lf 123705863954585) (lf 1117009267901005908) (lf 123705863954585) (lf 123705863954585)) (node (lf 1495239061920104516) (lf 16845881520) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 127008828350631) (lf 3408249))) (node (node (node (lf 9463472261) (lf 98967590469656) (lf 9463472261) (lf 9463472261)) (node (lf 792726454291169416) (lf 8486511197877514797142) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1531272257522516036) (lf 1071931485487693832) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 1153054011731607728)) (node (node (lf 1695903) (lf 136351522717816) (lf 1695903) (lf 1695903)) (node (lf 135802505322663) (lf 1130494775330652172) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711884953) (lf 8191246172719034187814) (lf 16711884953) (lf 16711884953)) (lf 17248952545)) (node (node (lf 972865490711134344) (lf 102266796605494) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 98531217821735768159698950) (lf 134703731703882) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 123709890961569) (lf 3391829)) (node (node (lf 15235063971) (lf 1053965470187470944) (lf 15235063971) (lf 15235063971)) (node (lf 8707800064226900869260) (lf 134703329296452) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 66528037642341) (lf 98966248153112))) (node (node (node (lf 79790579942186610048679940) (lf 7896026202248525037592) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129205167055019) (lf 8855464099248444571744) (lf 129205167055019) (lf 129205167055019)) (node (lf 119311441748167) (lf 114356189265940) (lf 119311441748167) (lf 119311441748167)) (lf 2040053)) (node (node (lf 14027202705) (lf 819754099502661672) (lf 14027202705) (lf 14027202705)) (node (lf 137451705688234) (lf 1103512759985618956) (lf 137451705688234) (lf 137451705688234)) (node (lf 9224371956933029675210) (lf 972888581998313546) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195149)) (node (node (lf 120407194820755) (lf 918834391621926966) (lf 120407194820755) (lf 120407194820755)) (node (lf 14564237449) (lf 138001461313572) (lf 14564237449) (lf 14564237449)) (lf 15772459235) (lf 3342687)) (node (node (lf 125905692598437) (lf 9150548930943806783542) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027448519) (lf 134703328591940) (lf 14027448519) (lf 14027448519)) (lf 9224444023324234498218) (lf 1116985075625295912))) (node (node (node (lf 1206973497100812292) (lf 8265123213309972791320) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1433647) (lf 1130485978969063432) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061472918) (lf 8191327228716233981974) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16577781975)) (node (node (lf 84023517546408279848181766) (lf 8043699242826365239336) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 13624713411) (lf 1130512368188047382) (lf 13624713411) (lf 13624713411)) (node (lf 1826911) (lf 8781560015069509140550) (lf 1826911) (lf 1826911)) (lf 3162395)) (node (node (lf 2080595991) (lf 136351925567608) (lf 2080595991) (lf 2080595991)) (node (lf 120410282221763) (lf 1130514568285077542) (lf 120410282221763) (lf 120410282221763)) (lf 130307497435301) (lf 3342697)) (node (node (lf 88859811084653856798556166) (lf 1080990366889279590) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027448525) (lf 1130522267685158992) (lf 14027448525) (lf 14027448525)) (lf 7584211047) (lf 126456320278539))))) (node (node (node (node (node (lf 548869) (lf 1035944471588290644) (lf 548869) (lf 548869)) (node (lf 127004935774371) (lf 9150539935839179931724) (lf 127004935774371) (lf 127004935774371)) (node (lf 132506252353743) (lf 1130534362313244752) (lf 132506252353743) (lf 132506252353743)) (lf 132507192090799)) (node (node (lf 95118293082253) (lf 9150593950447406153752) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702695) (lf 1103472077786349576) (lf 11879702695) (lf 11879702695)) (node (lf 48934106603545) (lf 8191327230915257237530) (lf 48934106603545) (lf 48934106603545)) (lf 8121147497)) (node (node (lf 100615985504407) (lf 8412670153098246389800) (lf 100615985504407) (lf 100615985504407)) (node (lf 15235342531) (lf 134700241584150) (lf 15235342531) (lf 15235342531)) (node (lf 6376087639) (lf 999907975907491910) (lf 6376087639) (lf 6376087639)) (lf 3260709)) (node (node (lf 12819112095) (lf 1035940076561678412) (lf 12819112095) (lf 12819112095)) (node (lf 129207314768067) (lf 138000521838634) (lf 129207314768067) (lf 129207314768067)) (lf 1099008066820014244) (lf 3506539))) (node (node (node (lf 873787397950718084) (lf 1117019159478976523) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2751782921) (lf 9150593983432754987092) (lf 2751782921) (lf 2751782921)) (node (lf 14430150867) (lf 999887087334047752) (lf 14430150867) (lf 14430150867)) (lf 132507192107217)) (node (node (lf 385055) (lf 100067639001142) (lf 385055) (lf 385055)) (node (lf 797232803100295312) (lf 1130525561388253192) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16711885015) (lf 8781397866791225835556) (lf 16711885015) (lf 16711885015)) (lf 2105565)) (node (node (lf 48929945346057) (lf 12483723436) (lf 48929945346057) (lf 48929945346057)) (node (lf 14295801989) (lf 134701181567012) (lf 14295801989) (lf 14295801989)) (lf 1585320401457315920) (lf 3244363)) (node (node (lf 725166411895472272) (lf 1053959972629332054) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 114912724082829) (lf 134703731834954) (lf 114912724082829) (lf 114912724082829)) (lf 1108016365720846502) (lf 3187075))) (node (node (node (lf 13221798021) (lf 918833290231250968) (lf 13221798021) (lf 13221798021)) (node (lf 96768365985928) (lf 9150621006130030886998) (lf 96768365985928) (lf 96768365985928)) (node (lf 1098999269653364932) (lf 972854492306014220) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2023669)) (node (node (lf 5435957261) (lf 1117009266290393172) (lf 5435957261) (lf 5435957261)) (node (lf 135252682399894) (lf 134702926233612) (lf 135252682399894) (lf 135252682399894)) (node (lf 1558297154224275482) (lf 999890383721447462) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3252619)) (node (node (lf 1269787) (lf 1053958872580833364) (lf 1269787) (lf 1269787)) (node (lf 15503909063) (lf 138003206111320) (lf 15503909063) (lf 15503909063)) (lf 9445746397716005191888) (lf 3408215)) (node (node (lf 1351717) (lf 1080989266974998628) (lf 1351717) (lf 1351717)) (node (lf 5436465227) (lf 138002669486160) (lf 5436465227) (lf 5436465227)) (lf 1925227) (lf 1035911484024225803))) (node (node (node (lf 10268778629) (lf 8855256894083166552088) (lf 10268778629) (lf 10268778629)) (node (lf 1053944578930204834) (lf 9150639026026098540640) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 119311441649815) (lf 999887088273571862) (lf 119311441649815) (lf 119311441649815)) (lf 991351)) (node (node (lf 1812127763) (lf 981883686088294440) (lf 1812127763) (lf 1812127763)) (node (lf 105015911309471) (lf 134704133701652) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305051) (lf 118759067811928) (lf 15101305051) (lf 15101305051)) (lf 3244303)) (node (node (lf 981886983952629915) (lf 1026920782679015478) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 118760544960648) (lf 1103500666968145956) (lf 118760544960648) (lf 118760544960648)) (lf 15504007331) (lf 3490145)) (node (node (lf 125906229502117) (lf 9150639002936354357302) (lf 125906229502117) (lf 125906229502117)) (node (lf 16040714443) (lf 1130525565549002822) (lf 16040714443) (lf 16040714443)) (lf 15906726093) (lf 100067638829110)))) (node (node (node (node (lf 548899) (lf 1026938371845161046) (lf 548899) (lf 548899)) (node (lf 100617059360931) (lf 9150548943038434689100) (lf 100617059360931) (lf 100617059360931)) (node (lf 132506252353741) (lf 1130534362850115672) (lf 132506252353741) (lf 132506252353741)) (lf 131407411994799)) (node (node (lf 112710479093893) (lf 8855473066865280729112) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226795) (lf 138000521560072) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769429) (lf 130853696176238) (lf 66526963769429) (lf 66526963769429)) (lf 140754200477940)) (node (node (lf 118208171532435) (lf 8265105207707556298792) (lf 118208171532435) (lf 118208171532435)) (node (lf 1613893) (lf 1130494776270176282) (lf 1613893) (lf 1613893)) (node (lf 123710025195679) (lf 972888577166475338) (lf 123710025195679) (lf 123710025195679)) (lf 3260711)) (node (node (lf 14966579355) (lf 963886880570130516) (lf 14966579355) (lf 14966579355)) (node (lf 1053962173263995074) (lf 1130514568553513002) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 57731273252903) (lf 3408241))) (node (node (node (lf 4630585349) (lf 981870490875019288) (lf 4630585349) (lf 4630585349)) (node (lf 7046766629) (lf 8855473099850629562452) (lf 7046766629) (lf 7046766629)) (node (lf 14698602707) (lf 8191102041038283653128) (lf 14698602707) (lf 14698602707)) (lf 132507191877809)) (node (node (lf 1302673) (lf 117659825045590) (lf 1302673) (lf 1302673)) (node (lf 1080961229026295952) (lf 134699569807372) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709622493337) (lf 1071946878650482724) (lf 123709622493337) (lf 123709622493337)) (lf 1153058959936815324)) (node (node (lf 5972893717) (lf 119858848432218) (lf 5972893717) (lf 5972893717)) (node (lf 125907840311429) (lf 134701584220202) (lf 125907840311429) (lf 125907840311429)) (lf 193520556769360) (lf 3440973)) (node (node (lf 1008894837687255184) (lf 1026940573888315482) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 121509793849485) (lf 134704671359064) (lf 121509793849485) (lf 121509793849485)) (lf 9076870067985174806694) (lf 3383707))) (node (node (node (lf 319495) (lf 1008905282778824728) (lf 319495) (lf 319495)) (node (lf 10994736874783047434250) (lf 9150593986731289870426) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 52232775720983) (lf 82470351585300) (lf 52232775720983) (lf 52232775720983)) (lf 2056439)) (node (node (lf 11879456909) (lf 1117015863360159840) (lf 11879456909) (lf 11879456909)) (node (lf 450585) (lf 1130512367516958732) (lf 450585) (lf 450585)) (node (lf 122610379350171) (lf 122058542809182) (lf 122610379350171) (lf 122610379350171)) (lf 3383707)) (node (node (lf 87421711769747) (lf 1035947772606201946) (lf 87421711769747) (lf 87421711769747)) (node (lf 14564253893) (lf 16845635688) (lf 14564253893) (lf 14564253893)) (lf 9445746397715736690848) (lf 3359067)) (node (node (lf 99517145063587) (lf 1117019163505655910) (lf 99517145063587) (lf 99517145063587)) (node (lf 5302214727) (lf 16845881448) (lf 5302214727) (lf 5302214727)) (lf 1630363545428901930) (lf 126454307012619))) (node (node (node (lf 11342651529) (lf 8486457120597125791768) (lf 11342651529) (lf 11342651529)) (node (lf 95119232770189) (lf 9150666049822886068324) (lf 95119232770189) (lf 95119232770189)) (node (lf 135804653068487) (lf 96767090425878) (lf 135804653068487) (lf 135804653068487)) (lf 974935)) (node (node (lf 115459056910483) (lf 1053941280126353448) (lf 115459056910483) (lf 115459056910483)) (node (lf 105015575691422) (lf 134700913049622) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101305045) (lf 999907981678854214) (lf 15101305045) (lf 15101305045)) (lf 3277077)) (node (node (lf 121506840682651) (lf 1116992775226589238) (lf 121506840682651) (lf 121506840682651)) (node (lf 58829979623499) (lf 1130496976098770982) (lf 58829979623499) (lf 58829979623499)) (lf 1876069) (lf 3424613)) (node (node (lf 8412526040113757855906) (lf 981902378993926230) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8781650092566125297862) (lf 1130534361642156102) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16175177901) (lf 126455917625355)))) (node (node (node (node (lf 1335429) (lf 1035947767908483083) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 8412679184486756958292) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15101206673) (lf 134706147213416) (lf 15101206673) (lf 15101206673)) (lf 1080995317645164718)) (node (node (lf 918820095555379332) (lf 1026913084487008296) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16040583343) (lf 1103490769484300296) (lf 16040583343) (lf 16040583343)) (node (lf 12691792317210438565912) (lf 999906880153960516) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 2056427)) (node (node (lf 7895918115861830975622) (lf 8486511172588747358248) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 15369543875) (lf 1130511268944838682) (lf 15369543875) (lf 15369543875)) (node (lf 122610245099679) (lf 972891875701358672) (lf 122610245099679) (lf 122610245099679)) (lf 3350935)) (node (node (lf 8191210140627843104918) (lf 1035944474608189524) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535388921869) (lf 1130525563669954602) (lf 44535388921869) (lf 44535388921869)) (lf 108203214782563297027211302) (lf 3506545))) (node (node (node (lf 2483200005) (lf 8412471985918548705304) (lf 2483200005) (lf 2483200005)) (node (lf 92919941079177) (lf 8634058128869695373398) (lf 92919941079177) (lf 92919941079177)) (node (lf 14698569875) (lf 8191327221019652587528) (lf 14698569875) (lf 14698569875)) (lf 1153054011731837104)) (node (node (lf 1433735) (lf 126455918067814) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 137999447851020) (lf 1499191) (lf 1499191)) (node (lf 16711950553) (lf 104464745562150) (lf 16711950553) (lf 16711950553)) (lf 25636487262)) (node (node (lf 119307280507017) (lf 128654941454442) (lf 119307280507017) (lf 119307280507017)) (node (lf 12027664488512300269574) (lf 134703329050692) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 123710025179297) (lf 3244369)) (node (node (lf 2886000675) (lf 1117012566435889242) (lf 2886000675) (lf 2886000675)) (node (lf 121509793800333) (lf 16845766760) (lf 121509793800333) (lf 121509793800333)) (lf 66528037642343) (lf 3506559))) (node (node (node (lf 1368199) (lf 1080962876816883736) (lf 1368199) (lf 1368199)) (node (lf 129204227498147) (lf 8855491117547673960538) (lf 129204227498147) (lf 129204227498147)) (node (lf 103367511432038939215151126) (lf 10738270228) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056403)) (node (node (lf 14026940553) (lf 1117021360918298730) (lf 14026940553) (lf 14026940553)) (node (lf 991257) (lf 1103500665357533196) (lf 991257) (lf 991257)) (node (lf 122610245066907) (lf 972886382975057990) (lf 122610245066907) (lf 122610245066907)) (lf 3260681)) (node (node (lf 120407060603027) (lf 1053968768185483366) (lf 120407060603027) (lf 120407060603027)) (node (lf 14564253833) (lf 1103475378200330276) (lf 14564253833) (lf 14564253833)) (lf 7181475939) (lf 3490139)) (node (node (lf 125906229436579) (lf 1053944579600760886) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449731143) (lf 1103496271069052996) (lf 7449731143) (lf 7449731143)) (lf 131407411765419) (lf 963862688294420520))) (node (node (node (lf 352267) (lf 8265105198911463276568) (lf 352267) (lf 352267)) (node (lf 1062946280693907596) (lf 1103458883646619656) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8191327264458147414166) (lf 999903580947988502) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16712130791)) (node (node (lf 84022336846697872777953286) (lf 8633895973994342301736) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5033730115) (lf 138001461198870) (lf 5033730115) (lf 5033730115)) (node (lf 14832803997) (lf 118760007336024) (lf 14832803997) (lf 14832803997)) (lf 3277079)) (node (node (lf 120956816408716) (lf 126456320917606) (lf 120956816408716) (lf 120956816408716)) (node (lf 113813212455107) (lf 1103489671985922086) (lf 113813212455107) (lf 113813212455107)) (lf 1603336999258325028) (lf 3424615)) (node (node (lf 8412526040113757855876) (lf 1053962172055240794) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12396716465226540220432) (lf 134703731245130) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1957999) (lf 954863185621057590)))) (node (node (node (node (lf 1597575) (lf 1035953265466703883) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 9150566961834990714964) (lf 1384489) (lf 1384489)) (node (lf 1728595) (lf 720658412878348296) (lf 1728595) (lf 1728595)) (lf 1657386792662138960)) (node (node (lf 139275) (lf 12081004700) (lf 139275) (lf 139275)) (node (lf 97318390276241) (lf 1103496267042521096) (lf 97318390276241) (lf 97318390276241)) (node (lf 119311441764505) (lf 118757994070104) (lf 119311441764505) (lf 119311441764505)) (lf 2056429)) (node (node (lf 13745439023113) (lf 8855473075661373751336) (lf 13745439023113) (lf 13745439023113)) (node (lf 14295867589) (lf 1103500666297057306) (lf 14295867589) (lf 14295867589)) (node (lf 1008928926440472734) (lf 1071978764487688286) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3260743)) (node (node (lf 88521223381137) (lf 981902378591273046) (lf 88521223381137) (lf 88521223381137)) (node (lf 1495239061920104460) (lf 134703329181764) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 135805726941383) (lf 3424633))) (node (node (node (lf 11074084997) (lf 1026915283241828376) (lf 11074084997) (lf 11074084997)) (node (lf 96768366002340) (lf 8855446079352376918102) (lf 96768366002340) (lf 96768366002340)) (node (lf 119311307530437) (lf 675616916899020812) (lf 119311307530437) (lf 119311307530437)) (lf 1153054011597390000)) (node (node (lf 1695919) (lf 1053942378832674870) (lf 1695919) (lf 1695919)) (node (lf 135802505322647) (lf 1103475376589717516) (lf 135802505322647) (lf 135802505322647)) (node (lf 9150593986187843240088) (lf 909818391173873702) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 141303889133792)) (node (node (lf 118757994471574) (lf 126456320852070) (lf 118757994471574) (lf 118757994471574)) (node (lf 14430036163) (lf 138002266587210) (lf 14430036163) (lf 14430036163)) (lf 123709890896033) (lf 3424597)) (node (node (lf 11476983971) (lf 1080987067951743072) (lf 11476983971) (lf 11476983971)) (node (lf 8707854109071898132620) (lf 138001864179780) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129454227497) (lf 819738704125280280))) (node (node (node (lf 9739988966106397196292) (lf 8264961083723387158552) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129205167022243) (lf 9150612004428334268512) (lf 129205167022243) (lf 129205167022243)) (node (lf 119311441748119) (lf 999917870841004052) (lf 119311441748119) (lf 119311441748119)) (lf 2007269)) (node (node (lf 7674638256168252833928) (lf 102266662354984) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 137451705688218) (lf 16442982420) (lf 137451705688218) (lf 137451705688218)) (node (lf 9224371956933029675162) (lf 111062486417482) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244301)) (node (node (lf 120409073901723) (lf 954863188640956470) (lf 120409073901723) (lf 120409073901723)) (node (lf 14564335753) (lf 1103489671851704356) (lf 14564335753) (lf 14564335753)) (lf 15369789635) (lf 3375457)) (node (node (lf 99517145063557) (lf 8265123229802647207990) (lf 99517145063557) (lf 99517145063557)) (node (lf 14966989007) (lf 1130514570432561222) (lf 14966989007) (lf 14966989007)) (lf 9224444023324234301610) (lf 12081004679))) (node (node (node (lf 9887797105876965343236) (lf 8634058094784834912280) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3154468903) (lf 1103466580228128776) (lf 3154468903) (lf 3154468903)) (node (lf 9076798001593970114710) (lf 8781623039076013375510) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16577781943)) (node (node (lf 84023517546408279781031942) (lf 8412634124301227360296) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14161584323) (lf 1130514567211335702) (lf 14161584323) (lf 14161584323)) (node (lf 53332690034775) (lf 8191291226307494019142) (lf 53332690034775) (lf 53332690034775)) (lf 3195163)) (node (node (lf 6375596059) (lf 954875283268862028) (lf 6375596059) (lf 6375596059)) (node (lf 129206375243971) (lf 1130517866820010022) (lf 129206375243971) (lf 129206375243971)) (lf 1099008066820260036) (lf 3359083)) (node (node (lf 88859811120682653817520134) (lf 1080992565912535146) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 123709085573325) (lf 1103503968455868496) (lf 123709085573325) (lf 123709085573325)) (lf 7449960551) (lf 1035940071326973963))))) (node (node (node (node (node (lf 548875) (lf 1035944469373550603) (lf 548875) (lf 548875)) (node (lf 100617059377319) (lf 8043744298613848326220) (lf 100617059377319) (lf 100617059377319)) (node (lf 15101206733) (lf 134704670769240) (lf 15101206733) (lf 15101206733)) (lf 132507192058063)) (node (node (lf 112710479126669) (lf 8486529178191163850776) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819243183) (lf 1103473177297993736) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769431) (lf 972862188887408666) (lf 66526963769431) (lf 66526963769431)) (lf 8121032793)) (node (node (lf 118208171548823) (lf 8486457129393218813992) (lf 118208171548823) (lf 118208171548823)) (node (lf 14161633475) (lf 1130534358420930582) (lf 14161633475) (lf 14161633475)) (node (lf 105784551419033653416149022) (lf 8781650087062056714310) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162407)) (node (node (lf 14966595743) (lf 1053954475071193164) (lf 14966595743) (lf 14966595743)) (node (lf 981897982156300482) (lf 134702926479402) (lf 981897982156300482) (lf 981897982156300482)) (lf 1892455) (lf 3285391))) (node (node (node (lf 872488965) (lf 756690509506084888) (lf 872488965) (lf 872488965)) (node (lf 7046766631) (lf 8486529211176512684116) (lf 7046766631) (lf 7046766631)) (node (lf 14698586323) (lf 8191093033839028895752) (lf 14698586323) (lf 14698586323)) (lf 132507192107185)) (node (node (lf 647199) (lf 12483723420) (lf 647199) (lf 647199)) (node (lf 1080961229026328744) (lf 134699302060040) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14564384921) (lf 96768029949988) (lf 14564384921) (lf 14564384921)) (lf 2007277)) (node (node (lf 5972893719) (lf 112162267037772) (lf 5972893719) (lf 5972893719)) (node (lf 15369543813) (lf 137999716450340) (lf 15369543813) (lf 15369543813)) (lf 193520556818520) (lf 3293515)) (node (node (lf 1008894837821505688) (lf 1080981570393604182) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 121509793849541) (lf 138002266718282) (lf 121509793849541) (lf 121509793849541)) (lf 1071983720075411622) (lf 3219847))) (node (node (node (lf 882795696314450053) (lf 954862087250280472) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1400875) (lf 9150639020528540401750) (lf 1400875) (lf 1400875)) (node (lf 1098999269854716100) (lf 87970996731924) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 2056437)) (node (node (lf 5435957257) (lf 1026938373254447190) (lf 5435957257) (lf 5435957257)) (node (lf 135252212498582) (lf 138001461116940) (lf 135252212498582) (lf 135252212498582)) (node (lf 1558297154224209946) (lf 8781650069469870669862) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3260675)) (node (node (lf 1270031589404983306) (lf 1080980470345105492) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 127008023044291) (lf 134705073881182) (lf 127008023044291) (lf 127008023044291)) (lf 8302034753247350751392) (lf 3424599)) (node (node (lf 1315073083908046852) (lf 1117018063994028132) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 5436465223) (lf 138003206357080) (lf 5436465223) (lf 5436465223)) (lf 61030076604459) (lf 1116976279532273688))) (node (node (node (lf 11342520453) (lf 7896161310237346398232) (lf 11342520453) (lf 11342520453)) (node (lf 1053944579064422562) (lf 9150666047623862812768) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 135804250415255) (lf 8191102048734865047574) (lf 135804250415255) (lf 135804250415255)) (lf 8121147495)) (node (node (lf 10403111059) (lf 1008905283852566568) (lf 10403111059) (lf 10403111059)) (node (lf 105015844192430) (lf 134704670638100) (lf 105015844192430) (lf 105015844192430)) (node (lf 14832853205) (lf 1071975470382039128) (lf 14832853205) (lf 14832853205)) (lf 3260687)) (node (node (lf 981886983818403986) (lf 1035927981933772854) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 118761216065672) (lf 1103503965503078436) (lf 118761216065672) (lf 118761216065672)) (lf 15772442819) (lf 3514795)) (node (node (lf 125905692565637) (lf 9150666024534118629430) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966972615) (lf 134703462809670) (lf 14966972615) (lf 14966972615)) (lf 15906726061) (lf 117659824873558)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035945571099918422) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 9150593979034708475980) (lf 127005875298467) (lf 127005875298467)) (node (lf 123709085556881) (lf 134705073422430) (lf 123709085556881) (lf 123709085556881)) (lf 1080995317913796814)) (node (node (lf 112711552835717) (lf 98967322066984) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452267) (lf 134702926200840) (lf 16040452267) (lf 16040452267)) (node (lf 53332287332377) (lf 12751994984) (lf 53332287332377) (lf 53332287332377)) (lf 1153058410315284696)) (node (node (lf 118209782145171) (lf 8486466136592473571368) (lf 118209782145171) (lf 118209782145171)) (node (lf 55531042086981) (lf 1130496975293464602) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025162959) (lf 8781623067663315697738) (lf 123710025162959) (lf 123710025162959)) (lf 3309863)) (node (node (lf 12819095703) (lf 981901279079645268) (lf 12819095703) (lf 12819095703)) (node (lf 1053962173398212802) (lf 1103496269324222506) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 61029808136231) (lf 3441009))) (node (node (node (lf 1409392645) (lf 1026906487148806168) (lf 1409392645) (lf 1409392645)) (node (lf 57727112224777) (lf 9150621005030519259220) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430134467) (lf 8781397851398063046664) (lf 14430134467) (lf 14430134467)) (lf 132507057660081)) (node (node (lf 1433745) (lf 119858848301146) (lf 1433745) (lf 1433745)) (node (lf 1080961228892078224) (lf 1103464381473275916) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16711885013) (lf 96768164167718) (lf 16711885013) (lf 16711885013)) (lf 210014640652382)) (node (node (lf 5972893705) (lf 123157383315552) (lf 5972893705) (lf 5972893705)) (node (lf 125908377182341) (lf 138000119103530) (lf 125908377182341) (lf 125908377182341)) (lf 123710025212113) (lf 3457357)) (node (node (lf 1335331) (lf 1035947773143072858) (lf 1335331) (lf 1335331)) (node (lf 130305886871693) (lf 138003206242392) (lf 130305886871693) (lf 130305886871693)) (lf 62129454243941) (lf 3408255))) (node (node (node (lf 581639) (lf 1026919681288339480) (lf 581639) (lf 581639)) (node (lf 102816082665643) (lf 8634112174264247173210) (lf 102816082665643) (lf 102816082665643)) (node (lf 48934106488855) (lf 84669374873620) (lf 48934106488855) (lf 48934106488855)) (lf 2023651)) (node (node (lf 14026940557) (lf 1035953269090599012) (lf 14026940557) (lf 14026940557)) (node (lf 991287) (lf 1103492968776024076) (lf 991287) (lf 991287)) (node (lf 121510733439179) (lf 12752126056) (lf 121510733439179) (lf 121510733439179)) (lf 3178761)) (node (node (lf 102815008792731) (lf 1117012565899018330) (lf 102815008792731) (lf 102815008792731)) (node (lf 13356277897) (lf 134706147623022) (lf 13356277897) (lf 13356277897)) (lf 9445746396616225063072) (lf 3391835)) (node (node (lf 125905424130211) (lf 1080992565509881962) (lf 125905424130211) (lf 125905424130211)) (node (lf 6375989323) (lf 134706147868782) (lf 6375989323) (lf 6375989323)) (lf 1630361895557480490) (lf 98967321894952))) (node (node (node (lf 6198790635083801870468) (lf 8855392002071987912728) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318390243469) (lf 9150639029324633423974) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976533143) (lf 891817189890899990) (lf 122609976533143) (lf 122609976533143)) (lf 974903)) (node (node (lf 1243006692703223812) (lf 1080962877890625576) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 860289795624386718) (lf 137999447932950) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101305037) (lf 108864402686022) (lf 15101305037) (lf 15101305037)) (lf 3162391)) (node (node (lf 87971467575436) (lf 119859251150938) (lf 87971467575436) (lf 87971467575436)) (node (lf 99739700883462732043010058) (lf 138000521805862) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 57731139018789) (lf 3457381)) (node (node (lf 8412490009117514285188) (lf 1008923976758198358) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1712209) (lf 1130517869235929162) (lf 1712209) (lf 1712209)) (lf 15906676941) (lf 128654941151338)))) (node (node (node (node (lf 1597573) (lf 1053962168632688730) (lf 1597573) (lf 1597573)) (node (lf 8486322021408760414342) (lf 8486466160781729382484) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16174948497) (lf 675614712372822024) (lf 16174948497) (lf 16174948497)) (lf 1076488969238724782)) (node (node (lf 918828891648401540) (lf 1035920283741765672) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524526761) (lf 1130512367248523272) (lf 97318524526761) (lf 97318524526761)) (node (lf 123709622509781) (lf 108862389420102) (lf 123709622509781) (lf 123709622509781)) (lf 2056411)) (node (node (lf 7896026205551489900678) (lf 8486529186987256873000) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 117111747289283) (lf 1130512368456482842) (lf 117111747289283) (lf 117111747289283)) (node (lf 1008928926708973774) (lf 999913473465630800) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3162439)) (node (node (lf 88521357631641) (lf 1053958873117704276) (lf 88521357631641) (lf 88521357631641)) (node (lf 42336231399437) (lf 134701583761450) (lf 42336231399437) (lf 42336231399437)) (lf 131407143526599) (lf 3252619))) (node (node (node (lf 4630683653) (lf 8486258962213521129496) (lf 4630683653) (lf 4630683653)) (node (lf 97318121824393) (lf 9150566962934502342742) (lf 97318121824393) (lf 97318121824393)) (node (lf 8043744303020015894674) (lf 972852293282758664) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1085498367919390896)) (node (node (lf 1695879) (lf 128654941323370) (lf 1695879) (lf 1695879)) (node (lf 3691307031) (lf 1103472078054785036) (lf 3691307031) (lf 3691307031)) (node (lf 15101272217) (lf 1071961176059789350) (lf 15101272217) (lf 15101272217)) (lf 17249018097)) (node (node (lf 119307817394313) (lf 131953476337776) (lf 119307817394313) (lf 119307817394313)) (node (lf 12027736546106338197510) (lf 134703463268422) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 123710025113761) (lf 3342673)) (node (node (lf 11208532131) (lf 1026943872423198816) (lf 11208532131) (lf 11208532131)) (node (lf 8707854109071898132676) (lf 134706147754094) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129454243881) (lf 756688309341978648))) (node (node (node (lf 1630343) (lf 1116991673835913240) (lf 1630343) (lf 1630343)) (node (lf 129205167038635) (lf 9150666044325327929434) (lf 129205167038635) (lf 129205167038635)) (node (lf 103367511405016791359471638) (lf 999907975236206612) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1859795)) (node (node (lf 11879587985) (lf 1117024659453182064) (lf 11879587985) (lf 11879587985)) (node (lf 8120508441) (lf 1103503963892465676) (lf 8120508441) (lf 8120508441)) (node (lf 122610245001371) (lf 108863463161926) (lf 122610245001371) (lf 122610245001371)) (lf 3326217)) (node (node (lf 120409073885339) (lf 1117021361992040554) (lf 120409073885339) (lf 120409073885339)) (node (lf 14564335813) (lf 138000521789476) (lf 14564335813) (lf 14564335813)) (lf 7181492323) (lf 3211615)) (node (node (lf 99517413531813) (lf 8043744286519220420662) (lf 99517413531813) (lf 99517413531813)) (node (lf 7449862223) (lf 1103500669115629636) (lf 7449862223) (lf 7449862223)) (lf 129207851638955) (lf 1008898684568207400))) (node (node (node (lf 614411) (lf 8486466127796380549144) (lf 614411) (lf 614411)) (node (lf 1062944631225090188) (lf 134699301371912) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076798002144061571222) (lf 909809595080851478) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16712130775)) (node (node (lf 84023517438318590189256710) (lf 8855256902879259574312) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5033746499) (lf 1103489670912180246) (lf 5033746499) (lf 5033746499)) (node (lf 14832738461) (lf 130854635290728) (lf 14832738461) (lf 14832738461)) (lf 3293463)) (node (node (lf 120957017759884) (lf 128655344173162) (lf 120957017759884) (lf 120957017759884)) (node (lf 120410416455883) (lf 1103490771497566246) (lf 120410416455883) (lf 120410416455883)) (lf 1603338648727093284) (lf 3457383)) (node (node (lf 1368103) (lf 1035953271103864932) (lf 1368103) (lf 1368103)) (node (lf 101553901350691461298487312) (lf 1130534361910591562) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 62129856929895) (lf 963870384875814966)))) (node (node (node (node (lf 1335443) (lf 1053968765702455398) (lf 1335443) (lf 1335443)) (node (lf 2751782949) (lf 8412724220483030745172) (lf 2751782949) (lf 2751782949)) (node (lf 5839167571) (lf 7969669054559328321544) (lf 5839167571) (lf 5839167571)) (lf 202317723713640)) (node (node (lf 253969) (lf 100067102130230) (lf 253969) (lf 253969)) (node (lf 132503030833321) (lf 1103500665089097736) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101272279) (lf 122056528953438) (lf 15101272279) (lf 15101272279)) (lf 2056413)) (node (node (lf 1677910037) (lf 9150620980841263448104) (lf 1677910037) (lf 1677910037)) (node (lf 15369609413) (lf 1130525562596212762) (lf 15369609413) (lf 15369609413)) (lf 1004422578034032798) (lf 3293511)) (node (node (lf 123705863938201) (lf 1008923976355545174) (lf 123705863938201) (lf 123705863938201)) (node (lf 1495237412451287052) (lf 138001864065092) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 135805726941351) (lf 3449251))) (node (node (node (lf 13221568645) (lf 1035922482496585752) (lf 13221568645) (lf 13221568645)) (node (lf 792726454291169416) (lf 9150593984532266614870) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 9003002018649834406084) (lf 87970326315020) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 974947)) (node (node (lf 927837191354318982) (lf 1116992773615976502) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 135801968320663) (lf 1130496974353940492) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 8781559997477323096102) (lf 1794139) (lf 1794139)) (lf 3187075)) (node (node (lf 118757524684936) (lf 128655344107626) (lf 118757524684936) (lf 118757524684936)) (node (lf 15503777987) (lf 134704134357072) (lf 15503777987) (lf 15503777987)) (lf 123709622460577) (lf 3473749)) (node (node (lf 15235080355) (lf 1117015864970772576) (lf 15235080355) (lf 15235080355)) (node (lf 8707854107422429315212) (lf 134703463514182) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 66527500738601) (lf 954846692946640920))) (node (node (node (lf 9740061023700435124228) (lf 8412535036313332006936) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 837765199746654370) (lf 8634112177562782056544) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 122610110881991) (lf 1071975465952673812) (lf 122610110881991) (lf 122610110881991)) (lf 2007253)) (node (node (lf 1204243) (lf 918833291304992808) (lf 1204243) (lf 1204243)) (node (lf 1126004372998013082) (lf 134701180551188) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224371956933029609626) (lf 972891880533196880) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326221)) (node (node (lf 120409073868947) (lf 963870387895713846) (lf 120409073868947) (lf 120409073868947)) (node (lf 118761216065732) (lf 1103490771363348516) (lf 118761216065732) (lf 118761216065732)) (lf 15369789603) (lf 3408225)) (node (node (lf 125906229469349) (lf 8634058111277509328950) (lf 125906229469349) (lf 125906229469349)) (node (lf 16040730831) (lf 1103496271203270726) (lf 16040730831) (lf 16040730831)) (lf 9224435015574619766954) (lf 100067101958198))) (node (node (node (lf 9887797105876965343236) (lf 8412724187497681911832) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7449468971) (lf 1130488177992351752) (lf 7449468971) (lf 7449468971)) (node (lf 1777753) (lf 999881587628425238) (lf 1777753) (lf 1777753)) (lf 16577650871)) (node (node (lf 87421443301523) (lf 8486421100596199784488) (lf 87421443301523) (lf 87421443301523)) (node (lf 15235326147) (lf 1103496267982045206) (lf 15235326147) (lf 15235326147)) (node (lf 6510338139) (lf 936857581124190278) (lf 6510338139) (lf 6510338139)) (lf 3244315)) (node (node (lf 6375596055) (lf 963882482523619404) (lf 6375596055) (lf 6375596055)) (node (lf 129207314784459) (lf 1103500667102363686) (lf 129207314784459) (lf 129207314784459)) (lf 1099008066820260004) (lf 3391851)) (node (node (lf 88859811120685952419553286) (lf 1117024661466447984) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 132505178595533) (lf 1130525566220091472) (lf 132505178595533) (lf 132505178595533)) (lf 110620845065368920025317422) (lf 963886877550231636))))))
set_option maxRecDepth 524288 in
private def p33502 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e8a361ce3f009a38dc1f383e317462e9c2c7833b85ee0cda125c1b5031e377458882811c7a1c2438786c30d92092c38f8bb107ba38fc02686971bda2e9c28f8a8d08922e8c2c782f7067538f6140804d1cad092e38987231c7a37b45d385c7049537b634b86951bd9390e7128def8d3237ba70fc2f708a20cea70ecde51c7e38945b78281009a087470e8179031e062c5798b1100e6390a70ec2e91c4a2dbc6f28e491c9a2e1470e80bd1ca6387c7224e53836a0a04026821d1ca6395e0fd8e558b162ed2546c6971519394e6ee8b111c7e0a0402686970e161c3c36286c90dca1c7c054817d16622ec46a18e37175538767128b6f1bca0ba47268b85036a392471f8281009a087434c86950ca6193417782b51ba2387416381f9017e37743858b110d8a1b94054817d17620f9c1f185ad17462e9c728c58f1c9f171c4fc4e4d8d321a54146826304da08f2725c58f066d392634c869500e601d45888b851b7a0a34723c01f04cd39165798e3f0502013410e8e4381521b94362870b056e390602686990d2a07e46ed81af170a38e614682669c3f388c7078b3085d31a6417482e6951b11bc28f42e99c4a379470f8e3917562dbc70381f5170a06d4140821d009a0ad40fc870b0d8a1b9432682e916622a341634e3f8d2e1a541e883d51ab32e9c6b58ba2951b2b0c03886971a862ec41eb80a901862a346ee869f02ea356271ec3d707b20f6c5d38ba31c77171c17b84c106e50ba634b82e91bba2c440be8bb11a862cc271ccb6f1c0e07d45c281b50502087402682b503f21c2c36286e5158601c406283cb015205e41748ddd162205f45d8804d00e20f2c140870b0d8a1b9406280a902f21c3c364871f0e121b0c3918e3707c60f9c5d38ba30b8e0e5417b83709c6f0f2c02686970a3e11242378ba30b1e0ce271acd6b17c91b9e07286e69c6706141754e3187b202fa373c6e7015138be37987970dc91b9e3738d6501e938b62288a349c57001419b4e298b8e2bf2713c07300ea2c3a712c2910d32387c1754e23962205ec5794e2190a617e442a46ef8f4a1bba70fc1851661375e6eb86ce9c3b1a6405682ea9c371e2c30f4e198d32385e0c582ea9c2b0a341754df19be21c1a709c6991bf138460bd80f49c1f05ac6fb4e0d8f4a1c1a705c05100dd38263d386fc9c0f1a7434c869504ea09e41468e049b8b02b46e24e058372099a701c7a50e2d38060c28dff8d3237f614382ea9bd337a43744dfb8d320baa6fcc29105d537de34c869702c93746326805300aa0b1c6e84df58f0e1c326f9c6ef1be31e9436746eb8f4e1baa6f7c2e905cd37b61d2838a9bcb379434c82eb050e2ee2380c7011bd706cc0e3c035038d37a60fc8de78d921c3a6f2c18516a1378e14882c69bc31ebc3bfc7a90efd377e38780a90d921ba26eec6990d2e37620fac6990d2a0a3413141ed83da00540fa4ddb836a07e26ecc0e702d1375e3d286e09bab1a5c34a83d3079e374e5f68d6b17ed374634c80b3016a0bba6e7c0ad015e0bba6e6c0550522372e0db82129b93015414881b70429371e3d987918c3e1b2e36587909b8b02bc1754dc38cca1ac4695cd2b0d11370600b802303d536fe34f86550c8e0c8c21f4dbd8d321a5c0b442e98c9a0b1a173c2e901720b9a6ddc6990d2a0a5430b80bb05d536e632f831d09e610fa6dbc65f09361a3a6dac1bf0cb136ce03682429b6304241634daf8cca1aca6d6c75f0a4d36ae33082b2907b0b5441e4d9d8326367417546918cb612943484da98cf2361a6d3c6791b4536666cc85269b4b196c35b868a9b47196c3484da19abe00926cfc66f0d65367605e851c9b37196c1594d998e761ea43af4d97833a05c26cac65f084a127427a84409b270fbc3194d918cbe0aca39ec79f0e79363e32d86750d19363639c874d8f5a1d326c5c74d0f5a1e626c4c0d70549361e32d868a9b0b114c39c87438f5a1d0a16ec69905b9360e00f80210ad519ce27b8087034205ca079c673091203cc22a4d81851609826bfc5e509d20dfc1db4d7d8d5e18746bdc7ab0f5a1e2a6bcc5250ec31e743cf87609aef19742be86ab087d35d60dc82e09ae70b7417081b91ae30a341304d6f88de11a40764d6d80a2034c11c806e88f70c0423d4d6b87c20c041c746938d721a4a170c69905c135a605680b10a35359e38e8d658f0e1bd26b1c1870a35358605b80249abf06ec32c4d5d87c60e3a6adc0570d1619d433b83489ab303440c181310349355e319863d051235561f580be98bb13bc1de4c578c9e195c23b4c4b98ba312c2278c5685ff19d434842fd85fa0bfc32c4d5389fe14a26a8c4ef078106b605580b30351069e0d680ad034d353e25a86929a9b196c3494d4b855a352605c81a89a8f035c1554d458e2e1e9439945438512185223dc3e1070d11d623d865108e914f62a1853d0d5934fe1a584748a330bec69f45178a3202ec28b4d43830e14dc6a0c3dd0a3534fe1d083d9070d34f60f481d5004934ee27b86ac9a7306f412f4d378f361dae3d4876a9a6b13bc3564d338ca206240c582c49a630db42644d2f81d605c2696c401082a02fa695c7991a531eb43d54d2781d6058a51ec6570ca216a42d182930425286650c8a23090628f250cc487091a2862692c42908560092691c4b110a934860de828b0435347e27e8423098523de16782d311ed) (ReplayFast.packedGroup 6 0x38ec5e14eb79c0a07d47368e271d5e05e4024871d17a22e2413f80a9017602e405986970d2a0e3c74d82fb17793ac60bc80491d5a2bbc2288eb0962b3abc38e81f51c0a02ec05c80b30d2e1a54759838f1d360bec58a4eb58086024a759c1f51cda381458cc2d716322c8a1b9c5c706e53a6e37287970e361b843d286cf05e2008c024802d00be0cdc10e8e9a9d5f1c741ea8b4d9bca2f4238ec3331d5602ec05c80590d2e1a54309862d0e3a0f341e38bef071e0bec1b1471d9c0a1c74589818516111c7638e8bcd030a2d3238ec0bb0d2a02e430b858702f201247568eaf1666060c57a80e508a20ce438e87870dea3ac609180f69d5f05e40248185031e2bbc091823101ca11440318df301ed3ab61748bc9030a2d22755c1f51d5338945cd4e9f8d2a3a7a5d7c049175d2fce6b58bf28d931b245f683cd17ed3a9e5e4819115e93a8e37080a89d071c1c5e14e458092018a71ac0c7166218b45a04df59ad62f026efcbd105022dca586ce3517e527762608ba683eb07d40c1818f166507d60fa80b915ea391457748fb9bbe07ea387c0c715e618b458046e98b8e27d20fac0f11c0a02e417481f51626391458442e9830e064c59941f59d46089405c80f11d4e3a8c32681f505922ccc15b8aeb01ca01cc0bc80490d2e1a5417481f90e1e1d6437486f71d0603f40928451178e2f046b58bc3079e130405480c70a022f1429f89dc85d302ec05c869f0d2e1a7434a869904fa0a045cd8b8917a2099c1318e910c26008c563862d053e0e3c5e283bd17860e5447941f581ca3a8c07880bb0172012434f86970d3a1a5434c8e4505ce0ad46fa8b3d09820ba413e828116622cbc5a881f51d22184c55a862d053e2d041de839511f50ba602480e51bea2cf41e7807301e205e402c82e90e1e1d6437486f701523a0c07e80c7161a11445a08351167137d60bc80bb01721a5c34a86991ad60e3c59c802308a2099c07e8b2f0dea09f46fa8dda9d4f2f247228b489d4b048c7414ea381e202e45958e4516e52bae05c86950d3206bc0da8aea9d43012402e4c13817602e434a83cd07a22f946098e9f8b42185a74ec049005a017274dc58704290ba605c86950d32376c0fc82e9165d37561eb8dd4964f2cbc1328b269d3308a45e64e058302062c5994b578d2a1a645ab8e0517093a5e144861684cb06e41324e958e360cd2749c1b904e91c8638a87209d231a5434c826b04c5387670e80a89d1f06e40f54e8d851218ca5a2c3151a79099634a869904d20992586cb0d16893a2e0db81ea9d0f01240618e869d1302b41524e8780f60174742c6d30db93a0e07280f49d03108c27e84c49cff01544ec424980ea092273ec6950d3225da73dc6070ca6193434d869d0b460f6c3194e79850a0a9273bc69d0d2a1a6473ac27904ee39ce14182669cdb1a5434c8e1885af0b5c6ee88630c9a1a6416282c7031637e271fc71b066d1b7e39b87150dbd2c7e066826f054923e6066826f1c7d0b5e32382b305ae23e434a8b1f05a6274258fc6970d2a26c4323864d0d361a3c25484b9134a145c2828b1e85af191c15982d69c3306f4145826685af23e4323864d0d361a5442982d71cd9375e14282129b9702a46eb805c82cf004c01d817702cd2c36577812515052796316861293b30a146e549d58f5e1d3e3d4874e90c723e434c82e70c8e1a5c326869b0d2a0b4c16582d113ca277c431868f095212e44ec85170a0a2f223cec79f0f3924fe5898ddd15e923e634a8699127e23e23a4c7490ece1ed239dc7a90e7524fe49f89d517352bae1338b8893ab24fc70c8b10927f191c32686950d3224fc14f829715d62c4c6ee82c513aa2bd415b8b7312ee08cc1584aeb8d321a544fe82e705d602ec0c5818f0c26379457585fb041627e2575caeb0c9a1a5434c8b0d058e0adc4ea4e718cda14043594e6f97860f445e84e6d8d1a2742735c18b05dd399e7338dfa9bbb06246ee4e6980522b8a70cce191ccf0a54143809c9ccb0a5417547ab8f5a1eac6d74b19961e171c58c4e6381a204c40374e6181ca394a72fc64d0d320b1c0c782ea9cbb16a430b4e5b87be02fa72cc3eb0a3535be0648d6e9caf18f43094e499c922bba388c7a50e2139560268ddb03fe163c5c546d38f2e1b4a729c04b015238bc07e4e4f81760bba4f1c2b713c5393634b86951ad60e2c56683a517c139260bd8b089c8b1a643268185058e0bba721cb7b0b1e2f7236dc7a70db51b3636687ab0d65390669487689c7f01040494e3d839608f271bc7a70e2538ae2d28a4e951b0f9c5464e1d8dc21e9436c4ded8086025a6b7c03b01252e7e34c86950bf227e238fc69913f51c1e1ec8dec8d930f441ea8bdc84971c1c125870f0d7e1b2454d871f06751c1e34c86951c9e2dea35fc7070e1e1afc36486cf0e3e2e7a362c6c50dca02a25d7c0a90dc21b9435f86c50d9e1c6c5cfce2b00bd2de605483370dca1e5c38d4709809a013c5bc46c387c6147a174c1af04cd092e0da81fa813b08747128de516de01341408e3f05d2387404e8e43031e37747268b11170a06d4121824b17562cc409886c3176239540fd870f0d921c7c3848ba3066e0ce4179844b173e0d6c5d7470996de395434b86950ca619346b58ba70b4a171c2608a4e8d87063c6ee805305020134361871f0d921c3c72081fb056a163c08981171ade)) (q (ReplayFast.packedGroup 6 0x37540be8073009202a437086e50f4a1e5c3998b1717461c2c38d81470d2e1a5427f86c515720f6429f838b071e007417880bf13ba103c2fe85fb14c52c5e0fa8dd500e605f41fb8b4d04fe012405486e50f2e1c2c38d86e10f4a1ccc34a8697160635ac0a3870f162e1c7e34a86971ad6051c34c86c50e3d2c5e55c8be0960f0bac5b9470f8d2e1a543874ab984fe051c024869916fa2f140da858f05de0ad4100471f85d62f0229fc3d90a7d1c3e1ec80db160e0e3a362c0490d2e1a5428284ff066a0fcc178839107190fde0a3869907ee39b46fc8b8887ef1b141fb828d05062e6a1fbc6c503ea2d3458181470d321c3c1fb82eb1bbd0fde34b86950d32099c011838d07220e3c1ec81b90c9a35ac32985ad1baa05f403980490d361a7405486e10f4a1b643998abb15723a4431c84ff162e1c7c1fb8b7d0b1e2f8258bc5fb173d1b1634a8697160635ac0fa8dd502fa01cc0248b9916da2e241408b230e1e1b1458b4b2397120a1c5c24b178e160a040a3869905de0ad41128e54959b27b43838baa8e1f051c34a86990182030c063870f04ce006c05f83d917563a445694abb804e01fa55ccabb159a2ae42c78221175d2ac65588b3c9607130459e8ba71c022f0a0fac1f5157e2f2219dc3c500920cea561c049066d2afe5d88e01169107d60fa828913e30a545cd49ef80920f4c36289dc93db030c56149dd809238fa0fac4c1028e1a5434c81f507be184c4f8853f8d2e1a5429f41f5828e1a7c34b869b0d3a1a540fa8613157e0e2c4f6838e83eb07d4260817d00e61a7c326869b0d3219541f483e517ba2f0c4ee847d1606114427f89ef0a962ac67008ba683eb13040a38699156207d458ac2eb171114fe1c7801d0a7d0ba634a869904ce006c17449ed803a0bec4f680be8a7f1a5c34a853f07150ba634e86950d32098c13380bf03720ba24f6c9ed07812c1e00e80be957f1304558c14713eb1a644f8c2eb178527765f783c913b927b6066863c93bb051c024869917862fbc14a80c705de0ad415c8b7b04fa06d41128de9015114fe20880be85d3033c13c41f58d321a54147826700461a5c1f2838e82930a3c13341478d2a02e405d8e05028e030c063814916222ac458d870713ca3aca0a4c149030a061c5e48b1513ba051c06180c701760ba47268149030a1a5c34a869913ea38ec4ee86990d2e02e405d81f5028e031c1748a350292060c5838c05157e27b42268501181a14fc4f84abf83ea05240c180b90176051c06382e9146a30145f68187157d2c560fa8149030a2fca55fc64d0caa0d4423b4a358d2a184c74f8ba30c5a2f82174c149030e06140c18147018e030c0fa8e6d05d227745c486550c9a0ccc23e86970d2a2f2457a8bd1178a2b1c22887071c7628d24eec149030e06140a380c7018621f65e48bc5158e1304741470f972a2afc5c884c10e0e2e32174c6550292061c3268183066611f40c28147018e02ec05c86970d2a1a64309870f05d22f143168bb108a227b2174c14701761a5405c86130292061c06182e90c5a2b0c5d8870713b90ba60a4814701761a540c38333018e030c02c869717fe2b4c2608bef07160eac1b14149828e031c06181f51cda016434b8695165e2ad45a08707167a05245a885c705d22ce4599818f1d5a2bbc260812310fa2be61a8814085d3051c0618ab5018e2d043838b3d03ea39b4597814916a2171c34b864d0d2a19541998b33031e064c7568aef08fa13047164149828e02ec05c86951c6a184a0a3c1f51c0a02ec05c86970d2a0ba40a38b171ad63a7c759414785d23aac70281f51cda389c0bc80bb017201240a38af9030a061c3898b1501521b8c3d386fd02912be60a382e91c0a07d47368e2702f202ec05c80490d2e1a545f281930e262be45918d6b02921bf43d386e31cde02a25f2c2e903ea39b405d80b915f22f94753871297cb07d475582e9162a051c7028e6d1c4e05e402480a90dc61e9c37e8e2702f205220a3c2e9028e06140c3871c96072c0c2608afc828f0ba40fa80bb01721a5c34a8be503261c4c0a38b231ad63a7c737471397e609fc5e08e9f17a1051e5f2819103260ba470281f51cda389c0bc80bb0172012434b869501521b8c3d386fd0e262f046b58e9f1826051c00480e5049a38a45834c13832607d45f9ce6d17112f965a486970d2a13045918d6b16792c8e1748b38962b02ec05c86970d2a2c546ea8be518262fca58ac6950c263a7c3168be507922f82587c6970d2a374a57cc2e903ea02ec05c8e9f16711c7634b869517822f246b584c117850ba670281f51cda389c0bc80490e3a3abc1748b23161e2c5413f80a885d31c740fa8e6d0d2e1a5434c82e913ea2be40c98b8917a23adc71dc5c717852be634b8ebb0d2a1a6417489f51c761c741998e050ca619340ca8de50bfa168c4f942e985d23aec71d8eaf0e3a38140fa8e6d1c4e05e40248af91d6202a257ccebb1d36039457c4ebb9c761c7419981f51cda1a5c32686950caa06140c38ead17122f4475b8af508fa11445e185c7098228d275ccb8904fe2f42758c1f51cda38140ca8ea79bca09fc5974e9b8dca1e5c3798e3b1d612be671d8eaf03ea02ec05c80b30d2e1a5458184c115fa0e3c74d82fb15f138ee757871d1c0a07d47368e2702f20124078818f1d4e2e245e8827f01521b8c3d387231d6e) (ReplayFast.packedGroup 6 0x17c00188fa93f71a5434c82630dfb0a8405f400b8a6607d403980490d2e1a541e18bc9178205f46b583e91786377c5a680a90dc61e9c37e872313e2002c0a549f186e60dbc5c4839507ee2b1a399c049000a3a6402f471f80860252299c1f500e6012434b86530c9a1a5419983c70a662d246ef85ad17922dcc5a6817d0b1e02a452786e10dca17e43d287970e661c6c1fc85010e270ccc19a833905e20bdc4fe8e4317ed14ce1e3833303ea01cc02486970ca6193434a8bc916e605f42998b4d1bbe16b42c780a9149e1b8437285f90f4a1e5c399871b07f2140419c4533878e07d4039804907ca2f0c17b8533067616345e645338e321c6c3d387970e461b941b780a9072a09f4230cac707ee2e22125c64d0586045a0fac14703ea092c06080c70db22cc41438e0116820f744fc424b828e1a642308df91736118438985330d2e07d40a3824b0a36147c38f89f113eb036c5e849f18d3e1a6c5f0845f0a9d118629981f5028e27c42308ba3151a37ba230c9f103ea051c1258461050e27ea4f8c9f10bea14cc34b869517822ae46b58e6e93e327c45a64713957e3aa412581f50d2e051c28f851b0a662afc57e8b4d079639b41f7844900e61a7c34d8699050a1c4c1778e01056a0ae4583854f08be2e2c57d827f1cc11c4e12581f50d2e051c28f851b0a662afc57e8b4d07961c4c4fa4afd828e193434c865505262e545e082ef0572127c23c4abf87de14cc34b81f5028e092c28f844913e22d341e58ab908c227ac5d18a8d157d2bce39983f8957f01cc0a28b6f1c462bcc07282b71ca52ae66ef89f488c31a5c28d851f0d3e193434d8699050e3804177854f08c20b1a4fac53303ea1a5c0a3824b0a3e11240398049024b2f04546845f15ea2f1c072817b024a02a471780f693e307d412586e7173627a60a386991cc91b9e34b8147157d1b1605486e10dca1e943cb86cf0e36017400283348a671b142998b3103e91b6634b8bc51a862cca362c5331d5214cc34b81f5028e092c28d85210a3e112402486c5169a193419986530b5a2ae437346c5809227c4362453386661a5c0fa81470496146c28f80730092193434c86550db22e6414289e90e3e27d45a686c915fa09fc58380a916062f0c2998bee960f051434c8e4916660ae41774b0385ee112402486e50f2e3a5257ece6d0d2e146c28f864d0d3219545c88b890a6714cc17782b908f127d6142869f0d361a54309862d093e153a4f4c24b03ea1a5c0a3851f0a361b641f7869f0d362f4424f8b0293bb03345e846c5878e1a5430986170c32161c36246d983ea051c4f486d90e3e2cf459988c1850e277238fc6971a8638045e246d98666092c5a48b4d00e627a40fa89f50e2e1e9436c81450d3e1a5c34a869906d62d445be8079004e01f41b6871f1182350c0b949f587aa0ccc34b81470a3e112402489f505e20bdc4fe8e43067127f634b8695071d27ee06d89f99ba202fa4fac3d5164527a6199824b16922d344f4858f16e6380459549e98092092c0fa8697028e147c224851b0a420ccc5a48b4d0c9a194c2d686e787aa2e7c362c3391a8a0fe2125c1f507ce092c5d181f507ce092c5e08e011671092e0fa83dd04962eac0fa83dd04961b145e2424b8dce3aa412546e783ea0fac5a689e904fe0f8c1e180bd00e605140a380490d32092c4fa8bc305de380415c82b51c922bf409186e693eb07d41f58b4d13d20f9c1ee869b0d3a1a5434c85c713ea27e42fd863313f927d6329864d0b45092e0fa83eb169a27a413f83e307ce0f0c02480590ca619342d689f516f6390c112824a93eb07d41f5864d07ce194c2d68b4d017a051c34a86990b8e27e42c78b0693d327a44fa8e6d1c4a2e224fac1f507d60f7434d869d13d218e45a683e70ca619342d68ab90d322e7c4fd49eb85022dba4f4c0bd028e1a644f48e6d162927a60fa83eb169a0f8c1f383dd017a051c329864d0b5a27d44f489eb07ee2e247008b2e93d72b1c7008ab493d31a7c34e8079072a0ef434a869913d617f44f44bd180aa0a1405f4b5186661a5c329864d0d2a1a645a485ad17a2350c59e8b511ca22caa5e8cbef180a171c38f4b318d2e2cc46a18baa96fb1a5c5be8d43165e0fdc55a4b7d95a60fdc5c84b498ca6193434a8b488e3f0ccc329864d0d2a1a6438f8b7c976b1a6c34e869507de0f2c5878baf8526395a5ccc6970d2a0e3c17d801d07161a74142870f017e03346a84b9585263a7a5c6c40d0c792db61148bb496930a2472e4b23828e012434b851f08920cd258bc69f0d2e1a6c1f3851f0a3602fc22f80db1607035c2a74acd87ba147a55fc51f0a361a7c329864d0d361a5414486130c2e18b42d4805708be153c43ec0d7017d1c7e2d6853f8b1e27e21fbc2831d2107d60fa8bc9157e07d60a38b030a7e07d406180c710fa0a444ee8e2483eb14fc75481f51baa01cc0be83f7160614fc5a6827f009202a437287970e361b843d28733028e0a14387871f13ba2f12531c40b017d27be05882ac8a7f2c0c29f89ef0186031c43e8287159927be0fa8b030a7e2d3434b8695017a0e3c178827b1ad637540be8073009202a437287970e36298c1438ba313de2ae62c78b6e94c707d45a680490e3a392c5b9453f9606051c29f80c3018e21f456689dd8e1e1b167008b408a7f0fdc0fa8b4d04fe1a5434b8b031ad6))) (q (q (ReplayFast.packedGroup 6 0x2f2457a845109820adc4eb42d787d202fa125c69f0d362e2419d82d701a614cc5468b330262092c23281ab06a61512299c64d0ca616b434a869917862dcc5e08e5116990dbe209854e8677014c1448b3301ae02fc59980d70016193432a83eb07d20cec1b78a7e86770fa41f58b3301ae002c32686550a660cec1b78aa48a67035c005864d0caa2a6c1b7c24b08e604c424f81aa86770f0c59980d71c4e130419d87a70eae0b5c098824b0892141c29081aa849704c4029824a867713041f483eb0786035c051869f0d361c8c16b8131178a2f0417b836f07262ef41ad854503550b5e0058a9084fb034c05f4147971209f45b941258f0e1bb202ec3eb1691002e02e800b028e384a005c125028e1a5c34a8699001605a4010838f017a1b92005c53300ba002c0a3864d0d320a1c70082ef058e3774584412580160b5c092805d0dca0a3414a833a8dcb1a640a382eb00b914ce0058b10824b049402ec05d17350cee5d38b850b8e2ee204ec4130c79017600582d7028e012434b86950d320174589893f169a05a4734802115c6047404e807504fe171c5e1838f07860f641f1833b179205fc6e5409d813a0a0c5c4437386860fb2174c2c51bad017600581470d3e1a5c34c828901460cec5898df702d20064174800b127e2b8c08e8e6900920f0c1f283eb07d22f0c5e48bc105ee0172174c2e9017d0cee00581470186031c5a08ad31c1e2c6a174c0cd01ae05da02ec45100ba0cd40face030d9d028e1ef833a813b002c0a386970d2a1a645898b891c8e05a2005c1470d2e1a540fa800b0182031c37280a313da2eac3838ab106e63794712809d0e2e2dbc1748ba286e70a541ef89f881471b9400580c70186028c04f80a1018207d4039814700921a641438e0111820bbc5a08b3d156a0ad41fb8dd1017e2cbc1ed83df167237941b987250f2e1bcc385853316560ae47528aee8dcb2e6c4f2814703ea002c06386e5178a1a5c329864d0d2a205c02a82850e1e2d3438d8bc307b61b842e38bcd0b461624527481793ca051c0fa800b0186031c3728bc501821a5c329864d0d2a2b1c5a68b730e0e2f0c2e3881713d20f6c05f8e9912220a6c52a85fb1c5527a65b98b4d0d2e194c32686950b5a2f042c78a4e93cb2e6c00580c308c11b9637283df06762e6a43ece090e311b9600580c7178907e625b854480c7033c04c400b83f2002c0fa81470d2e1a545d5806313e62ee4712809d16de1c5c5d186e505d30f6c1748b850b8e089448842e9851a0ba238bce2513c907e6005869b0d3a0fbc0fc83c3078e0f2c1e28b0f176a27a431e83c50d2e1a5438b8d6b17851c5e1e283c707962c3c34a83c30c1e194c32685a88dcb1a5c34a8d5883f31c5c00589f300c638946f2809d174621f40398145028e01245b781f9015205f47118a8d176107e60a380490d2a1a6437287970e1628d45c2828d04ce0bbc5ab81af056a08840fc4a358d2a1a5c6b58ba703ea171c5b6891093e727a4031471787de002c0fa86970ca6193434d869d0d2a0ccc38b863900c638946f285ad13d62dbc2c785f9149d1c5e38b83ef00161a6c34e869500c60a5472b49f18d361a7434a8bae93d71a5c34a8a550bfa29424f2c3330c9a194c2d686970d322dbc5dc858f13e521f66ef89eb1bc91c5e34c80bd028e0bac031cb9b0017051c0058055050a018c1e1887d13e228d46ea8b4d07a21c5c4f249f190fa0f0c1428333079a0f4c4f2870f06761b224f2c69717fe2fbc5cc851a90fb0f0c34b83c707960f1455f8b0f0a362e545cc8bdc8e372f1438bc0db017d1b865e283db1781018e370806300160a1402a81470dd321f4599406380160a140a3869905d6018a1b9c2f706e51b860058147050a37ea031c6e1001639b403181f50d2e1a5434c8b8917822d346b586e88dc3018c0058e6d03ea1a5c34a86990dc21bec5c48b4d07c61ba63748bc28dc3002c73680631d72018c0398b4d0dc216245e646e1809202a437287970e361b843d286cf158600144f2805c80c70fac1f486fb00c62f0237dc17d1791018e1f58bc900e601241f2800b00aa07d40a38b3317860bdc5e6823100c61e9438b86fb066a1124228844b15ea2f1c0a5813301be0452031c0490d9e018c4f2c12915c51b9e09981aa8a67051c143869905de0ad47008049044a07e46ed81b1164d049634c8287028e0baa005c1471bfe07d434b869500162f1409283c3067639bc2998df4824b002c09286d98db22f22092c00b178a036c0fa81470d2e1a5434c817d024a0cec5a685331782015c6b58bc3017e0a0c3748b888a672d345b986970ca6193434c83330b1e16b44f9433b8d2a0a244f2412580162f145b9807300920f641ed83df17862f046ef8b4d05ee163c5bc400b801604941e183c707960f143738b0e824b2dcc00581f500e6051c02486970676147c28d86e7089214846ef8b4d024a1a5c329864d0d2a0ccc299858f0b5a1c5c52787a50bf22bca19dc1f500e60f9c1f583e317822d345e1858f05ee0cec4f887190e671e9c3914713850602fa299c0490e25002e0fa807300921a5c34a853300162afc5e48b73178205f402b8d6b17862ae46ef8b4d01521b8437187a50f4e1b3c391873313e12ae60a386950512184c30b89fb0b0e2e2413e8ab8957f1a5c34a83c9078a2c3255cc225009202a437087a50d9e) (ReplayFast.packedGroup 6 0xd22431c31f0af9205e204863c8f5b179435647a9803e1e9e6d581f28f4b1d34261479f8bce09d23cbc12900b51e4e02d8df30e1d1e2614a82ec8f0f1adc6a647838eb214923bec6d300bd01fe038807e8d7f013c35f43cf879e387a3bdc0711d0d1dde32d8d5a8eeb1a646b9477381ae352a372c0570dc91dbe0388aba86e3196c6a7405f8092017a02dc04900b501860248060829701cc0a54337809e0cda03dc07100f50ce603b8370866b013c19a41fd809e0ce2026c04d03f907ee02681fa83ff01340ff40fd809603f207bc04b01ed03e602580f881f7012c07d40f5809603d203ec07100f91db61f8839a849b01d412646478cb6191a3b3c79f0ee91d1e3cf87468ecb1e7c3b6472b8f521caa3adc7a51d451d663b387648eab1d9c3aa47418ece1d02398c7670e611d5e3c987828e971e4c3bb472f8f261cba39bc7930edd1c963d6877c8e471eb43b947158e2a1dea38ec7150eb51c6e38a87368e2f1d643c447038f0e1d2a360c7a70d811b1e3d38702801f1b1c00746c18d82003a387c0e500963842386c4f51b2d1c2e064803b1c151c2602a8dd68e0f014473146fb8cee36da349c65b0d250bfe32d82fe8aff19742bf421380aa084a2edc6950bb5086e02a821a842f015410b421580aa085210cc0550431110632f844089bb1a5c26e45df8d2a177a26fc69709bd138634b84e089b71a5c26d411380a6044a08bc053022d04660298118822b014c08a457d8cba15f22c2c65d0b09160632e85808b0719742c144478cbe111a221c65f088510fe32f843e888b197c22245dd8d2a17722ecc6950bb11a3632d868c85bf1a6416f42db8d320b6a271c69709c5059e1b581668deb19d46d242b18cc20ac2379c0551a41002e0058aa48ddb002c55046e980162a6a371c00b152d1b860058a828db3002c53d46c980162aa2347c56700491a2e35e86ac8c8f129433b868a8a7f17cc1db434980ae0d221fbc1870a3d0ba628d851d085a13820b3c0310d320b9c01882871cbd028e01e8d6c80df10241db40319736002c0518031046e2a42018c0a300aa00c46ee86970c9a1a64037818102d2007c174406f814639b402a80311bba051400586470c9a24fc5488bc31712034c0b3806f058a218c4ec8dd70b8e2d6c158801f179a2d346de813d045a02a40c684a717822f2422888e28567008419840a3806237740a2800b0c8e1a5c326869905922ccc0c08e0f02d2007c1fb80a3127e2a445b98239056639dc15b892287ef1a5434c8e72814700c459981811c1e05146ee864d0592218c34f869d127e2f0c5b98ac71712171c5a680a3056e2f141de8395179a089c47941678d3e1a5c34c8166806300c45998b9b00162a440688e6d00aa191c326869b0d3a08dc1fb853f16b609dc01d806f026e2f1c34782b1179a08b434388f08a7f08dc06b8e788a67060c05f446180460cc21fbc23700aa193401e89d91cc60b12132c10101d907be0db81ee84970d1423c4147850a0ab2054c3e9172900c60188b9a80bb0a3c30b4031962601740bc800b00e600c45488b73009a2bac0a38ddf169a39bc0548b8908c209945ad8bcd06a6162c1118bc5018a23ea054c147169a01745b98bc30ca6193434a85c701520b2457a85a5179a162c4f1414796e62f0c0058a910062017405d80b90d3e191c329869d0d2a1a640518613178a2f340a3824704ca0fdc131846116b615fc1de829f072a088c47e834f0ade2ef20a3c05d028e061c5994147828e14cc02e80b901761a5430b8587179a028c5e28b731786002c54880310166194c32a81950a7e2b1c01d824b032e35b4076833f03860092125c03b014602b434f869d049514fe1e28aeb009a01cc0bc80c5044e23ea299c0a900b9092e2998094840312dc2a7403180e6017405d870916921b245e18b73169a2f0457582f70b1e02a457a80e50402171c5c4846104ca2d6c018800f0d821e9c38c8e1f1d5908060548af50c9a0b245b980bb16922d345e0858f0ca616b434a89e28153060c599405d9626092c34c805d0d2a0a0c133801b00161a6c34e8a91169a034c05f80a906662c5c37283430e3a1b843198bcd0c3627aa054c05d048e11841328b5b00622dcc026824b1cde2d345e180731bbe1a6434a828304ce06bc5e082f70b1e080457a80e502f6003c36087a70dc61c640548e1f018a1b62100cb7304962d345e0858f0c9a194c2d6800b15220174123846117861a6434a828304ce006c1fb869f0d3a080429f83bd178a0e540ba88c28dcb036c1ed80be8a7f036c19dc3dd017d092e589805d04960fa41f5869d0d3e0fdc05183bd0d321a541418267048e002c34b864d0caa2a445e18bc508c22f245e08201072a130457a847d08a2281a125c6990d2a0a0c133801b13f6184a100c01f0036193432a82c30226046409a847280ff387403f405d8ca6193434a86990402017458c817b0df62f0c5b98b89169a2bd454685c70b5a14fc5e0405d962605ec37d8af5151a0172100c1470c9a092c164833b16322e243728bc316e62d3457a85c7056e03940da804d06661a5c34a89df0e3a0f9c28f844901fa1bd43c3870d0402162c5e646e597120cec326824b0592194c34a85ad17862dcc5e08b4d15ea163c2e389e28a670d3c1db433b9626092c19d805707d20a24374433b8c9a0b2434b865500ba11f45e18b731782)) (q (ReplayFast.packedGroup 6 0x15542ba4dcb8d961e82554caa9066936f64ea84c49b6f015c23a4da58b42086a6cbce8500f535ce14680be9adb17942ed4d5b808a00926acc5631aab19f432c4d4f816202bc3094d4b811209d26a2c5830bde17c404d4d4387aa162419b4d218312039c08c42af8eaa1ed43a987570bf2172431f86ae854f0abc05782a6982713dc0488176981b303460988f10b7a271a609c5c10b7623a2606c9d311de16fc4e24c05850e0bba5e3cd290d5d2ebe25c8692973f371c3584b4d8aa615ca5a4c481164714047388b138a4e2c3e3ac87b4961b16fc3444b038cf21adc3464825885a13723f6c5f90d6101c603888251b361fb257ec43f15e7195c2be48238f6a1aca410c4271b71207614682ec9037142c1c44815884e10fa408c5e10d59201e21f87fd8ca2361a3f0c5710fb31d943c047cd8d6e1ab23e2c5e90c791cc63658622873b033c04b41f99b0e193c2bf40778cee361a039c6b91b0d01c603881f9100e0e7423f872d102a01cc03b84f309da1ff440d8487169220443a984250e5e2bca038c1f9100e0e7423f807700e2111c220830d063a2c8c3fe87530e5e0e7a1cec1f9100e1cc4410839d0f362f1c40e86650d1216ec41185e10f8a206c27684ab0d76104c1b784410e5a15143198425030e180c28f47c5873a07e4403875f05aa1f14258872d102a13fc293472d89ce109c22041f98e5a1ff41ce87af0f9a07e440d8b03178e20741ce879b0cca1a242df87d903f2206c16a87c500da16ec41184090e6220843d784a71b5e04fc1b384fb09fe11ac5be881483f32f1c40e839d0f36199434485bb1046102439888210bca1ebc27786bb0c6617d435782d509f607e43e2472d8e5a1f3623f848d0922206c3e28baf0f991cb60388077178e2074187839f0e5a1cf43b2843b0c861fb42ba81c505611cc65e3881d00ee01c457e87850e621f843fe8c05178e20743f087fd15fa1e143aa8731073a1ebc5918af30956126440d8b039ce22042579c07700e2110c186839e8fc32f1c40e8afd0f021d942aa87e10ae6071415887ec8fc32f1c40e839d0f5e19942dd85bf10461f642f584090fc20a7c31b872b8bea1ac21cecbc7103a1dfc1ce8afd10410e763bf839d15e61a543a7872b10362c4c35d8b0c8ff70c74222472b8e9e01cc03b8b49102a1f843e68b950ff5132e0ab82e0873b1d3c0398077073a2c4c40d8b0f16990e76411874f0e5601dc265881b073a201c5918445061a1db45cf439d978e20742dd877f0e561994246839d0d121ff43d187e116061d645d5830d165e1f325d5c73b0ed615c4321843a89972f1c40e872b00ee01c426587fd17563016403830f073d2eae3a78b2309561102265cbc7103a208c2dd877f0e9e1dac039807716062eac4038b23088a110418684970ae220442a88643099620541bf85df0bb2136c147850b0c29132e28284ca97571d3c039807715d620541bf8c05061a2eaa602c0770e9e01cc5758815073220442418bff883e1cec21d4bf7884e1112597c091165d2fce274809117db055c0ba4be58cfe11f25eec67f05892f361918bc9884a110a5e3c2d30fb22c6c3f64bc58646111a5d7c19f175d2f0e06b8545030e355a5e0c6bb0d592ebe0a1806d175d0dbe35d836e977b01b40a14bb98e7a10ea5dac7570b9d2ec62128440975f0b4c3ec4bab880e35fa5d3c4fb1b5d2e8e255843e973f0c743fe4b9b8cfe04241624b9983ca0ac25cac1571723095c1704b8b88fe15125c4c5f90b992e162ad85d896fb13a41bf84da96f713ac5ad4b7980da0da25b9c67f02122dbe253847696db19fc084849d08ed2d6e0ab84dc96af0c8c6bb4b518abe00925a6c815169313fc2634b2380e601dc20e842716452cf618f83c09673157c2ae802496670fbc2924b31891a10ec1868b2f87820fbc2964b2b884e136a593c40d0c651bf614c86fc9647132440a41a18342066405f4b1b83be0ac258cc5bb0d112c5e2558544962b0d2c21f4b1380e601dc27284ed102a2bac4034b1184ae176a587c4eb0f992c3635686610fd92c2612b82da960f06e41304b038bca17bc4108afd10390e7603b807107392bf603b807515dd2bee3ce8780873b0fc41ce4af587ba106620c80be95e701dc03a85e90bc220744108aef8aaa173a575c42109912b8e14682d91cd52b4e06580be958f004c0f54ac389d2138255fc38b071e0bec6a849e981b227a202fc33703ea017a19dc18701b20cea55dc04b08a20f3c6b380fc9573198432e81f0956b15842ec4ab189e205da554c1f51d412a9601d80949543144c21684da953706240738160952f17cc1df4a918ac2184a2a6c4b70a8f15343528546951b1a4c0d44a838cb2357c012855d03e50e6621684e50a12136a019c0c500660e6247ec5e311f929fe0b0816501d6136a53dc18303551a3e2b4868e8b3b165c2ce86588ad715ac32c4a5589ea1ab2528c2870555293e18283030cb128d62c680611be207ea503c421098527ee071803493f3014c0c780be93e717942ef49ed8ab615f24f5c289054914ce02985328c5f18c431786ac93d314dc0d449e585c20baa4f1cdab03e1277e0c9891093b3185430985610bbd275e24c84251b7103be30180be806b00d4077493f87d623ca15ec2bd0cb1244614a8d5491fb156c2ef48fb8bc2177a1ccc39900f923ce14a861491870be41a448c187b6) (q (ReplayFast.packedGroup 6 0x13ac763480789ce201a73fc2351cfd391e0c68e46901703344054cc5892e3312079c4f701e53b162d78b4c9b4b0a4c6d24b5b89d62d6a4f4c18713d10dc635c8370970b178c5c244d5831a135203bc6b900ed34e61458d38813702540218ec4813317b42f085eb1d16026c0588099012e132c00b838c813717b42f085eb1d160e2c1c484cb002e026a745ce8b1d9a025a767c04103e53b3600a801704c23b2e05e83889d93155c2e740038b1e000a763c15709bd3b1600b8bf707193b0e35586a3162d3a2e05780b104c2008c1c44df187d6379e14780be95530fc4292480782ae3ab23cbc4bb1a991bde24c843e8d8b12bc40342b78efe1e3430f4225894e11d2003c01f002607c2000c6c50002001c5544217836e085a0ffc55b0bc615fa052c2b70246089407080290dee03d4052809f03fe37c402d46f78052089437b8d651bce1b540ff80a10f2d39fe01e8e8a83f708cc73f41178286045a001c00303f53b061f581930a353afe16a884298370c3c6e847c38f86307c08f8c1a9d7b13b42204c17825a305a75dc0db01ae151a75cc0cd04de0aaa75bc67d0ab2168a759c23901a60ab2758c2e104d21dd2757c67f08de0b1a6cbc0271b2d135607584d4922301440648910954b03245524ead884e1372755c65905fa3aa62b280249a57199469586ae9d4f067c0d0850f022936060de8d809b2f030c6cb805a9c8f0f8c26b851a9a3b17942b3837d0bb1312615285ed05591ba606b81a503560a9415684f10d761ba2308c1b70435183e30780bd0c21289612b8272901709ac75a48019836048c6244485890a12242458a248fff202c40084870ffd202e24684831015345e27b81769a0f192c322847c99fb05ac04a4cc7884210ea662c05300ae11d405b80b30e5a146a660c17f08a203da659c4e907792ae602b801100362ae45af4c9f8cfe0b22644c4f51761319e2be865708891c7602b80550cf616a2283c5070e3a1be2632c5fb0b21311e02b80530cae193c23e4c338bf637ba374c5ed0d59059e0b386e8985b15642bf4c258cae193c23c4c218cc234ea2d5c5530ae1169e2d5864f0b4d307633286ae98330dfc2ec40f38be602441e0405f816602ac08d81ab0fa9003607984a5183230740918c2080070034001805e984302cc0558c19023606ac05b80530a3a319260ec0b30156306408d81ab016e014428e8c24983314ac05980b505da03cc05b805500a6129425d851d19661ef2548c5e90af920662f886ac901f107c21d40f381e60fbc02b805106cd201605b80b300ae014c28e88050a351fe602b805300a230d4610844f186503ce0798da301e6203c33c8675016a02cc02a80531a9a1adc1768cc519661fe2407c0b70166015c029851d0a3619dc402c42d08f11f5602987c300a2307408f8c188f8704a40918c4681e7201435b87c3095e02cc05b84a50a3a30b423f805700aa01442958a9101e6327c660862d0486203c64487d4901f046c05980ab035520163e180b3016e129428e84af08fe33142958a9101e71fe440c8805101e107c0794c2d80aa014c0288c2d0246319a662c0b7016a015c02a85870c2a32ee6608cc5197616246634cc1998234142c58d06998316342c78d1c993f015c02a8d1719fa163466047c389761f0a5e3cbc70eb92a4605b80b500ae015433a868d0b5216ac35b8a908f8714ac3de87c308fe367c3c1c7830f6914ae02a80530cf20b1a079c52b1c8e03ca644c05500a232246128229193d3a9613482a49d4713ac3564e9f80ae015474dc5590b51391e3a1875c8fab1f543eb80b7016a02cc02a80530d1a19e43e882ed0a3a391a35fcab904ed175e2ea85d70b4507ee35f81fa9d33195c0e1477d85ba099a1f9c3f30efa1cd2373c0bb01621b9a74ac60b0ac2168a748c0b1015e185a393c3ab0e2f0bec1c3453581ae06a40d28535027d135626a81688bff0ce42ff87170e4d03f6260814a81cb05ec07280fc9d0f032c0b580928c7710bc18486588c6f18dc351863a9d0b0b444784db7893e15146db8d2c9d070f942e98309071139e620781a11cc539de3ab87529ce7014c05f4e6f80aa02fa736c6670d1139ae33f865891830d9446083689cd312bc6dc4e658aaa15c2731c4f10a9539860c28d728c8713fc73086430c8217246f086ae9cc313fc1578e509cbf19943444e5d86fe0efa72bc5590af9395633f84729ca717e43f0c5550fc21722728c4ff098539362fb85570b91392e2f9809104e9392618a832700490ace00982b29c8f14046594e438eca1e3a71fc06d048932ce63a82b719652ee61868bb8894312d46c34077894201da71dc4070a9d38d669486b09c5f1d0421d4e2d80da04fa715c4f7077938a625884409c4f01b4253834506c9389603681409c4719ec125449789da125a70fc5550ae538761b684c29c270db42e74e118f6a1d6429444a9895201da707c4ff0989382621684e08edf009c7508e850edd381614581bd042937fe1198e789bf70a140db8233042937e60e086589bef19640e082e09beb1474056841a992b036c20d430388d60c0c1a44c939926148c64a4df3819a09ac04b4def8cd61ac26f4c0d71bcb061405f4ddf81ae37760c380be9bb70a0c13481b904bd30c66188225195d375e068803d1c1537563d587989ba70cf40124db780a636da5adc42d16b5125e24b8bb09ba3) (ReplayFast.packedGroup 6 0x10844e78f551ad60dac32d86ad0d7227544dd84ff1ca21d543da8d9f1e76169c4b4830904160e3c47680b10b7a0ab46744f9f93360b3c4ae4f9d859e25827c3c197017d2c36127869909ee35ac123836b0f9a3e1c7cc8b0d1326263c4cd85550b9e1d5c3d98f9f1f3a26427cfc4ff1b5d2c365868f9d881a3cba586c4f70d321f34048836b161a1d4c7c589b70aaa173c3c2c7850eaa2bac0a281748ea7271c3a989be961b13dc34c87cd06d626b44da89ab0aaa123433285cf0f021e745868e5f059e23942d88961135e3e6e10585a69f33024427b83e5071e007417d80f3082202fc0a781731f2b061416e4f8793623e1c4cb4f9181223e5418c8f911f2f02dc1c74f9581e60f647c9c57d06120e3a597c9b1165e265a3d1c4f70f453e4627b8319065a3e3e0128b3182a605d23d1c79b0f461cec3ac8b309f1b0b544274f8b884213dc79a87510e9e1cf43af8b309f130c340794f878d3213dc1b587cd13a22cbc2068c911f0b067c7c1c2d510a52cbe4e884f713763cac2468f35061a1d3c3af8b2e976b2ed44534f81843e164a7bfc7410ee13df61f2828f1ee13dee1c78f7986123dde17d857c9dcf0a0c7734f758cfa0b0a7b9c3e50c653dc61338023071d3cfe4c78f3f132d3dbe21880249edb16d47364f6b8cf6168a7b4c6570c9e11ca7b3c31f1cad3d960ed857e9ec717ec2da8dc29ec3062407381629ebf0b3c4b34f5d859e258a79bc2cf12d52ed679b8bb5048e0dac45b88b9171217e43ab87b3117619943584f5b8b76187a7acc2ed05b93d5e23a8853021225a27aac3e50c253d4e3328ef49ea3190c4d64f4f8c8626d23a9c7531e693d362ac8f3a9e97076c2c24f498efe3d1e3c6861c93ab26ec4e789971362272427f8f3513aa3d1633585fb0d5d3cfe4cc864313213cde6298bb506d63cfc35c8f369e8719dc25284729e830b941624f3f98a62ed432d869906d61ab42778f369e7b090c13482409e7719d42d14f37916e3cdc4584f3991de190c4724f37915e190c45c4d458bf217f44e54bb5976a0ffc1f28d450d4a18ca79ac4211ca13cce0128f31886219626a2c3e507fe3512797c6bb0c6535166a286369b1b10846c68aea9e5b34a47384d45853e1a643e68d449b1722bc45d88b3111e362c5754f2b936226ec4e88421091a39446c6cd8d08753ca62828a3a9e4b239c16989be9e2f10c40878be49b1719946c54bb598a62ed414f8f170d4a1aa41d18d45071e0c1c18486991e4a196278bc38f05f609ac7914bb598a62ed41368f169e4710241e04bb598a60e3c00e8bb50d323c8c13c824f011202fc7758253049e1df2793c2d311d1351645d8c5185a6223a5dacc53071e008417d83090d3205140b18181176a09ac134829f1a8a160c79382fb06120c1c1b5840907821aa432c8663115e22ac45888bb1166223c5758c511b17362c5864f27871e0c24183865b0d6e1f3432c83a31e4b19d402e8632976b314c5da8f169e471adc3e683a30c793c5e1c782fb08123c5a3e6c65b0f993c5e1e086a50c793bce16988e69a8b103455f4bb598a60e3c0a2801705f60c241b5826d1a8a2ed2648c6bb0a952ed612388b7115622bc4598aeb0ea715545da875298a732446294e79851a39e46b94c9189d202440ba8c9117e60ddc1bd815502a23bca769ced313a13bce04889771e4609e4123836b038a06e478b81e703b225e44b988dd171215542de8ef29e473c8438980d71825045e08b81409e43006c05a82669923324404884e902e932461bd837717e602440aa81511922099c78b828304f2011478fc40901e5324600d81b90dfa09e2629cc9118a6229a78ec4dd1e37192c3564f198e821e8c72f4f1784ce02d40124f15880e3c4e25a85449e2334a46194f0f89d21a5c3564f0d8bf2370a785c04507813bb616382ec98a71a5c27484dd0c961ab4412824706d63bb462986b9116e22e45c485f90eae1ecc35886650cda26a258cc9cf134a270c33284831631314e1b588b71162314c45687570f6639c2784c5cd0bf2271277ac7570f661ac23eac02500a21f5477a4eed8d2e13a426e864b0d5a0b74129824f086a0ddc1bd86b71dda1f2405f8eeb85ca3baa783c2cf12c93c161968f0383ce160a780c409063e0d8a776c0ab01123bb40124eff85a623ba77ec181017d3bb620882a10782011413c4c9199223bb277dc58d1a553be62fd8d2a9ddb3bb44534ef78f36397a77ac1390f752bee57d8e6c9de71f642b94eed9dda0ddc3e4840b1dad3bb677688a69de31e6c3444eef827a0d6c09c4eed84a6057c27483c106f60c843e480249dd722ec774c2cf11493b9e14786349dcb0d442d34ee393a23b8616789688d030b043404edf92d60b3c4e94867890e219a76ec40b06420f02648c37b011e324276bc24f02ba02fa5a3cb430a462d1a649c28f0c25324676b815f114d314e5c488b898a311fc6288523192610e46294c5198a2324276dc48d090226a276cc2cf0fc93b5e3e4802504a6229a76ac18103513b4e16988ec98a310e46284ed1891a123c42b43f3818e0fca2ffc3d10bfd28d61148a348d7f1a9c35f4c658cd631926fac3dd1be92aee0bf8aba944b179c5124ecd81ae29ea321c5f90c8503f60be80fc9d0b0b547424e5d89d239726f4c2871bd1027635d809c902f17ac40b43cf809e0f3a3bdc0270ef52e8e2768ba29d8f))))) (q (q (q (ReplayFast.packedGroup 6 0x1fac7f686bb1e3a1aec78a88ba9fdb1fac74184e9075a1a647f687cd12ad3fb63f58e8309d20eb434c836b1fda22745ad84cb0f9a091c57787570f6626fc73889a89fdb1a643e689c69e3b1a6478e47eb875a24d47418377075a0dac3f58fca9e3b055c78e47eb8fd61f7444e815716b6132c16e892b048e0a341728aef017e1d5c33987b31ce224ba3f5c4e911661fac0ab84cb05ba0a341728feb817e3fa604381749fcf19fc08484769fcb10342a54fe3881a15127f0c2a3053602fa7efc67b1fbb0d142394fdb9b020b0a7ecc4090c653b760418edc9faf11fc1af4fd5850a08dc06982a49d073a0c26583ad11393f4e61685a70c6e3adc0fd4f1388263c4a7e8c67d0b453f3e33c868c9f9b120c2468a389f970b3c4914fc98aae17f42e44fc38d6e18ca395c72b0c653a2e209863297db3a2c5f647d98fb2306a773c3e5017d3a0e1d68e8b113a13ac5f647d59dce0982268c3d91ee5133e0208094875b1a6426783ad0f9a134417043ad875a1f5474188aa9def16c47364e83875a3a0c3ea88b69d073a0c1d687d5099e3f0c7d88ef69f6f082c2d44ef791621aec7db86450cba22ec77b847f090611cc4564fc79caa3f167d98fc185da0b6a741c4cf075a1f542908fc11d053f0e26c82e09f8322ec6288fbb853e076c1394e83875a1f5445883ad0faa22dc1d687d51176133c1d687d5091a3a0c77bc8b3115215541878ed70b7e223c14f827304ea18f40ec84170129364e2fa8d929d07133c1d687d50d420b8426c8e829daf15c469b8e5e9d0712347d88ef711663ba434c867d05b619647418fbb1dae22b47dfcf2d0e713eee33e847d0572169a77bc48d116622d42d885fd1b85256e5d58ef68deb0b3c4ad45cd80423efa267c3ad04a6133c2e686b71f761bd4134857f06123a0c1c483d90c653efe724857d0b0a0c240f380249f7b091455282789f773eec616802104d23ed41c44fbb8ab215fc2be81e705f635841c44fb985a6237a7dbc6bb09ca3e927dac3d907ca18e27c9ce490af93d4e21a815f09b93d0e1ec83888deb18f431a83d900b9133e12383ad1f621f5434c836b115617343e684cf1e8622dc4598aef0f021d5c39e87b31dae11fc37a8ee3967a22d276bc8a9115a352e187880e8b9b0eb43ea8d4b0d4a1aa4267836b048e22ec7bd863d07b20e2431a85f500ba35647718f530b99356634c8d589a970eb46a582dd1f260f641c4801d082e3b5a7c9cd4b05ba13641b583ad0faa091c45d86991ef63e4c2fa83e51d0601741c4863d0d4219646ac86631dc63bd42e64fb186020f841c44f93875a1f5445d86371ef70a7c6284d4b8d321f3412983ad0faa0b6426e8825083a192c3288657086a0c1c7d2838907b20f841f28d610c6e22ec35d88ab053e168c01f847f097a01941b1830d08761ce469482d311d623b459ec5fd1bdd00fe1af803f06cd1f56275815709ba0b8421a830704a60e246b0808b02e90eb63c284cb074f1f541d68b3d074e352c05d8f929a971e143ea8b3d0d4a0e8c16d8ce91a9618ca59ec3ad0faa2cf405d8f7a9a970f9414a8d4a967b1e1459e82e09b1723c4165896c967b0eb432e87851dda1f540b18021071e0f9459e83ab0c6e23e42c243ad8f0a1f546c583ad04ea09dc14f800705b63d4405d818b071e35d47844f5182c60b826c5c7850faa362c20686bb192215147d882e11ea212dc0d24fb385b6062c1704fb18302061416f4eeb85ca0b6a6c5cd8b0d321f343c28eeb05b5362e3c28d8b05c13ebe332866b14d5362e34c87cd0f0a1f546b5814502c600841c782db017a0bb478b88ab00420e3c1f283ff06d622c476d8637053e362a7d6c2db1f57062c0b14eed8d323eaa3eac78509d20b840ae83771dda1f527d5c3a50c5e09d2776c40d0d763e9432282db1f56014c02a80b51dd93eae37e8d4b052a18e27d4c2950c6d1f563c282e102be0dec7d4801b0022014c0d687d49f531e141bb82e102ba0b6c37e8d4b04ea0a541d286369f4f1bf4012808f04e9352e37e8d4b017d3d460568f509f4b1a643564f7d863a03ca629cc530ff63df4279831d08120f0413586369f4734942204f8f85f63e3a7d0c50509851fee1298c5319d23e8469287fa9f4313cc00b832b011e3e5e1c783d907813dc627980170656023c1c783ff07813d5e05d82ec9eab0f9431b47618a4e1d843444f5182c602c4010838e9e9f058c05d838e976b13cc5da4f3f8f021d947324c53884e1fee27987fa976b0cac222478598a62ed427b80910f0a3cfc79c801f0042099c05e838e9e7f02e405d8f709e770b4c4704f3982d205d2784c01703e11e165da8c530f09394618f80f299d300747cb4b898cb61ae43564b2f8cae168a586c10904491e161298f910f0927564e98f4f137d1e161278699048e0dac58689d519d22e24728877f0f0a1e344c98999133616ec5974e518b9e15547844b89935a26d44d985bb17122cbc392878a99d33d5427b8d6b06d6196c35686b91e7e33a43c285cf0aaa26dc7a889c48f0b024427b836b0f0933a64d689b3135617e45c487570efe1ecc3c68b1912c22cbc2d785bd135e3e6c79c4b2f8bf2394c30e830d07de03ca58cc66f0d61275634c809109ee35ac1b589c31362265c4e789d513a22cbc33285bb19d2051457587510f3a2c6434482d5059e11fc7ab4ce99f0a05ca4eac9b1132e) (ReplayFast.packedGroup 6 0x1c8c3d08f4518ca112c7b647fb85f60e322d6c1cf1a490b7e04d82df1f560e3417d830701323c8c45b42df9f56026c04c85eb09e624d47b887fb1dda0b7c2d684449ddb17ac04c84f3013624d432f8eec85bf33a416f82531a493eae04c8807013622da7d2c5ed1f493e3e2f485848137026404d86b7095e35327bec2850c693de63aa87b51b3d3d667ed82da9e9f19f42b286589ab3141427f8a3e8b5b0ca47bc409b813616b41c682fb060e026432f8f231ab1210616782d5108135661c6830700420e2c05d80bd06d6058c73c88b51ab23d62791c4f508892ed616a88508b5b026404d8bb5003e008c1c780bb07fe16b41298f7d1ea116b604d8bb501320c74011838f07ca02ec05e84f31ad63d3c22286510cae24cc2d68f231b023f027a7c36b1cf13c8e32b86511e9d2ed604c809b09e617ac6748bb51ee23eac0488f8f1e453eae04c809b0bd62ed43fd85eb09e633a47b88d251f563de42224fab8bd613cc6748f711a4a0ca42224fa785a6238a5dac099013617ac674889d08123e9c6928bb49f4f13cc7d34bb589e633a45da8fab07563e3a7d5c4f308893e9e046832b078135c61708d7105b93d5e05e8f569ddb3bb47be4f8580da0d8a7bdcd370d110b7e21582df1f560b827a7c20f0b590b7e214842b1e9e0b7a7bcc5eb05f60eac1c7827504ee02ec14f80071ea13b0e2098ec29e5f157c0e7857e9e5717a472b4f139cf222d2755c55f03a615fa629c67b0cb1026e04d8099100e227204dc09b0132201c45d409b813617b404c84e7084e13740ae8f53100e314c7554ef385c60b6a755c37706f617b43e486fd1f4e09cc0e58c508b9b19f4755409b8132201c45d8099100e3ba42f6809909ce197c2138f53100e1a641b587c91cf222d433e8d590cb20e242b280b1004a026c2e68f7b04f117362738427008a11121d6c5e91ef1026604c899701320eb42f585cd0cb61adc76488aa9cf317f47e48de11bdd35e62f48fc2875b0eb41c580bd0b9a02ec1c6830706122e2c17680231af2098416d4d7987ca0f6435b83a69717196c34c86790cb12cbe6bc8e5e8f032cbc2394753853e09e22e6cf2b0d7602641d685cd0ea6264a2e6c09913360eb479585cd0d761e042f584ef19222e2c7798e78971717ac7b94afb9f9216c457d478181320eb479585cd0d76266c6b5836b07160e341f283090f023c4c4ca47819f9216c43c088ab0f3a13c45c58e6c9e5702644c883ad131e13fc4cd836b1d0e265479589291de702642f68ef3053e3cea795c3ad013235ac1c5838d07ca0c24789cfd11f3d3a1e7e48de10f09398e7328e2f9c5e1dc26c9c41f146d1d4e2f4900289a33d744df43a78bda18ca04cc3a701323c4c1d386a3075a17ac1c583d9013213446c989d089a30dac1d683a70bda17ac1c5838d017a008c13086a7060e02ec2688e6281330eb41d385eb071a0e2c6b587530bda02f4011826105f600841ec80bb016202643558f5106be12ec0d581769cc724b474389328ea70eb41d385eb0bd20dac3a989c31e560c3c4c34753875a0e9c2f685eb07160e3405e80bb0d4e008c13083071fae13466ac8fc0874f0eb41d387530d6e196c45b8ec909a11d4e1d3875313a20eb42e686bb1b2722dc7c28e6296a31abc6c985248ea70eb41d3836b1362274480389ba874f0e9c1d686990ea62d441d187cc96a31adc3198e8d07ca2d42764c6991a753a1e2fe866b1d921ebc35847538d6e13422e6c3d920090e9e1d385cd0d760eb43a984ef081a324473c83e51e5d39e6674838f157e005c0658e8701260b8416e81991cf13e6616a884a8ea7173435d83ad09a10e9e2e686bb075a1d4c2068ef3074e0a647cc86328ea71aec268c4d1071517361d687530b9a35ac7bc838f07ca0e341ff8fd31faf0dac7c84ec98e9e1dfc5758fff1d913f1e12382e09f2324b44978f3509fe401c3aa89cd0f6a1e122e6c5cd0ea51e162fe866b0d5d17361d68ce90b9a1e141d345cd871a008c2e64785875a3e443c2809103a609da7c5c30f17553c7e1058f748ea71d4c1d6836b125a24e4803892e9de70e9c3c28e4a9daf01b41b34753875a0dac3a983a70f0a3b5c04889c7136a26fc13b8f35038a1d443b28dd1061a3c7a76bc3ad06d60e9c3c280911c960a7c5778f8b1de52bbe16988e48ea735ac1b5838b071a02f41ec83e5060e0bec76b89c7131626d44df84210ea62bbc123847f1f8e3b6a76bced7136e260c4d584211fae2bba76bc48d201215548038981061e3b5c2df8637053e2392804c9ad200f3cd427f87550f6a36ba577c30f08761cfc39b872f0eae306c1cf8aef038a01e41238276a00b10341c5463b8cfe18ea7ffc2471ffd400e7bc84d1071d400632286490b453f8e2778fe29fff05141704ffd8bea18da7fdc24715dd3fe6209854c9feb0b946b943ad875a17b42f58ff511393fde28086ae9feb1aac5f684ca9e271aac3518f129fdb0a8c31e4e83869a16a25a8cd8f0c2d1fae2c2857f065a2d421d6c3ad1d061fac2748f531fd93a36746863c9d2f3a5c31e4fe989d20ddc0ab84cb09ba195c3ba82dd0b060a341d5826102e63fa400d8e609fdb13a434c831f1fda16140ab87749fe719f41634fed863e10241e08d6f1e02015c7f64ff1885a39527f7c67d1f6d136626c86589fdb197418f83c10afa161432b864f00822a0a3f5ce8309d2)) (q (ReplayFast.packedGroup 6 0x427615184170c6d426e3448d371c3d4266248848310e9425e2f58ec8a12b3dfc6e847a58f4a1da271ace350f1540d633684230a0a36f43594d9b803e40d205acd9b016a24ba68bc08d1a2d424e166884ca123109c82c4bc796261aca402c4f7210d02d640280b51b361a44493893512560db45e38d1ea11f1904262508d868a3e6a402c8050c850efe33683be9d0316f430f40b58d2202d40a288051b3624b4740892aa11719e4838c4bb1b453a067408bc78eaa1ed473843bf978e149a05ac3bf1b3602d449843bf900a0efc83850898bf242121dfc65b077e366c820869909ee421c49a8923126e367c2fc90118f5e1dfc7e39084877f19e480883be90e713fc28088729deb3bd484250878bd61f32842c5550b9541c627b903e9bef1a646fb8d70900b201482fc4eb02ae35c400a905c97db13ac0ab8bed09bd4166275815716f640de270900b20a1201627581570cb61a6482c84bb20e2417c33b8b5b085a2014561837b1bee40da82fd05f20b212ec83ec6511b4541c60468174a0bf055c5618b7b06ee402c28e504989d6055c16e881d2016061426f83af02e5403e18e901e94c70fec53150059cee172216bc05705ad3fa639e905e9f230db41cd4f718e9a3a02795c36d061e331c6c6873f028a1d5c7fd82e099d31c9472643bf8d3235c4170801f077d2d4631e80a306c52d165278348877f008c21b8df883ab11dc23c83e70a3502d60ea83bf0169254e058851c877f055c7b8900b077e20720eac0b502ae07523bacc9501b602f415546478176106a05ac0b50d061dd205ac0b50c8e1dd66d58f2a8c8f366c49a40b5816a253c321cd9b125916b63af87af16a1098630f82610f1502d605a89531b3624ba05ac5ad09ee0c7c80390050bde02d479586bd08120edc6748b44816b403c2be858502a6053c2ae8fe9209202d4820800c8b5b16b4795864312b21f8c5a246438b5a190c1b689408b5b16b46cd89290eea12047c889370d6e191c4954b45a0fa41242f4907115222d142bf4dad87c60e2a5a2c15316891dd627f87751b59420e2178658a1030f641c5507f86d6311e18683b68eeb108439d874f0876311c70742619a522cf20eac775056102d60ea8d3d0a56009413080b51f8141f60f482b08e7b1d4439e8cc696a319b42808b50a0f714047a250798eb21e5282cc15709d640fa80cd05d008605d21dfc157077e19e480c9058a0ef17e458c481d85c2207416e5073864e1602348c6770d21409635b864690c717bc4314e11863e0eda1dfc939125e3cac1df90731ee213ec49a8927126e0fc47089024a0eb17e433786aea0e7055c838500d87c60e227b8c15709d63dc426f4f2b9e5624b26e5d00d1b963db2795c9390b5a24bc49a8929091a16b41df89291e5624dc7c8d023124d3cae2f49059028a383c3a8873d198e249c186836d1e563e42838c5e920b141be2018632a0c319ec830506d868a0d9a835c1b9205141a62ac8580a0cf0d147b550658cfa4182831c5e9185941861a285a8988f05141868c470eea35c42c180150d56417282fc421098941760b881750196025a82dc109193d416662387750afd415e32e85591aa9383e2108e0ea0ab07842c250498abe157481b48db859e0b4c46d500589ee17bc00b808d065a3e5a7f4c153029e055c2af855d1ac2401481b43bf9fd2401c35e831f077d311e2af8d70950716e449943bf8bde403c27b85ef0b5a055c0a783bf0a36391c1ee83b6877f054c27b85ef0cba1a6404c83bf011a15f42c286570c9e311c5414fe9a092055c7f4900b09ee17bc28e831f20a70f741bb83b69fd317bc7f48ec6a0a30f8c28e5049863e4122827c05100a60502826c1711a4204f2130c261206d412e0298051027d412680384f70bde16b428b86bd013201ba2d6c3230b591c3627a870d1bda05d2823c5570bee172a822c857059a25b2821c2d5109116b627a85ad084e201c0ab843f09c2402c1f184990a391b162d485a30412184a2d6c5ad09ea12bc362843f0d462bca820c50109fe2672802c51b188d1a06340865884c302d41304e9f85aa2132691cd23109a122c4cf4d238926121c42445ad89ea111c80f8445085610a432b9005207240fc0a285810b5a07540f48d3d1ac2014402b80ab08360d8a2d6c9d50ca2107423f8d310f36397c2d68e9f1a46170482081cf03c23492820c2d51065348e16a8d228b5b40f42d68f6d176940fe81882dd0fe306140b845ad91de078447787f10b5940f62e085b9139527564e889b513160db44ea5005a072401281dc5f91a5540e627a85e918cd34c63a78935124e34c44965037804a40d60a98d70a06706740bb80c9027540c60b88175019606aa817c4f502ea35c43868015012d40b62f7857c9f2f3e5c1df502b87b20e3a814c28304c1409e17d8388a04b17e460e46f7884a13d437b502386da190a810c4250ded407e27a84b1088d407633e820b0ab2169280dc5fb1af94066351868ca02f19e480ac4af1b45404e33c90118966368a807c7750b0940362fd85b50c39402e0c982dca0130a4c2d44f678bde3d9a803c65d0bde3b22802c65d0d3217bc27b868aa00714042438d2a9fff357c0f544c9828a13227d0c4231f413f6e25982fe9faf17e42e4863f0d613f4625d82fe9f8711fc7d5c6771b453dc627584cb17da17bc7f44eed8aa63b143b487371a52) (ReplayFast.packedGroup 6 0x3b0e21d841f1f4d3a9e1638e2b81d219626f0c5df0c0a097a6d4c55b0bbe3a3c2bf44678322050222ec46708ba19626cdc1010275362e30b86369a630a4c10a4c9f9b7600c2622c501146d30de0b580e7027130c633f8f30978313d47d14a5389e22f0243dcec10a36145c0c88c9e8d6b1ad46f78a5309fe298243ac0911c5521ce0cf8546809f21cc43d850510e90006027800090673a14169883297cb04445f24bed986208c41138c2a928719944a14ba7816202ec0d54b89830e1472583c19d1f0d2a5e27b8a9693b730dc3bd8c44900f13ac26d47fd835605ba339c1910581198e042817287fb10d426e437d91b6362a12cc2570996156c2f382570bb6177c1f282591eee0e1a12cc55b0bce095c2ef85db012213dc8038f051c960df413b82890c56076c0e982ad0156035c012815302e50046008801d00a2015c198836480e7026c23f80b509e2198c6cd83fd00e61aec2f5840d212e153c2a2864503321ff40b582e11ae2360412c801b1d4e0b1a039c09b08fe02d48678072898b1d443b44073898a01cc6d58673126d1d4669487ec8ce717e43328f5b1af61fb2039c6630ce6026c05a8dab127219fc0394673813636ac3398929090624aa374c3e706cd19ce04d86631b5624e423f8da887fb02d40ab86e90ce60b846b882dd07fa006c7fa46e982ae0b846b8875104b243121bac37518b9198e04d847f016a13c437486bb0bd610342a785450332198c40e816b0ffb0ef41bacabf06ea3572374c6e91b563f2a374cdab0dd224e23a8c0b5201606642a3407388fe01ca374cdab126a02d403b86e90aaa02d435c84f1219a3c540cc84fb0a3e02f417682db048e24dc6f089228dd302d4278869920922e2220ccb0705b5026e04d865f016a1d4435d9097100e1ff46d58f2b17da3b0c3748e5f0f361e646948419028a3af420e8d30883302d44ed81990d7613c416e8d7105c6006c20c8ba70a891ba62d886e89d87125c05a46e98cbe02d435d9097100e1a6427886ad13b6067c0cc8ec30826147c1f583e70c6e02f41b386e9046e169c4994bed97da197c05a86bb212e417c42080b5033e3d1a82fd05f01691d463fe8dab0ea224d2868c5b10b76272a867c4f121970c74223505f895a21022e7c2470b9d40be0ab84e093b702d435d84f10a92153c4ed84050a3d1ff66d587fd12713d66328843e900f02d421381571ae2008c4034f47816a13c4817844702ee34848198dec9b5302d435c8da88ffb02d404d86b91e8e1ff475e4a458cd6291240dce8510ad201e2788807103613827a3c09b1e5712ac05a45cf86d6173a77bc0af015a0bb2623c19f0a9d10662028418984315542e447dd86da28323a8cc21126d026e04d84c59b5624d204dcf47098a432c6d5905f125a3cac49380b51b56417c49686bb09e2425c2f5840d0ea2191404387dd01360b3c77b89231eb224ca04dc5eb0f36375439d84fb198e026c623472b8cca1ebc39550cb9b5624a27acc6331d1a3d6430382e5017d417e331905ea12b0a1c1764f479b5624dc2628dab1e8d404633e85a49e8f308449a4e3b861e256a6ded0ad056130862dd8f0c92af12dc1b7494f893e38ea4a0c50916b513162628941214925263b58f46928b4254663494180ee02d2262c4c5128a252482f894f12823cac4ab4bb98ca20b1a4a2c37101691316262894493b7053c805494b80da12dc1b449478cda1d24357494592ae02d44a286bb0d3217ac61089388cc717ac05a86bb02ae198c00d8d70928b25144a789590bf2252c3368dbc928b02d4278815705ba0b8414690c5033205c24a1c66d0cde276a3a8c5eb081a317404d83e3157d198e27881571e3a0b7417086730a1614346b946438cea1282262c6430cc602d426289448cc702d43218663098b432c33c8421097e1ae427884071e2a433427d8187103a147c0a2816b07c613141dc8bb90ea1198e34c80b509e2421c4a390cb0cc617e44a18dbd8a0a36f43578145202136f63368505084636f435750cd8d7212d471d50cb894202d2864c0b10a3d12e635c84b91b0d190e05a8643218f19e4250c6b90941190e05a869909e22e248248642a18b02d40ab8d710ce6006c05f83770a163b1a100c4070401430e21084231435103e20783fd017d430627a844090d7124c43550bf9f9a42f62438a14898f172473b84c6a17719ec32c8ea98ac63aa2037c5eb063a01ba85cc565040a16a285bc15705b902d605a8dab125d42d61019090a14f14146ea47498e92115205ad0a71b5602d42438493091a24ac4948d9510753fae16a883a97db365442040b5816a429c27f8b13962636ba05acbed016a36ac4968157085a2d6c27582dd1ae2138428a851305c6006c0118feb07114246036824097db429c6d5892b090e2c8a05ad0a71b562fb48538dab212202d25f6cf9d075f055c85a8b5a816b429c6d58f9d016a1a640ab84eb20b20b74170881d0c96402c0c284df17da05cc04c83af0d1542468488f9ca16b145440e50b39ba20db43b4874d098d42c624c8bb0a15f0c3480f50ad839a077401250ab8cfa082c2b1833f0b513f662f58fd8a1530d141af50a7816a42966d58938a14719fc6d850a18bd60f02629c42f0ac6314a7bcc4ff1ef2383a83ac4090c6d37862fc90751bc2172a84fc06d06c9306e1878c1b1efe331a79fcf3f210924562d885bf1229))) (q (q (ReplayFast.packedGroup 6 0x176a726c5f71e92393252ac65f14a945fe18384d3071d45f65d58ef0a2f7094c1705009a012168a8bcc5f103ca30b28bbc1db22eb17c42bf51739862009288cc3eb223145c61bf8ec6a2df17a4319500b831a402a8b6c42d20a131fe0bd817d18fd45ae21291698cfe042423c47498cda1d243595103883e19b4738850109021d2276cc4f51db100ee01d9102a0bf417c17d803096db10945b650dd8cca3994847c6cd0ed11e962108555061e15c41b687a49b0b203c20f8d849c3b108c70e45cb8bf2172a26cc69909b20b826bec15f05b934461f5916499f7158486e4cbf8bde161265ec5af0bf619ac6be4cb98c022ad2657c6a902e1329e32882c2994719ec85c83470049089e11a81b705720a44109400387aa000a10fc21f045a089c651421f994e087c6574a6d841608f2534c4ff1a521d3484786ae923f13cc223491d923a32f467c858f1a21247648e8cb90b1232fa48ec58d0b1633ea48cc91914da246c49085af123d2466534891d123216d448b491d8b6216ec48e4a698b7216fc2e08a689fff00f47ff4a6da2d229b42db8a6aa2d316cc2de8a70a2cf00ac7505165852a184a53fc18b05b229fa813c3d9204d458e0c68160a2c315e48a3515f807a07c40f5915d8be215f28adc84d0a02212253dc0d114f545660c88d40851706f41458212a2af1efc01e80af1c15051e0698146a06340c40c18170a18b039c862515581a206aa52cca59144e123453549ef87c20c041a44543851227bc2a141ad8bc606b28a9c37f158545460848140a29f0d0c4fc514d852618428a5c04508c207ca8a4c47308f2064405f841700d60d9a8a3c04503e545166d58926a2871a8c2bf514180da44921a3c563068e16a2872d0e51f6944fe2588442a09f195c26e84e1061240327b2c69709d61f327a4c3930c393bee2b085a49ddb16d47764ed99a4a10fa762c5f51b853ab62b88e419e221da2680cdef0e961eca662c43108f1330e6198e411d89312e379823c8ff312dc43945c99e9217223f3c04521851f0602982dd01ce009212dc25b049e02d23dfc235036e084a3dec28b017d0f361e682f70669098e131825f03821762031c3d9074a018c04a8017008228941c440f782f603da3c9c5e70ab63d920d6c55b0bb502de2738eac81670c8c2f88e5680bf017c0d6805500a60b3c16387e4814b1584588405f8166204c052805f09761f02059c7f30fd2140400640a5816e02cc28e87e900a6014409f80a50f261ef43e3913b00191ef624488008f27014c028813f00be1f02052c05300a204fc05287c109262002052c05300a204fc02b8055090e200489d87f91a02330c63d8c4b1df60292013c0c3004e1e4a0d6c1ad0cee00348a087e8835b1fa476c87f3090e1f9c3de81ad0fd23b643f98493091a11fc8278cc50f7d1ef676c87f30ca21ef43fac47f21821ffa3dec7e91db21fcc249848d0cfe0b3c3fa8d950f793b6676c913f001a1fca89fced9227e1fcc33b87e6a27f14043f44ed9a27e1fa476c867f228314043f3513f96261fa22eac5d5071144f627a8e289df7163c77d513b8a021f0289cc32315211fde28087f6a26f193c163513589ce136a3f4cdab0fd144ce04a8278a2632ffc3cd512f8cfa0b22588c5e7162144b61918e56a257168469850dd8bc2437254bc091152d40be275902e80df13cc03750e38be23d2a488c193122139762f28e5c9d57139487143fd89d60ff240ac5f11d5514d62738814897319e425c43bb830a14d21dcc3bb0d560ee26d0c03d1b4144a62929127961e1aca892c345094e0d9a891c29f03ae0912890c57d1e5e392288fc0d91cb544762568ebca237075c15851198512377a74bce970c65445e0368109094e04fa6eacdd51cbd445605c80bb0c25444e0878c24a22319f4105910f821e0b1a886c101058d442e11a82c6a2130a6c3048636a20f0a6c12182930c69441632880ec865b17a41969054a207032404b504590824112880c67f08f138067008030a1ff0b04119857f21fb193c16250fb8406070a522c665148943e62cf8658a1ef13ec2a450f583260baa879c67d0b5143c608381409e0b13d46928f0500493566300860904cd31160c08168949b35646228a4ca1df157c86c50ed804a054c16e50eb820603b2841c67f210543a60a98264906709dc13c829904cd206e419881a9e6b0b740c2881c8e7b1cf479a50e783d643960db90a2a1c7142441250e186da39e286fc69914a50c6e18d84290889437630085daa1b719ec79850d98bd215fa86bce910c6d435628d8e4720153d561ff8f54a1a71a5c73550cf87ba14722ffc2f70b8e163c2ff43fd82aa0ff2735c42d1cd543361d68388958f02f456350c985060a242ed50c5831204526d4c55b0afe36a4744c0450af9307e05c8e88958f02c41524801900204a408f8c1e948f06240738112946f007c56347dd946e1f7452350c385f6009284bc0e101ed09362e3824ca0bf27f40185051860e0e1a824c2c70586063c08a500785be0c2a7fac0ad219129163368a449f6b04248518fa397ba3e1e14882149eef41442704f47852a185a6f0c55b0bd22e142ef81b91bc1364e1bd83b6900f13ac21a8155100e4034270480789d6201c26e838902aa358250ed0c31b262872795c15109b93c567da838a9e0b2f040a980ed02e204cc81f4195829e0b940cb81050329) (ReplayFast.packedGroup 6 0xa403086cf0dde1f4c418886b08fe196c32f80bf10fe1ffc409486b82f2060c84b8b0490631a8435391068fa701b423f8142836b1a8435386331d1a244c322864b1aae02fc1f48472825702ec35086a707ba355a064c3eb0b45021e58380bf031a32ba040c47f112e244c3e9865d0cb61984043880910d6020450a890a8103020413d847f1226202443586a10d4e3a3414d8635051e0a5414980c916e22e1c0da8bbb06960d645df8a8f025600a451a40c98cb6197c21c8a26810311fc489880910d60204064883108fe226443f89130c8a192c05d9149110e11bc0c982c91209221e23f889910fe1914325847702222412440c6450c96061c0c1847690ff244c80480be819311fc48986a90d42200c46680c903420664436c50f1b6d032648986a90d4215242a785111a59020623f8913101221ac35486450d42192c064834113aa086c040810f08ee03b40c680bf1132233441881a11a5a153a435c47f0cba21ac248886d1006231444385b5111121b6248848d110216c443f486b88fe197432f88d3100621b42d8886b143d21b6510849310d9289e0968870942b271c2d789d293ab080c482c65b0cc24112040c0c906820cf423f880912261914325821b004a020405f811108ee064c5ee4881891a124444040818d52197444c88cd010205dc0d0883111a62314248848d10fd20c632e865b0cbe20c432d86611da226fa466c65d0cb6198445988bb118b234c2dd85b1144d032623f88090c8a192c23c84730322285408782030c96191423f847308f2064440489130c921a9c064806b00ce02fc01283eb07ba143c28983e3201217641af8311118a234c4828883891a124444148c58cb619844ea4831945628c42d78a2e8193192c322847f08e611e40c888091226197432d865f0cc21c741b380bf229234b406c80c9116628a441888c5091e2332514c5b111a62414513c49111192856089801f04352026489865d0c92191432f864b068a168c2d4847908e6082c149819107d6044c0098021017e01ac1b3836514c60cc2043c8970fa61924322808710120d1410485a89013196c33088090d0e2732404c6870fa6021c40485af0d42196c353866113a60a6c31a828f052a0b6c4bd408788fe225c3e9806d0e3a1a1c04349058cba196c32f85b50b762962469c65d0cbe234c2da85bb144d234e32e865f145216c451648998d421a9c20b8fec8e3b1914325834108e60f741b340878cba196c33089c70fa601b423f889712261914325871d1132021c1a284770276061c32d80bf160e4274482408788fe22641a0833d068a244c2378086913301b448986490c8a196c325847908e60d9c08383dd11323dac8a489048e3b11fc44b89130fa61c7446949138c8a192c029805708f1234e23f891307d20cf450a80878c8a11fc3258477020e1aa432d88d30b5e02fc04380d9019e105c0bb88d6810f01b41b486a10cb61a9c05f808714722c1c06b863d11ad28e6354865b02ee037415188d6810f1974350865b0cbe1a9c02180cd066218f404388d691a7191423f864b08ee041c354865d0d42196c32f8a2f11a610e405f8db7160e05dc040808714c22d1c067833117a92856489891580da11bc09f491380da1914325847306ce0f74325864522921852482c8d30b5e235a44ccb0701911c7644b847f0c9619141a28479020e1f4c03691250c921c7488f814281931aa40bb80c9017d225e32d86610d0e26a241bc6a10d4e100c31983e906cd20d614d82070485200e35486a10d4e200a406d1190c651f4e33087d30fae238c32d8661135211fc354865d0d421a9c24685c10b7e28e4520880d1007104c04e8bc306dd1f5e32d865f142a286a3e9c47f0cba1f4c4019187091a124444b87d7106a16ec2d8883914b620da44bc65d112a16ec2d8889914b6225a3ebc6a90d424624623865d0fae244c4828914a3131914325918908f2014c32e865b120a2464209891512254626354865d0d4246240cf854908de0d4c09d518992260d1448a51879006196c33088f0a013191435086a70c9602c41a084031aae11ca739c4170c79241635486490c8a192c1a2847908e6168c2d481071209200e23f865d0cb6198440185b30b7e242c6068a5b8c8a19241a285a30c9611cc1f5847903221a843538609231239ca485c65b0cc22732484c6a9160e02fc06681769007200c404490587d60a4c73980c9160e05da064c0cf01920d9a404c65b0cba19844e3480388fe1f4c24685b90b821244401880900ae11fc3e984910b721974350865b0cbe1a9c1a28a59110e246448291850a22355a404c47f0d521974350865b0cbe0d1452c89050a89200e325864508fe11cc23c81910cba1924401880907ba39cc80489058cba196c32f8a5908262462404c417082a296a401c19100a61aa432e86a10d4e0d9c01f87070a9e21fc52d80691aad1f4e32e86490c8a1a8432d865f0d4e192c3e988091456200c2dc85c1144e461c8c58a289013192432286a10cb6197c353864b0b6616fc2de8a2f1012463451847d38cba192432286a10cb6197c353864b0fa6241448585bb0b622424483918d868a462e23c85a308e606441f58609017e462620b863d01a60d9a8c3c65d0cbe0d145134a158cba197c50a85bf1201461635486a1082a068c2a744c786da131a8c1c49908ed46062f38f498ac2)) (q (ReplayFast.packedGroup 6 0x9dc13c8f210e25244e01084331586458c26d490b9ef63992482c3c1077a0c341b58e5291fb2334469c25305b523366be802491970ddc28584da9193156c0108257162223f417083e502be0e1a463c5f1065e3c0a462c257144a225e13b80cd012912560eb8272823f151435586328103121c0404037823e00dc32d8661092a23144d44495823e198424a88c705a60b3c3fa88971191231e01b811f118b196c33088c510d7129c5de4495823e00dc4658143094e047c01b88cb0272014c16982cf118e197432486450d421a9c33089a112be041446682c3050e125443585b1054618cc4d180bf07d216a2466c2cf0cc2257c32e89a10416268c2d88b4a91970b4c03688c78cb6198447188c586fa10e60848438910f0c3c7324439894e04f208fc11f05aa196c33084391035125601b8b4a88731974330884f023e00dc5a585b110a2196c33090450ffe10e208fc65b0cc2215c01b811f02522bb40008b4315021974350865b0cbe19844d489c7133622ec24a8caf06b6291c5a58b350ffe15bc187890b164a262c2d780a3102e274a3e5c3e511e500de443865b0cc226a401b8001118a1f2c44380370cb61984545812910ad021e043899a8f9700dc00088c5006e00045d680d10f95221e44380370d421a9c33082d3059e231c31e88c9934e23bc88b896a918f221c01b8001112e23162538bac912f18644358bb29113127c2848544910f00dc33087f5110e0b5442a85bb176510e616a8438910f19743308f8c90d7197433089a10b76269a3ffc6490c8a0d147db47f58d421a9c31e47cb893e191432d8661208a06ac0c281830589016e02281f0806f016c06b8001006e1f2c3fa8c0711021ffc0da88138cba1984404d0d1138216d44e247ffa28220223fac05b01ae196c33084a7093e1fd482281ab030a2f723fac49f094e3b323e5c00100b600dc32d86610f96274c3fa87ff0cb61984253849f10ae047c0948b0514f62a9a3ffc65b0cba19844e387f301ae1aa432486450c9616bc4e684a7068a215c2d485a3023e04a41058285046e44645518a790a66291c1f284dd14fa2a6426089b48feb196c32e8661138e1fcc322864b180e2fe430d85af1816273488c8fdc8f97016c06b87cb110206d23e5c65b0cc2016c3e58129094e215a3e5c05b006e1a843538e8d094e035c322865b0cc2215c822811f0f960b1c11b8a788f97196c33087f3030611bc0d5405b8cb619844d48fa70cb619844d49043043a196c33089a901ae046c3e58133026e1fd46008b05154e038401480c700b61b3c37782cf01f11fd6330865b135219744d085bb134e0a7c49547cb8cc2196c4d4865d1342000435086a7180e16ec2d889a713463a34319860700da14cc09f44398cc22122043c30f131500de06b865b0cc2206c25386450cb6198440d837d1b6201545cd87ff010d000623f80010872020443587cb006e021e04388810cb619841be81a90212034409f40878c8a196c330864b033a0df40848b9b1b623f9c23c829107ce021a3e5c86b08fe196c32589130f961fd440940a78cb6029a43fcbd10b4921b607080f890d7020421c81a3000211fc32d8661006e0df43ff8b9a806f00043308fa7006d20c61f183eb0bb11f4e32d866106f902060408b4a8b23197c3308990892b1aa40bb870b150110e6000812d8cb6198440d4001825a0204000843908fe1974322865b0cc2192c76887d30fe626a44e389bf100620244e989cd0aa619ac2fd85710ed234a43918f45092a16423e9c6610cb63b4423f865d09221eec424884f109a200c404885510fe2142096c0010cbe19840964703853e205a36ac7991a521e843a586450c9631947a28495866613ec239446f8d521a8443680be825b04b4423400188fe01b4000814284f70eac19840f787621c7a000c65b0cbe198407b91171f3e01b4040800100522a9a000c06d01022a9c23f80810fa601b400080f704f610e410e811b00c21b3c7018bdb0e3a0d9c5f380d908360f341d08bf484f709ec07b847f122909ee07b911708fe244c00080810c8a196c32f86610c9611cc1a08f9f0cc209ec2468f5c84f7196c33088bb12722c1c14b8bb281ef196c00080a78cc2029c76d865f0cc22632053c661133d000603680010a6e11fc1b480010a6e13ec418819b033e1484036811b043a020432e865f04f62a9c600802900c21b3c37784950a1211bc58280e1212e03dc0538b2107e6058c1c882b2892b0c3405e86490c8a230c10485a50c1a225a13dc0010a6e01b423f8366806f196c33089a8800320c413d819f08fe4614036811b01021aa432286a10c961514203803706961c7c5538be715b2303c23983d3018600040be817f16422c145e58a9b05c6348201bc081006e10e45ed40378a4201b408d821d0102125438186d517b62a9c01b8060906311fc0cf886b03361aa43508831110e01b429b8368906311fc0cf819b1062222244bc0810cba196c46588c721ba2322444c86b0d521a84443cd2d0a8920c68c2819b106201b429b836690ff154c756486b92261f2a418c6a90d42015c1a5854507ce02fa3e9c47f0d521a8435387d300da0274209836f0a8a0d9c319805722311ffe3ff86450c96244c7f38db10a1e0a4405f47ff8d521a840cd81930a9117fe59b8b4f165a2ca42ff8b3a8fa7020444c811b043a11fc0368837154e) (q (ReplayFast.packedGroup 6 0x18cc00180290cba198414f804503e217b401683ef0d52197c13486bf06620ef400d801107ca37a456240498cba197c1c8804900b7011419840498722046c06383ef0092016430c8ac907263a7456786cf0dae1c6c03f8e03157a01d432485db15b6016c7d883cb04fe2b5c56583f90eb60bcc281833480ff0f941b183690712129c67d8348805b0a7c001802904d21afc32e865f177600b4022833107221024568807181861dba016c00300220a7c14c802d003a2b443168adb07ae0f5456b8ab9067500b614f8003005209a435f80110c9217b40168ad10c5a176c0388acf08123d0a038c62d15b609a42f686490bb62b6455e86450532171c03886e51596168c2c4881f08061bf2038c185158900b614f8bbb01861dbc14f8003005209a435f80490c920a642f68391003a2b4455e8ac90c5a01d40168ad90bb62b6c7a1827f159e0bd4096811b1d421b3c701875b1a8605e43728aca803b0a7c00e4033871240341c680bb0132058426e402980060a7c55b801d825a046c3bd4003803a000c13780110bda015c1f786a10c660fa403f401d80060fbc019826f00220164150861916be01c41b183c704de197432f804300722d8404f83310e3e00740b5911916162b7c5b380e3005213040be8bcb0dfe052a04fc39107ea1cd456f86d3005204a2038c00307de1a841d340398086197432f8070800700cc137826b16aa004414f829916c618b40018b6b04fe00e4137809e806709bc1358b5500220a7c15082990142031c5b180330072027e02b83db00ff37a45ac403996ba18b45b58b690c9219145af85a305e6350c01c8719042a38dc0d782488067197432f8043076202541988403003a2c1c0964011853e0a6400880c3164a2c7c5594011802200cc5928b35053e09a435f865d0cb6197c330804506620e445598e850edd01c617d827a806709bc592401180220a7c14c803280b7192456d85db079640341fa8393159d00ce016865b0cc22c9459f8b1f156600cc36e86d31d0a3a82008c0490c92191414f82990bda18643168003164a2cd45a78b1f04d200b455986bf165a176c13f8011168610241a88f430b462cec6fd83970bfd00463168b4f04fe2acc59a847f0c5a2d3c32e865f0812100c7a180110dfa2cec0bc83d1072e01fa01cc65d0cbe2da45b58b5316ba162c1148917120e102418788fe800718b432e86490c8a198414f829908120d2c2d18019042a016c5b48b6b16be2d4c14082290005006632e865f002a1182007c65b0cc20a7c40d800f00b2192c00c80ff01da060409c40198cc20a7c32d8039053e037c330865d000e003c03880190dfa100c04f83c30236008400986a10cbe17b430c80f516c62b7c578802903923a845af86cf0dae1bbc38d8cc107ea2d9c1c883e306622d841c98b5c81eb0a7c06f86610cba001c007807100321bf4201809f023603d4007802b0786016401080130cba1a8432f85ed0c32072475086d70e360fd41c88a2681eb003c14f80df0cc21974003807100321bf4201809f02361a8415085ed15fe03d436786ef03922f7c6608bf917f907261f4863281eb459c007409f8236196c330809f018e030c5728b3f15a204cc1358aff171e0df415a80f50dde2d8c115870080e3003c02c829f00e106c6080813e80e3198432d8039027d012e32d865f0cc2012c24084871335012e32d866118521642007c29f05420724096866100321a8432d82990bda003c319804b0c0e02fc07f81b100e20df20d8c01f0e1203fc322864b058a062c07640718c8a0b1a025c29f0532007c10a812d0fa61914163865b0cc200e6080837c801f046c330865d000e006400f86490c8a192c316835306b2104c201840906ba168c05f821502f203fc23c800f17b62bdc5e98b5d17ae2dd453a844f0446243a007c6450c9611e432485a30cc2197400380df0cb6197c0078b6915e22d945af8a75089e29643eb830f1415003e32486450b4600e437887d3182a2c145f38b81056a012c07a82f30362163c6b28071001d1bc62b786f114eb29d42c5858d17d529d65c1858916ed1bc632e865b0cbe245c52c822316fd072614f81c9153a2a043e9812d0202006432284030d8337a416241c98cbe19740e482b307222a041f782a1053e04b43e9810114f20ad408d80df00321a842f686190c66446455183c902fe03d437c871b07ea031453a809117a9072654083ef053e04b43e9810114f2012c15a86610cba001c542811b01be006400f86a10bda2a4c01c8aa70c6615bc88c8aa302fe03d437886db0d8e00cc53a826b151201d40d986c103920bcc1118a9522562a1a614c483137d2fe600c86a10c96355c0c8818d01d92f5600c864b1786060c0c080ec97971b4c094c1291d411b7e36f83f4978706940d484b710051afe01180170d7d2eee32d8bba977f402c16f4bbb8cc23a125c3c15d05b92dc63008efa968f066c2a34b2983361522266c18d099a0592590c223045230a2579c34b0af92a66278819f12ad29f618f8cbe94c317a4191858494b710246594a4787e214b21b7c4ab06dd29061918af3174528e6341881a89870db480284c2946b1aec7454a2f8be634ea516c5e10c2d28ae105824294531394270487d8c6e312431943cf818a0e541fa40fd879e21f407e4a2786620d8a3f5c5ef0fd528562f687cc93ab040c24e813e922b) (ReplayFast.packedGroup 6 0xa4c77343d787c637721eac2351bad0f2e24283cb147d0f462038d50879712142478a1a879328cc2808a4a874f0e9c4428871090221e21ddc021070d0e9e1d3909910d10e9e2468866874b194416243978b5e154c30e8e430ae10e064e485b5139d071e02a81c686ab12745d8433b8d2e13a419bc6610d590cd618e891e860717c42c142fd861a0dac54b42f58b7e2432179c4831a950aee27a844106ae3c8a140c1930a3909fe2f382570bbd09f61bf89f284f7078c158424d8be621d2124c64f058504be2f881db1859049e4008127025e305a115c2951bc908a6352817684470e941ce80171e8507d61dc85f31ad613a41e041c98c1e18541f285de838f06dc04c4133826604520dfc2831d4905f66da821482f3156c2c14161850e3622094c0db0251052e1c7838909d2137209bc0e705720b72096c59921f104a61448e5a824b08dc2d340ff84fe093207dcdf904cd03d66b380fa81c711440fe40c58b42030e1f4834881530bdc19b40a780a209f204fc231066e07d4722409985fa356a040c1b7046a085203dc3e322fd012e1d0902680671864759402b810a05da00cc5a105260fa400c834913de00ca00cc01903260614812802b093e104c2a3402b8032063c0c285a105260fa402a833d0096185c015865708b610b421888fb08f601ec01281b704060ac409e881a80f7102400a83212256012603383688057168400c818f0326012c15d806107d20a4c30b85e105ca062c05485f5066607dc0248b6f069a0d444f6809f010237ec31e87f50d4a01ec2a885d3076e36ac0e280a101321ebc3d8876b0ece029c2ba830f0055029e7d7859513ed028642282d51315026635886650d69020605480190326062c02585a107d20a4c30b809f00920d441aa85e10576020404c409f89c620942e986a91cd5026605482450c7a44ac3508db48103006402582e5032601241a683510576063c5b78099002a020204cc5a107d20a4c00c86170bc20aec0c58185015a02a404c88fb0cb211ec3548001078205c4049409980320b940df8081a2560a7c1588ebf1271018621291828097012c2d0829300c101fe2f6829f0929012e00c85a1052608640c78185208a00762538e24803302a42d083e9003a27bc81280190d4218ac0258111060611c46da8da480f7118c22d865880eb11a42368db4809716844f78bdd0b420a4c10c8611003601b415890448037012c10c40198526168400e89ef00360064030c6110561006e00d801d0b4227bc14980190431006e2d0801d13de409400d8191030e117c28a847b102e08dc0a0806080971844122401b803a168414989ef204a012c23d8817046e006c253846500c32f74822401b8036080c8228059820e04fa025c01d07d2168414989ef0c2e1784056842d16fa00d4025829f0c7a0d440248da50c22005404a82708097168400e89ef085a00d444e4049822200de33f8476806b13ac795401d8b420a4c1f4801d069200ce18288fb0c2d00b621184c2805726544c9899b0aa6199c2ca402989ee0eda00ec5a105260fa451685a105260fa430b85df037e006e10d801982222f72001c0c5072a0f1436f807a8003191414f800300021f4c00d82c700a62a040c186fd003220da00dc0190006000414f87d3025a04fc15c8a8e80330004001829f025a2a043e986450d4217b40998a77058e0b1453c8055030a1bf4201803703922a542288aa307d6002635086328003196c330829f06fa196c330829f1036006c00c813100122b740008b428033006c14f86610cb6206c322813d058e0b1402881850dfa0a7c330865b10361a842f684030c66061437e84030c960a7c15085ed0c0e00741f28bc31a6221d400c401b80560a7c330865b1036014432286a1054217b409b813515ba2cdc57682c7058a00a4592835d06b600dc3198b4b08a2006a015c29f0cc2196c40d80510c8a1a842f6835506a618cc1f486fd020a1b0409e401b93be08b432e866100362f62014c03d0021007602a89df06be3f9c007c3e9001d004632e8661036e07c2007d12b0b42008c1a440019e4a196c32f866100020204240899a8013014c35486a10a9e152420281910df9000e14f812d0cc2003c008800904d6000c32d829f05420a6408d837d045600b4099853303060424014816b033e00745c98ae7163a06cc0e389fb024a1c12014c3c3045600ac35486a103521484202854507ce00cc38f839100c20fcc36886c7005100ce02c8360805b198432d837d0cbe016435486450c960b14163818517a200b41dd81a91c663d4426d838311960e04019402d830a05ac4f24009853e198432d881b00060044135811b045600ac03086d10dd61b1c0168ae1038e002401a402d845606cc0e38adc80532e3c6f58ae4803b012c053401180060a7c0088029003a04b4115802d15aa01d4559812d033e012203ac661111d01261f7804b006e2ab2016c0c700563a8436886eb156604cc5568aaf01c200d2014c65b0cc20a7c74240118cb6198414f8e850cb6198414f80111035006e2b788e8802317b400181c504ee0a7c150801100b2191432d866106fa08ac20187cf0e260414360813880231dec5684003805a031c14f8003005209a435f8011053217b430c801d025a046c024801b15923a7436b871b07ea0f0c1e483c715ae2ae46ef401b8bda00b400e83ef0d42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x414a4c3c5f11f7525de2758f1c8a0f141c84b49698bb2177c1f48de690a7032c38f48059f3a26d23dec4251b2a44d40b14763819633f215fc2bf149d16b626b8d5c8a6b100c2f4860706863f4a293c4ef0bde101c70844a58d763f8a238ca8d022d0ebe187848d22f9032606489d10f7a26ec3b183af0a0213fc25289a4875f03244e883af0d0e1ef44dd8527019227443329126875f03244e887bd137611c44d284870a020eba238c7bd137603244e884710ec60ebc27f84a593620b3c4b4842d05aa2dcc4294471819227443b187bd13761234249899710a62db477043af819211c21c9c4f509622f120a3c3ef0c45032629a89c912ee22dc1d787bd137619ac0a389a5204a12944e7860f0bf6032427d84ff16b626c2064c0c91a35051e29a89c90cd60ebc3de89bb0a0203241c989cf0c1e17ec83d8d1b0f6a12bc25d8759132e051c42943938f7a26ec2808535139219ac45b8e7d126a0ebc35b88050bda3d942d6898714aa26c439d874f132e203c68f8393225114d633a8535202a265a4a4c5012251247e2f68a54891f123c05a4907865240e247fc6571e45123e2f98ec8875f0ebc7e189a4875f1ef44dd8481132e123c24483af10a5123e23f87bd1376122442989b111fe261c3c387bd1376273c1f8848f0f6a1d646a948ff8f7a26ec24488530902265c80788b691db17a4739480d89fe44a23f7c5fb101914d629a869113491e5e034808501b91d8e27d866501911ae620b845386d2230c1b340c981921ef4224851708a61ae44b482cf059a274442987318d6e1e5a35cc7bd0192112428b89bb08a622dc5a489971606274416a838110a5114e3de89bb139e1d8c22989d10d72261c39887819e5a1e62229c453095e14d44cb445388a6214c1668da712d1114e3b189cf0f7a26ec24787af0f621cec3a3845322511d8e3de89bb0912120442983af132d1cc67b686891292272235cc9cf0f7a26ec1f88b2f0d7224d229ac7bd169226ea229c3ef08a5123e3de89bb20f63f444e4445389761ef44dd83af132e120420f880f08a60c34199835e875f22dc1c0c427227903261d78853134a03241c089d1091e1ef44dd848d132e365445b44a9864a110a247c7bd162626ea1d7c0c905aa23fc4e843818d6e12a2064c9a50192270c34889d1139e1ef44dd83af13920e042fd8d2b08fe12345e68996875f19ec1a281258ab23a6c09285a2828f123c293412585261baa064c9cf134a03242dd869113a103264d289cf0f0227240648125132e109424c90c1116d049610e89cf0ada1ef44dd87ef024a0fc44c38147222a34441f586eb1cb2324c14489350be609d4139808f12ee07c401188fc828f273c092821d075e051c238cdd513a1051e1f78345094a169c1b3814719c90ebe3de83af137504963de89bb024a0ebe247848d10a63f444e841258f7a26ec29287310ec503264e787811392269433d88ed068a03242a887bd126a423c2388571052e0c3445b86eb1f3604944bb83af06c6402c6a040c981921b12238c7bd0ae215cc18681c508e21264212853506be456423c4471926a265c23889870be609e404888b68f0316bc3c048cb8bf6371a3dec19506e227423c0c5fb1b8e3d120cacf83096e1a0c0ca89a51da60b3c4b4810900da247c0a04195923e1e044cb8483083e1a0c769819501e238920cac19509f61d223c0c91f095a1a0c46581428d73273c2e086b911d91bae1f586128d73273c1c085bb120d12d633d83450f01065625a86b913a21fbc16a82cf10a625a445b819f12ee065437582e31a5a1532375c195096a1a943f782dd05b605140ab89b1206a2694084905b09461bac81987bc90f3076c53e44b5896a274443c8f82896b12d44fb46218d6235ec31049f790f2214c16a89d1059a361c33c8968929316ec7b389c2809714d40258b2a90f321e425b8549123f067c45b49178cea361a40cc65d1031243e1ef822a920f04bc4e148ff96060b344b448cb80da3b4a442c6bb09de3f9243cc4f1116d21d63bd86f305b521c643885f90bf62722438cd45139d21a64348a710bfa29ca434c5f90bf629ba433c67b08f120de11a9156904b155c2fe8592903f0c7c54848118bf22524732428f8bbe17641478614901b38d430e4801901a18f23ebc0b1015e1854309869502591f3e12e81c282fb0b14163829102f91dee148821a8edf179476441798bc605e23aec10907f2439a3adc4fb1e891d4e13e865722a51cd6243909a8e4f09242d247098902352a382c4f502ed18ae34788fa8c4f18ac31386ac8e0300dc72a810f1ba51bfe1e084e9071e0ee2378c269007a08e46d58e8e846f08dc10a46ef808205d2375c50f0a8e0f6c23a46df80ba3d1c16d46c9867a19fc212865f064a0d3c36489d5214636d401246dd8d7615ba369c67b041636c2125c4a704951b1e27f8a690eba149a360c5df04ee0f9439346bf8bca306235ac56904f918462f3825704ed17fe1f8861c86130c241c645c7894e427a117c5eb0d7634d2110c22f199232b41108c3a845f2c84617822f194916562f681d90ea516462f08cb919f611ec2eb456f8d2a2042281d1211e5e2ce47249054892b04147a044858c020292077c60501dd11c6187857088c7156483944618bca18042048fd908b71a941e043f9807a04fa1fac1a30a990f2e24283cb0922124c50943f380aa) (ReplayFast.packedGroup 6 0x2d040578d55010102a60db8051046a00f46d581f1063e15ec2bc80a900660d6c1a7801100d204f43b180e501ce08dc702827481cf060418f87630cfa3adc29182c507e6380470340e5846a0d6c10b82ff06f902a66d58e7e806708d40db803d00a20392001c3590152000c0198c7881cb039c72489e2806708d41ac803d0e0e326a001c5d301ca0a4c3df81b7046a34c42cc8003006602a401e801100a23924636822701d200c46aa40e5800602a411a803d036e014407284d9042a02bc70589e31c92040463640e5846a085c1ad82ff1b560df2019c235036e00f417d803301ca0a2c1098217017a03840f7918107120eac1d4827481c30bec07040e585f608d40db803d09b2381410a80bd13c6038618f81ad071100ce01e8051036e430c11a835900220f944f8812d063e174a001c235036e00f46fd81fb050a278c26c8315063e000c017c5d507ca27f2001c03d046a02a40698dff04de0a14019802f0e0e313461e800318ed00be62a8c3f1932000e0178002815308d405481fb1b9a333a054c35b069e08d41ac803d002206dc02882b50152316c68a8cff18060484227886d13c61be418a831f0e420f3468490c30bae04b475b81ad1d960852054c2b506b60d3c11a81b7007a014405482371c0a08547c38d31015e02f4705811b13c60c5418f81ad1c920e2406f8cd701c203e42278cf481c31be43908ce5089e0f3466e40a986b601442c3821102f60f1c07086f90e4202a407181fd089e327468c80d107ad038626c8599056a0d6c11a803d002206dc02880e501c20f5408d89e3078a21b42278c090a46321a1e2cae90a46313a070cc55193a0384090844f01f1039638780e50236113c1ea8c9c82f713642cc82110b0e0ad41ad834f046a00f400881b700a22fa464b8d0318b2034409089e3062a15ec18f85070a46320c2ea817b0e1e1be438d872119f20f142ef8d03098211341e745d587ca2b3c1c344c19a06177c67c84c1079f34143e489111a22310430c83ce8983048426045239c9203ac6aa4507863e0c540908be90cfa03c42ea8e491aaa33e416280eb078a277c6418c7f1a0a1134260c4c10a46141a3e4ccef01530f1c05444d98cfa0d6c1a78235007a3adc26c85a303de1aac2f986570ac6110419840a983fa02a42278d0c89b313642e9c235036e00f44f144d99d6e15641a7857c876b29d414740ab876a1c7a031c89d114e095c7d988a7113a018c58884d90156095c7e044d98c1a181456d88b880c702ac44e88a704ae179c2b082db1f662b6c17688b9052a0a642ee8adf0f3e018c35b86388157227445382570bce1f2477582db05c602ac5128611019a02fc1dd85670ac22b6c45c80ef15aa17721ddc27f07ca2c42055c8a7113a095c16d82e31dd6179c3e485d304fe2c4426c83e5117602fc05588b903920b4c56b888f03b622ca055c89d114e095c3e486fd0f3e02241dd80ab18a1174e0e288a7113a095c2f3855b0ac222cc45a8adb0cd622e42e985dd0bea1ac43d7876b169a16c458188ba8ba7158456d88b90ba62c0c56fc8b51176199c56d88b9113a229c12b85e70f9217740d68b111166195c2b385b117223ecc0a282cf114a2b540e28b4d0ed21cdc51682d31a521e844478daf0d1229a427d847f02be3f9c457903511592b5612b85e7144a1bf41bc8383118a004c56a4adb916a2b6c45a85fb116a2b7630f8a3f0f152b6e44e85b70b5e223c3c988b295af229c44e80a50bea158456b88bb0b7619945cf4ad789b22c4412b82db1f661e2226cc65b04fe095c5c586791dd613646938b9095ab3d4405d838681570a7451280ab070a29a40af8b90877702c405683bb1ea12b4650589d2946328645338a49090228c23cfc2570f3d2b3e02a8025042a084c21a9056825b0f946988717086a04b22eac3e50ba9175e1458e050cfa175c70c838d026e2b2e0af8ac9886a03b255ec505133d2ae616f89c8956f10b423b4ab3903a0b9a4d2c31113492abe35586a3188d2ab631e83bd019a2a72538c5f114e2205472444d589aa1334220444b889611346374a9d877a3ad41db4a95812217cc7cb4a9387ca1c5a547c2550ad243ea546c4b106692a2612a856903851ace33584ff0d652a1e1f88622950b0c7c4e1401d82120072540c3e5070d29ee1a289f694e329c42be4a79821e03b253bcebf12f529d63068ab494e32ce40f3858494df20547c94a69839607640124a598cfe378c5ee4a5585aa211a525c0ed1d5128fe6948dee9467322c30d8c8c945b20a416a88ba944f23bc168885494271bd44c54a0b85aa2152487c8e905a2213a412cf8d138d173608085cc8097139c025476f81b2243a247c66b10490f4e3b7848e849719ec12540e387a6038a4fdc66d1fed244e1bd891280c7033c0314807803e201a254c4b109510fd620a83f4867717cc19d4237850a08da099c183026506ee0dd9160826304c453d49f7893a45aa4f6c4b7230927461438e32868f19ec1a349cf89322f324e4c4e71655270e2f189ec8dc3178465c418983123762326c6950c9a194c30785a907d21a5c6b59165006103de06780f68717194c32685a30d3a1a6c31983531cf61a5434b8fd9071618d470086e0937701446d049b187c64352419c5ed106521ee1f5887a900f004c40347a980261ea24d2c4e91b2508062778200929f13bc4a7499789d2)) (q (ReplayFast.packedGroup 6 0x2ada55ec6bb081a2aee277854e956b024427b81728f2317e43c844c989ee132253ac4f1033e05c40c4813c8c17182c30680be94e3182c74a83e11569247e02081f08983247c32f84f50981111622282b1085610a40f181d1004929be14b829d017d29a60578d488243091412184cf0241069605880bb0349298e27a872d088210ac295c52b02e9051e0a380f29497050c09f8197023128f61398277019a0ab2519d0c520611fc60c587f0801b00346f84a31801a3bf20bdc00d02f503f600680fc81cf0034073402f801a00ba054c00d015103e600680f893fb003453449f1801a29c22e6c00d0b9925a6006896893cf0034537476f801a1dba400c00d1001277e0068fe08c57003431546c9801a1b224e8c00d1d5126ae00690ba8e03003438040ef801a03ba4bbc00d1c61026600680988fcf00343f34129801a04a2115c00d045511be006846e91fb003447e48cd801a233249fc00d167124460068f3292130034484412b801a04aa45fc00d1db1226e0068ca2900700344014891801a4462281c00d0a0521b600690ec906f00345834827801a3c123fbc00d2185103e006840e8fe7003453147eb801a42b23f4c00d0fd51f960068bc08fc7003472447e1801a3982389c00d0e251f7e0068dde8fbb00346b947db801a37a237ec00d0df91f460068ad2834300340d047c9801a2bd23e3c00d13bd1efe0068d568f77003469e40bf801a02fa3dcc00d1a59009600680248f6f003469247358cc208ba390d0c505891c6e2eb8b108e1f137c2198f428c7f16ec71d43af861e0ebc31f86411c5e15c2383cf8b1de113260488a9702ea0dac26446f98be6024413b46f186da1f8236ec00d22a6057c5be837f0bc20b6431585dd13be10440418cb28d1f432406682aa84fb09f416c915285d30fac174427d8bca0dfc13e85dd0ac224fa345cb7d22e2195c274837f04fa29fc26f45d19d8e25dc2e884ca8baf0034347449d893a1cb22eac27b0a71174e0068dbc8b1b02143cf456fa0f217fa29cc00d09962dec12980e68a5731140bb452385b20592141c0d705060ab2283c20f20210456715811489b3048c61a44c18ade02d223cc5e70bb5114669b85aa889f139436e405f89ce2fda02bc30d06c5015632e85f10a79014e67b8cb70b1a33c2019c03318e9014604885f304f1003600682cf05a601443f287d122361f7a028c05100aa014c5dc8057089e12dc6d5805e889f412c028400d801a36ac3f9405780ae014c253910080a3003402882d505a21f6c3f9911b0fc5014600687c705a61edc3dd911b0f71003629583710d221fa400687f700a20b3489d405180a6014425d813e889b13b458b44358906203a1f9c5db01690f5e0198c7287ab154c2d7857086df13b41b743cf869e16a21e5c5ef065213cc63343c5864612bc6c386a30d4a2bf21d4c4f5088d0e9e3278651095e2d5a137c55f036e15fa11bc4a3168d00263538008844f186c67342179c3209ca109d041157a26aa0bfc4e509da10da07ac6a10d521512071c17f08a203d407141ef8bb204820bdc67f08f2309432a80a882db17b404e40a9a10645ca040c3cb074d00ce0198451089a33aa019cced089e33ca001c003046a06dc04080a9006608d40db803d00a2085c08089e3167236ac8af40a9800605b411a80a882db000c11a81b7042e3e1c6d590fd22bd04b633487348243386413a40fd8d2e1964073c43501cd03e6125842f1edd039e219802481c3038416582d3117d038644882cf1135020601e82351c1602bc0408003015306dc019cdab007a07c42ac915e805f195c52540118be60f42001c03d046a000c70580af01020d6c17f8dab1035000e001835b046a0d6401e8011036e0144019802f046e085c70282151f0e34c431b908b017202f448c905f01c215e418a857b063e0c8c7248c3104260b141d280a9220a039c0968ccb0c6e24640d68a3102da059427284db0a721ab2073c1b7046a037e7c38e0505b500be07381b700a2000c2e98e4901be00f411a8121069e05ec1088315063e00bc2cc908b0cfa0ad42c3803300d20d6c1ac8011058a277c11281ef0a4603e409e822b0c16089c66c8cd315763382073c1212116174c1918051036e08d41ad800300d200cc33e803d069e05ec18a8e491b5607ac06f8211063e00bc2cc85870022084c07382c501da277c11584310a6a182c113826f033e3c9407e8a310d0e0fc44c540fd98d6320466a8cdb01fa338a137c8bb0d0e3e9c6358cd508a2338a113ceb113a1084e019835b027907f6241848d121903e601980f883f706140d441ef8d2e1a545f08bfb16022fbc22786870fb905ee0db8eb713c504862e9834f06b606dc11a805104260a4c6e681fb000615e472485a30242332c1a78f4d06b218dc668861b0d0e279c165892082db201c882851f10e628c4519816d0d1504b630d8cd0824300cc054c0a9220900ce001835b069e08d41ac81b7007a0144383822700660484096828b03f6084c10b8a3d017202f4149817b0af203847b58ccb03de14742718687149a33320f7c54d1452147a0bdc1b713c504b64f181011c91048617f908b042d03e607c835918d103e6054823506b206dc01e8051014607ec37889e31c920b840808c7113a2318a072c2d3104d02a611a8359007a00440db80511b5607c42bc8e4901d602a41ea88371c16) (ReplayFast.packedGroup 6 0x5ec57688cf0ba208443a48187032219f487e83f50b451746230817b15da233c22c8b390326174459dc6090e9117462308b39032617440bd845915da233c31b82870e912ce60bd845908c22bb446787270c1219cc3a4c51d0a3e02fc35d84b703461d22393c67d0e4d17460bd84130ba111866d584609657000c1b14a1f8806105c05f446182f6026c57688cf165619943418fa708c2287c79289498a022f1a230c3ef0826252479243339e7614042b08cfb0c0218dc2d183331b0a0c341878fb908c209ac44e4b25883e140433e817b114e12541628b2501e217d44a34b3797fe1eba59ac60706860dcc18485a2965f136c3548658964b2c9431b4b2d8f2e02d21b9c60706e51e5e41b80bf0dfa1e5a50fc6bb096e287a595c47f05ea1aec2098a1f816e181c08f45d181362bb446786831e4a3cec2e88fa685eb0bd457c85bf217a287a57cc901090e240a1fac35315f10bd67e68483091a0bd205bc6bb082612dc1fa811f168e02da467c67d068a042457288ce964f06441624b2585b61bf46c04b2184a609ca08ec59b0b320d9c01f863701a6382a027cd1b187231f462f811d009d2c7e3e1804e963b0b8c17280be961b0b0c16382e313f12bf6007912e95e30d9c01f8e0a95db36ac4164ad78d761aac2978632949f13cc3db832b088d247e27a84418cae110243ec6bb0162101443e47218e420b7248cc273123e09d2446c837027121ee0c5802e905b026c51c482b8cae166c23e48138d7617ac59347eb833605023efc65f084a1f7c2d0859910ce04448698e588fbf3dd43968ec08ba7109422086ab0d4a139c8ac86328a2b3abc2d344378d7617ac20684a510022af21fbc6ab0d4a18d204dc17b0136082c84684590c120fdc21b80bf13be2bf221bc5110a2a21ea1fbd08d0c122b7c32b820b08b20d1478b8be5113602fc4ef8067082e08fc0eec04506c502de30480be813705ec05b820b03ba10dc22c809b07ee122e2e98847091626322e9c4830922212204dc17b016e11340ee889d02f6077405b844d041610dc33e8b7105aa213c04d8842889b0a7c0b643f788261aec226836f15e20fda22cc6070686169a21bc413221212dc78f806d1dae28ac1a182a30fb609264fc814083bb082c33e81dd058e116416140b7849202dc6d58e9e816f092405b8dab208502de12484370cfa082c24382d51212174c41481dd05860b1c6ce90c5105602dc41645d39b56211c2e9884a8e0b0dac4e4443782f619f41058f1f086e07741638459831e37f41758a2b0c1244241a98f9a849309240bd443782f6092410582d5109217444264249a156082c33e806d221a20d45158241053e0a8c3f58f1f04920a7c44e42498cfa092424a80b5017e0cf62f08a7084930bac08282c682f71a0c1248919086e05ec22c41cd8932109403689f71b2a2db44ea84a922a20d0419e802514d21f7c101824282f716ec2d890d11026223408484a700da2b5c52781cd067a05ea124c43708b22bb457285bf0b7609243824aed88b216fc2dd82490e0a10dc564c3450cfe0424467c4a704962c34612842d0b463b045cd4249849210da41cc19f028510de21b883908b110de34188cf05aa10dc22c85bb1b562152484c67d084510de5768436911b0b5444642bf8406009418982bf06c910de22c8437107336ac8684437886e2b22382c2d51071174633e82c701e2440a21bc4371b5611642dd8a0a886f42ac105867d08b216ec036910d04821fac45c84590b76082c0368a2b15d219f488690ab048227f415580b1015a147434186bd1d72351c3828b1d0d3202d42b085d1086e242432c4b1d80da082c120867d221a42ac3f58978962f127c03691510346066c585820721452c2e24f87b9017e0d0476b4b07834608aa582c49f00da067c8a846eb868a19fc10590ab15be423485c856122263da401286eb00ce0a241b28045047d2c062848ff095cb042412583450cae2c3487985110a1e084405f87b900d24492527cae51c592256036910d048202640128a4f06c9116622c889495ff0b544174afd80d628aa3a4c4e50a9e152428687b88847141421182c701e21d2222bc33301e2115a57bcff507e92ba633e8ae895eb36ac7c64af189561cb2576d0ab041619f425b806d1456090488689fd0286351c574c28705121c9a573cdab1381116622c8ac98d06233e6d58c0c88b336ac7c684590fff067c25b8bbc88b336ac22c4747841e43ca358c1551591174e32f8697084e3d3c7918325063a0c4c0128d550ac2201a22cc9c51b561162124c20b068e19f43ff8adf068a423432985610aca0924688916507be3c5c6b08067048202641b1445992e61a0c60685b5112a1a0c343868513823e3433e820b1e3e42ac036849521460b1c17186bd14560904078810113fa0aac05a80b10ac2147487985a50ba20ccc2fa82130d621ec43a384591341077615881dd2236198434c867d04161ea42e989d1149e43ca44ac895119e082c33e90ab05aa22cc573882e95cb01b456b8ae491a319f42d28ae921e5233e46885b5119d2ba61a1861295cf01b456b82c715cb0734080802495c33a9c8244adf8416419256dc1c706c5073610181cd04812b5e0ee82b0912b23442e0889493571aac21f442f885e26aa56ac5f90bfd2b4e13d8b9102a61c6a40ec157216e17540c9881c959f17ac5c64ab78a12))) (q (q (ReplayFast.packedGroup 6 0x1c5470686d7009a391461540e3805e233c2f48e57064e156433e865d08fe0d3474d820f01fa024e34186651e4a084c5e3400b8db21b8c071800a805317a418f8f67103e29f420489c30c9e15740f28f4b065a140c1dc8093005207d41b4835f046a443c4f741f5863e17a42048f6714fa270c0f2832d1e96207c2ae83b9012600a4483850303ea195c32e84bd0b7e0ff478b8e470a390ff66b5845f07f90ee62f483b90dfe0f041f283cb8d4a45ba0fac81f0aba193c2048a7d063e01b45bc8f01221a129c11980c50c6d079640f855d0cae0c7c4e1840914fa3d9c2f4859b03ea1eec0f481e507961c2c04983691e02241c0148d6b0b7e055407643cb87721bfc5638f548127024c47c90d683eb166c40f864f0ca6195c18f89c3081229f47b3865d02fa0f2c2df836906be1c2c0fa8ffe8b7f12f440f855d0c9e194c32b865d021e11944dd8f008b37207c2ae864f0ca6195c18f840914fa19742cd8369000644344dd459b903e29f47b385e90a2a129c40f855f0aba10247b3831f020204d40128f01008227bc1dc4599899e09d2221c57d0cae110a28ac64f0a29165e2c283190fd1147633f82c514b237dc87a4515858e0b141378f8688c3265c28e438b9f6a09bc85142c988220ffc05f4231816202ec0d441cd93aa00920bdcb17023d00be164802f02f6073454c8231089a20f2017c2c902f60734118802f0716047c57f438b85aa073411882c9162e20ba164c17b005e07341648a991b560e2a22cc6990e69047e20986bb096e3b5c5bc88c307ce0fa408f438b8b622ed21b9c93d223625d217ac4b10e590afe14f8a24839b116434383730a2a08c42308699039a364432f82f5134212c4036901f227a0e0409f83250ca210ac15f89ac86e70bd41b98dab136d0dce17a838b217e0dcc33382f51b5625244d0451585ea36ac459446185ea36ac4b9438b8716116617a8af48717445c118437385ea00bc573436f9efe15d217ac2f50b6208c40178bb522360b5441f433d81ce138a17ac687005e16c417a8dab13710bd611891171b560bd2199c9ef12d10bd62d8802f1346140458942c98b6208c401788b52236228215fc2bf0845098e27286ac846300bc068cdab01a107762f686fd0c79034606889c10b7223a2068c5b10b7e23aa05bc2630bb9026e1168231184d012e0568952807f17843008632805f36ac0ee809b02f60344416802f007e064c17a819300960cca01fc02f03ba20b4258817b013600fc1648599057202dc0c2813c85930cf40bd809b03ba20b4017803f0c12181c258836f05920d9c87989d100d2040443d80be86df05ec04d81dd105a00bc01f8597016e04147f940b7867a05ec416809b03ba00bc01f8607016e180430484b10cbe19f405f82eb00d21a645968ab906d2196469383250f6e0b84129889c867b05ec04d81dd105a00bc01f86090c0e12c420b876f13f204f201fc03f020a0614053c4b1027900fe258803f071619f41758a1f0c6e0ccc23085a306be0d9c2b0831d014e2ae459a4333896200fc50f86370716197c33e84590b4a1f6c053865706d212a42e6813a807f19f410882870b4a0fdc220402f83ba20b40bd809b01a200bc01f86070c121d240c8818715fa0dbc89782c90a2e083c2cc87b70d2e0cca01fc4b10e4e012c0c3836f007d012e108804b0c6e0e2c258867d0e92118443e85a30a2e139c220404b8962104c01fc72d0a2d00be0ee882d096205ec04d80d1005e181c025833d020a2bf401f835f225e417c107859902390cf60bd809b03ba0344416802f0096181c30484b10cbe02fc034836706d2003c57e832520be329c2e6404b8c02182425884090c5218943168a1f00963c54082803115fa44bc1078599023a0b262588065064a0d92017c1dd105a12c404d817b07160b24108820f067a02b40178637189218cc352844102220472017c82d02f6026c0ee833d020a02b4164820f096219f41b985a30cae158422082bb0952110c1fb80ab03e227440178c1f02b220ca1b9c17b013620b40ee833d020a12c41a9813e867b0b24108838b096219f419e863708c2168c1af83670ac2110418e80a709ce0c241b94461841e08441a1859b0dfa2774053811d03da0fd61928046859319f42d28657059212a408089d0867b287c10887268667197c6aa42bb8cae0aea08ec65f0f6e3552088c325088d03461a284250932219c7ef8111023a181c30480bf143e41b4068836f0fbd047621284991fbe0d144338a7b0a2a3dac2e98413023907766d581dc85eb181c59d41dd88c205ec57688cf0ba208440ee819305ea181c3a442f582f61744108846103ba0ae4576809b0326287c31b88cf0cfa43d43a480b106860f8c43e8c490b46145c3df865720b21a940d484e102be2744032813883bb1744108846102f62bb4467867d03ba181c593874883bb026c0bd8aed119e19942e8820f0422118427d867d066602c405d840306860f8c43e833d0c6e168c17a8517158e312432b85630f7e1a9427081dd07ea3cec7d390fd083e03c454d84550e8a1cec466806506c60c3440788aa87eb195c270815502ee022c4e841dd8cae083c76a816b20b2055441989d100060772199c09b02f62bb446786650ba20844230867d0d061d240568187031a0fd431b8c49146a18cc17a86a502e23c9c79d8fa71e4a0ccc59243f588c2) (ReplayFast.packedGroup 6 0xa4049910d0f75024e0178019006e035434281e4805319f474d85590b4a0d0c0ff91651ee9002e01780e5064e0c541078025020204fc01780e5041e0d3400591790cfa00bc2ac865d01ca0c9c07e8019006e0354049400b805e0394193820f005200bc0728327062a009432e8559056a006401b80d50cfa03f428b811b0b0e04040058d5501d607fc1588d7111ba145c109809a81cb00bc00c803701aa156433e86831386160407284bd06d200f601e8e0b0006353c2d240e5803200bc072814d8ab216044e1867d00063a6c2d283430265039601785591386006401b867d06c60d0c07285a50267459416140e5805e15642c0820f0afa17c401b83631b5607ac0208a3704220d0c1b4801901aa03940828133017e0a9c06e40e5806e0d8c01785590afa17c46d582110686223444e40d58ab219f41a28e9b041e03543f185c3024a3c5a06acb2b0b01033e1a68124809b1564197811c807f156433e826f0a0e0fa474d4037805e156433e80190cba1a0c01f80370be220548ba857d03ce0d647b389e7225a2bcc1ab8c9508363adc74d80fd015a03646a787d71cb2170c0748d9b01022c7c6714037805e00fc2ac80190d063d9c01b869d0d56178c20d8d4f01b203540678eb70a0e0d1419f8351069616040a18a390f7607a40bb811d01c900fe1ed83df1d6d00de2ac867d185a15f457983271d36083c014cdab03d50066017803f1732006401f844d0d06206c00c8413005e17a451a803f13e200840268037018612dc1af830d089a1aec520868700523cea026c02f003200fc4f8844d0cfa418c8bc8683103612dc060403f805e00fc58d802f003217a401f8503013a1aec2098e8d009a00dc0bd82a3146a19740a686950ab607fc077823302162b84160818b220905362f48a3508261aec32e8e9707ca327c529889c806f104c35d85e9093e10c42e1810f006e143c74b404d854617a4281867d0a6a082c02680be807f36ac01f4139893e41b201fc02f0bd2006451a86bb08263a3404e8683054a36245638c1f01a600fc748855b03fe207c2cd8333096e206a01fc4130d7617a47b38e570cfa418c01f8327062a28dc0f590cd04de058474d9057068a0d340bf854e809b042c16340298e561cec7614019805e17a40268f2f0a06004c00c83230f6e3c8c1fe4027a042126427381d508ed006601785e9009a140c79783fd00323d2c14f879303b609cc71f824506b218f431b86a50292054c81f401987fa00bc026838b0bd2140c01080130d0600a409c8019097a009c862810b04be053401d813102dd097e20b839d0ff9009e09c8683003212f41c5804d005e17a4797850300420ff400980270ab607fc12f886d05ca0b8c50f833300d608e4077863684bf07fc2f4850300423cbc0148de10d620e1c05e860304be06b20a6c45306ce02c45d380c30795009e6d58019005e17a4026850300421a0c01483fd100e145c1c6838b027212f42e880810026087415a82130142342c1968359004e20d40a68a1e865b344c1ca8c4300760cb2013cc7b073a0d6426c802680330ff4017804d0bd2140c01080131e5e1a0c014867f074a00622e1c65d0d2a156c61843cba2de025c11443a58cba1a6405a855b1221006633f85e90a06043c1638bdd002629642188f2f1c66170c12f82eb1b8a43d45f28019012e1c041a8916f0d4a05ca09cc3fd0d0600bc02685e90a06004c014806d1636040441a8139027e065c0ce847f143e025c1d280b502a603bc1e58174874b17a471983a521fe03b431b814502aa17d449786c712590ff61c5804d0d0600bc01485e90b9a3d2c14f879301ef076c13c80f707f917462f4857d1f1e2304327910a8b9b00bc0268b1b1139170e5ee8a591c2d10ee24684831411009e6218c3518f6009c642438b805e17a4026850300263cbc34180290cba395c33e90630ab214d41058adf01fa038c38b8e9b069a2bcc0b0889515c10cce229836701620cca196c0970162114a026cdab009a28e20fac15313e10136196802f07260134017838b03ea10ea2dfc6030e2d07d64e1830d03ea1a0c79d8f251f4e117e7df880e88770cb401786830052013422f838b0b7e27c4010880703ce07d42f48f3b1e4a3e9c0b38213083e2a441868d99087516fe05a8a8311b9166e33f865d0d2a156c4e18c3113ce19641938da91d1e45b41f285da88bf1a0c22f881a865b1a0c196881a8a3b030c3194515821e05f2221c2151a623df2196c02f0bd20cb41dcc3230962110a196c04d07720e2c0fac51503ea121c1964515891a120c51d85b912190e2e026838b005d07560c981d4871717a41c5445f805e01342f485850afe0c9c0b343fd8e3e033486b43b987fa0c34017889d13e2040402685e90716229c3418f3b1e4a3e9c7df83b887fb00bc44e89f1020201342f485150af90ee6663880f15962672196ca210b72240a0faca170b7224020f2c6831e4a25247d341af882e0d641ab8143027e29a429941678a2a040449f404d9b560132072c081034e1bb482b80e90f860392026ca391b5601320b0c69b02ce1f12071c34f00063a6a026c02f0bd219f42ac804d13ce038c83180c182020b1c001813e809b00bc07190630bd2395c19385350ab219f430c856d03d606bc13785071d3618241a7813f020a02fc060811b0cfa161c15a82c3028605845f685c30ef2)) (q (ReplayFast.packedGroup 6 0x71402b83b98bea0cf63418f071f3e1bd477087d9210906be0ae833c80af03140fe80e100ae17b414f812103d2093c05f844d00da448c31b83f7035e1a1c1c4838d0757071400583a58d063c1c7cf86f51dc2306c7ce41af8ac60cfc2d18651201606bc80340c583fa0314070438d82ba402c26f415b82ba1382090c1fd00ae038414f84090c6e1b7c07081fd0e061a94204805700da448c2f69109017e056c7d9900b04da0b7c1de405783fa038402b806d053e17b4090415b83fa031614f8e3e80af07f4070806d22460cb40708409071a442405f868700da07f42f6829f074a0714204800b2246031431b86831e0e3e7c7708f9d048625142d08056818b07f4381829f081218dc1ce808f0bda01b41d281cb0d4a244c4fe815b07560d8c0628242874b085c11f439d853e17b413c8275039635621c6c1fd01c201b4891832d089a45041a281af0b8d005600a81cb22650e2e0cd854c82b30b6c16e824f02b202fa086c431021a0564076401b8036090a199c2a311d90cbe1e484ff1e510cb60058f070b623d7a18ccdab11b50c1e1d48ded14c50a9e420806d04df3654258913d0856292a108ca1f02a21c3c01a4107820e092a0fecdab03fa084454c819484bf36ac0b3422b8b4e18dc1048a1e842b064c0c78474842307f405a800b059e24ea0fecdab03f90386005868301c107f60058ee8807f102418e806f104200fa0f5c15310da05d4170817101da02142a086e70fc103de2f6829f01ee3d2a0f4c59904e50796625898683bf032c13a41d589f61c120cac00b1081056e073815b158505fe35d8ace82f727442d241678016236a099c5e90771049e01d8176824b02c4155404f863240b201bce05006d00be0338240803317bc2cb400b805e0064005804f0646270c8718b1b024a049c2da8932822b0c8c08a4127805e002c02783231636273c00c89c3024a0354505411589562e8c04d84290856039206ac32300da12c4460855d085235da027c04f01aa04542da802f009e002c0ff81df0ab645dc4994115805e013c00581ff03be156c8bb8166809f002c00c802f022a013c09385b516362652093cb1b1331013e017800b022a049c2da804f0cca2c6c06489a3090624cc871830d101e1d4439c4127805e00640058115024e013c58d80c9134e3514241893721c60c344078a3f0e71049e58d89ca81ab00bc00585e30ab6270c34a865d0cfa082c74d82f91d4e0352092d01d0cfa082c74d83e9026504560058019005e19f4105901d1d360fa48b28f1f0015013e017800b022a049402785b505aa2c6c428404f805e006400581270132049408a860f163606544e5899910aa3514248849f009e05840a68e871a1e13ec7d8838d060e3952027c67f0bde013c281810f156d05861cc8fb11601049e017800b024a006408a812703be282c2da8bb4824f00bc0058115024e05842da82b1013229f42ae80c91372261481189af126617c428188071169058600c812502c20ac400c802f14fa002c04c81270aba059c2f885850a060c344cc89bd02f626cc0a6873c82f7201c45c4167803224da093c02f14fa002c04c81150cba45dc86981270b6a45144a8894d20462552093c02f0cba15fc34e867f0b020c5432c800b18621f8c1018a7d21a602641c682b100320454307812708d6272c0a6891c82c3220c511849310dd05364c480c906da26ca093c02f0b0219742bf869d18621f8c00582030cfe0b1a04cc67f0cba1a542f181ff1386170c7978098824b445c00541158ab22b7a072c1e1039e009206acc2d1e5e078401240c18f6e4472005cdab0015013e18f84070a4e270c01fcd6b06bd002e1698019009e28e408a802f007e17c42f185590032002c06a81ea80170454017803f0af600640a6800b096e17c47b383690bc637047a18401082a2b942ac867d07f2050c299819f04221694586822b1536329c51486871f4e2424449403f9472045400584b7005e156433e8019007e03044f3403f9cae0c540228f670ab219f432e81eb04de141c01f80d51d360b0c3268da906961674583838709a61532067d06901ca0d5c0674115805e41a4616869d0ab245d40ff80190cba355406a87e301d635c446e40cf985a1aac351906903fe153c067854a81cb30b435586a320d207fc2a785490696049206ac67d041e141c46882950585002e6d58019001640f4027409b8b02161432b89aa812717c44f3404f91d616d4477403d83ce059c2be4037842a0a14139400f815e02f420d400b803200bc33e8559006e002c19189c30b02003c01e802f003200dc005800f225a1a742ac83231386035433e865d06c60d0c049804f0b49024e005802f064615642c0912d006e1a74107811d03d2006451c800f864605342588368801719f400c802f01ca0c9c005800f1c160d3c07180af01623adc0ff8612801f1a0c0178019006e035400584bd0126156433e865d0dda003c570404f8cfa44548b28115225d003e6d5802f003200dc06a8683001612f41b3800f1ece19f42ac865d01ca0c9c18a820f01fa11ec5c280930dda355401280e90a2e013c0938e2080170064017803701aa024c0728327062a3d9c2ac867d0cba002c1a780e31d3615fc0ff91750562083c34e86ab004a35540758d71203223742e088b8812728642e0802983fa2be2005c02f01ca0c5400c867d0016) (q (ReplayFast.packedGroup 6 0x134423b8487073111de0ac82cf002a0d4c3cd86890cd20e664eb895e86a71dfc3b58965067e15547328e1f061a07141a988a482b3174c167815907322e6444f43999732124a0acc6250ba60b3c00a8683067e258c0ac837d0dea04bc1cc8f5f0f1e1e7473643998d060df41cc812f1dbe11dc7af46258ba60b3c26c83930bff227c5cc88a48ba736ac16788a5002a0a9c34184d10dea3c1c1d78f9e854f1a0c153837c8ba313ac0ab904e8b9f120c38345cd883e1e8a12fc25f198d171e2048b788a4f0c340a34509924a01cc498402b833a00aa20cc40712090e66040837c83cb0a7c0f242238946149a0c4c4a3033e13c45588171007604ec11181890562010404b80af1dee1062111c4a30732142411188728b87067c341886b06f917061f787f88b3f17e4378459d953225041cc850912e625e41b587f90aaa17e41f785c88b3717c428145998d0613442468f9e8b2f287c3cb404780ca011a2cac8ab0e0e22a20bbc19f02e234840bb457b833e304a2b1ca03090e2802293c19f15790f462f784b71ece0c7c293840707a227bc6b7836081ef04bc07b40d181a2263424389908a9727bc1b0454181621ae2291c023053e27f42f68b2082ef13c40cf817102ee12dc5cc813b0076149c203854d0a0f135c0c686c289c313c40cf84b7209913666d5884089a70c3c37844c980a20a0c37c44c181e61fdc1264493816a24ea23bc5f70bfd11ae142821a88c7287c31e44178f6e094c74c433f867e2272201c28515d10ff634c84c087b712b441c43cf8c9e20aa1e5c6991d450ebe24683ae87931594283418b8316148a11bc511046d04ae058812a87830084403404f8aba013a1dcc6c10bb50eae34c8910874b179c462439d9ebe27321c7c5e31b510d4e37c85cf152d0cf635d8fa484ef199484d422784f209dc14b826680ff0a5c11e406b861a399200ac07f00d6002c341822700fe00546d589370b822362113cb9906f906561138cde80ff0054005833d1e6e0cf403f806b001616d40ca8f5f025e1ffc19f4195867a065219fc0b512490cf658d806a865b430480f891f0ca20f3a035c0151b5601aa185c20504550aee1f7824c84bf0c3426442358bf227ea10bc49f042d0846351827282cf12dc2038210818b063c0a0407f80fe002c06285b51ebd01fe0b3807f025e2272115c253038507860f08462842f10b42848fde84230c7c5bc41fd894e3f7a0eec9950906268a0ebc5810aba23020acc963091a2572068c48d0906267a062c00b002a3cda053c67b068a171c85c83110642009408180f880ff0054035c00b0d063b7c2dd8f06802b36ac00a816680af12645e4401583fa00540058081065900566d58014807f062c3c440358b4e3b942d2834b1eb100560b381fd2236005401a800b007e12c442040159b56002c01a82a703fa446c0fe829f002a17b431e86a5006a002c7de81d903961edc7148840802b07f488d803500160a9c00a81fd082e00d402b81d9099e072c3db8417053e17b41ce81e907ee38642d38ee51629015e14f85ed018900566d581fd0806105c2268035002a038415d81d700ae094c0e582050385015e41387b7067e0c4c5df830a802b07f42018417053e00d42f6800b03d20054127805700d61f844fc80a7108101ae0ec87b702b227f44e8833f06260c2c02f908080af0a7c03f403583fa015c01a84091ca201ac0688409049a0a7c72586371eaa0172035c03500ae07f420480f30622002c12f824d012213dc14f80510c6e3d540e589fd00d60e720a8c345113500d66d5803482930b7416d814f04b602fa035c021002621b477b815902a62acc170818504da05ca01ac16703fa015c2f6800b053e03840408035015e02b40588417010a2264035909d03ba09e413a869b05da072c13382431d2221b42cf85a100422b6a040c29f0bda04bc0ed8210806b0cb40fe829f029218dc2f6863d0d4a015c070844d0d06442430380bf045603140e58035075611fc10b806d046a02041a38331215100d60a880e706a600d2115c1fd053e052431b8607221202fc02b80e1089a1a0c0a7833d045611fc10b806d01020d1410a82dc867b015c0fe829f0c6e181c88480bf029e17b431e86a501c20d4c29c422b8756002c71f8840829305241964211847a1bcc13941498d0e07f42f6829f029203142018211017e1824104822b0485084602b80b9067a13ac108815106a7061c0b8433d83fa17b414f800b018a07141d2422b86a6000c2d34149880607f402b814903af0a7c05f86090412093c115823d067e0b840a989fc8293002c0fe8057053e053c0a4818503ae07147d9824704da05cc1dc83f683af002c0eb806d1081075e0fe829f0489052602b814f05b90386045859480af07f42f6800b00ae02bc05680b1082e0a840ee86370d4a0bb40708edd011209e413a83c1077a06e40a4831111fa0e3a070c0e103fa446c0eb421786ce0da419f833083af229c02b81fd082e02b415080af0c6e048400585f505da0b6c12381d7038a0cf20ebc05703fa0a8403fc5ed1f79015e070800b00ae07f4201829f0c6e181c10b829f00fe075c6254217880607f414f86370c0e0484196405783fa038402b8121825e21e407b405783fa038488d8056818b085c11e4057832a07f4070806d22460cb40fe85ed01c20a7c09081e9048e01b4891800b018a) (ReplayFast.packedGroup 6 0x3ee44c540cf819e262202fc257074a1de4009805f1f5a2e420bcc27f07760e1a07bc5e704ae2c447d9860b0391033e4de83af133101a64c2830f1329011e20984e51111007600e87c3006f007438782b10d0600dc023881a806f1c3c00e82b1006e1fdc33e833f20c6067c0674047a0c629b4105901d0482034c2e940378e16007600e80f7006e23fc2c04037864600761588683006e007402390e31035011e00e8047006e1c3c8718178803b011c1588491008e11fc01b870f00d205e43fe806d003a075a0bcc2b10cba1fa433f810902fa1602034c0371f1d011e01b82b10d06011c40d90e305621c540344047806e03dc3878f8f02f217c48718303008e1ba4327910d127d05e61588715006e01a60bc820c806f1c3c158868300d217c4115847f006e206c193850322ea205432b848b021e444c3808bdd06820d3c0c98a6f048900de11580f700d217c438782b103fe00dc11386e921461fa2115c0690be20c3407b82b10e2a1a0c115881b14aa2ed40ff85030cce0f04344879b0e76331c7cc422b81ee01a42f8830d0e1e0ac438a81ff006e089c79d86e92146201c7d391310d11089e0ff85f100da45d440a86570456089c2818c3704c908ae32b90e90455066618687de806f17c486c90ef0cae193c3f18265221a054c70c8987006d01a615881ff067e0ac449282b701ee1c3c158819900d2124652a8491107501a623f84f1064e0ac40cf85cb0fc624fc2a48069216a1fa215bc2b103fe1c54106c2b71cbd01a625b819f21464544287820d00d239ba0ccc4f1015a06640a78ded02e515260cf84f122861522023c08b008d1ba639b8036845717c428183270fc624fc39b822a8b97054c0808d2f01d90ade3cc8d29126a2cf449940f781ee1e2415887150cca0adc3cb45bf9f4e121c79242b78dd203da0d6c55b0bc6177c2df81ac81ef1fdc158882d0e2a07fc40380f70f2e1fa48ba855121c60c9c2f885c3048e0adc24188aa856f22dc45a89a70bee0adc2e547978d121e64694882681ef0ac40ff87f701ee20b438a8797105520b615888a703fe1fdc38782b10e2a1a0c416882f08fe20cc79d85f10a0645d47de810f22260a7487f8341163920ce38a82b10e1e1fdc0ff8683105a20bc24680c9115222d4458816121c222ba417c8b71e1a22e2416d0ef01ee3ed440d482b8fd21f7a413cee3116d201e334866713451ff60368e3f04820a146a347f785622272014c2d300511fa679d84831f4d1f7e79d8fa71e32203a0bec6570ca605f23ecc0130b851f5e4cc898d20f626423e1c5f1185907ae27a87e50f6e07ac01247bb84ba209a3d6c3df00b91e5e1868f8e8f1311fc04d4779874a010c308476f8336068c0774763828604fc3a8c18302311d261bf86bf051e17fc1ef8a9c8e8b08c409e47379c0a083451e47358dbe1bf431b472b820a3852393c6bb04c51c560ff80148e1f07fc0ac470b8bc630b2323c0ad0c8d0106377852b0082025a1dcc25507711c162f4809c8dff2a943b1813a818727bc06185dc8ad7357c2b546ef8dde4172378c4090c710ece2f680af05320a340f48275076618e22a7c7b90a9d1b8e3718a0e8ddb27bc1af46e9864605e2373c9e910011b8e2408a0c8adf15bc52346d989ee2a52207c40f18b913763748452892713740c8849281370c8c04d46d7861a2e8a363c32500bd1b0e2ed85dd0ace0e1a360c67d04162dc235cce67006118ae07785da870b00941c2862a8d3b15cc39b87a10d121a16333866905aa21da30ec5530b25152e1f5828e82ef18741f78176876f152c1db46418c0215848334147828e0c341ea462981220c4400840498642012211fca6f047d189606c85328b174324155411788ce045a0b4c0e709b9025e2958097015a05a22c4c58b0b1232c22ffc0af016218522e9c2890555170e44b82728b3f17843008a3489c70364229446b848a11ac120439989ca3d4a0a5c4dd09c61aac1cc8f730295167634a87ac84c71a5c1314125817a0492091cc610246308a2ccc0b9015a0aaa284d0291b02090a270c0bf0f720d0c1b344d98cd61fba249cf7709b911de1c18aa0879f0f3c20d442f8bc218f220dd0db085e00920c3c1871cb110660638e44839307242ed43a384da0b821ccc3a31e850c6e134906a854f29242828a56832b06546724223817a393a0c4c0d90835058624f816082ef1dac3bf8e6520fe30820acc159059e22f4167815907320b3c0ac89e102ee0c6c15384d882ef056416784d908320c6c0bb82230311106618d84e109b10e6677082d3163623d218dc2cf02b205dc18d8223a2360b4c47a41779dc205666d582cf114a056426c85c3059e05dc44f83991732088a0bbc3990446056426c84f102ed0e660ac82cf07321362111cdab04450d4e2098b78854f15ec039893a84470a9c3418f9f02b20b3c26c801506a61bd41cc815909b213bc78382cf002a1a0c4528509044617cc04884191dbd0e6627088a486a73c1c341830f110e1dc4452874105e6257c54c859d1dbe167c7ce42a79b220b3c1534329880e252a153c2a7114905666d581588637124c44f415986361a0c1be815910f20cfa18dc68306363e7c2cc837d1e0e056416784d9002a0d4c3cd86891cda19043348f5f1cc6257c1868e26863705641678399065213cc2ff833f152e03cc18d805f20550e660ac82cf0d06))))) (q (q (q (ReplayFast.packedGroup 6 0x3c9424386890f361dac02885cf0b9a01a4013422b80a2030e33e820b221a42ac4fe836080a3014406184a30456439417985ed17362a6451a8803004e36ec11742f38456014406184a321ca0424179819f02790bce19080268457445c061c05101862a641158fa700a2030c100c6bb0bda002c25b880305e6080437384a485e71a0c0eb84511e7613b419e88a68457014422680c384563e9c02880c3033e13c440384b705e60244203817310e6141c12642f380a212dc0cc800b0d06075c2288f3b203e0f6c18683590b5621cc3b484fb0d9908ae02880c30283067c25b806d0282041411587b909ba21ca115c207052e090a0ccc2d311d5030e0618051001612dc11584ef080e0cd43f481990dda14fa115cfa7004e071445a8eed1171030e02886670be6201c0058335096e01b4203832909ba0e2c2298ed7061a0c4405e89ef081e0bcc71f8241101607dc061822a85e7199c2f98051080e12dc03684dd0716114c05e8ed713de103c1948311061a0cd4403800b04da23e4061824303ee08ae1a9879680a3002c341805105e636541158f250b9e3cec2f98091091a0cbc72f87a3083a024408d84a70812276c8b4834f01e50cbe179800b00a2365411585cf21ca0c862f986e921450bce028822b05e60c8421c840921ca29a41188b9b030a38cc3ed8a250e690c86115805105e617cc21c90e514d208c43b986e904f2416c0c287d085e74394013407f840e01fa115d11700a3002c02886831e4a3e9c24388070455033e005879680d301a476990af1cc901a62f384f5203e0e0489e83250626195c21587b70c1a0ee2028c80700160c84068854d019e0a7c0348051038a0bcc0688e5f0f421e643a58d29065d0bce84d80c880d3002c067829f0642034472f879b0ed638fc0e28577169a01a2067c54d06420344403800b0d121e6c3d086cb019e17cc04883a705e6149c5d542f38f421b2c3cd876b05e5153619080d1100e002c3cb854d064203440058e5f0f421e643a58d290b2a0cbe14f880700da102471f82430c6e072c0ec81f70bea187435784fb065e039c5be454d8642034445a8f6311710c86190823ba01e08ea190c06d09622a3401381cb03b21c0435586a506420a7c41a85410c7a133c0f48a1f020a05040c281810efa1e7c4534321916a159445c41778d061a243d086cb1e761c1c0eb879b1da605dc45c41639baa370c27d85f50a9a460405282511c6500460478321002104b645380d100161a0c7d38f250a0234ac45c903b0a660322014c0290be61a0c0e2800b0ada001c7d38f251e7619a4096841f0d123b4c0b180910f45058e4538495041a058c5c845cd801617346d585cf8d06075c79283af1e7517366c88683038a002c2b685cf1f4e3c94334812d090e3b4c34485610f360bd43b581790aee42bc453402b89ea00aa0bbc5f902ed02e605c80bb0c2d051e341880714aa282c5da848b0e0e1a24050879b0f421dac3658146874f26f44d385cd133107761d381dd0acb17ec7ad8d7b18650bce4cc81471329033e403800b01a21a243cc8d290f421b2c3cd873b019e0bcc2b2870712fe41ec4c24353900e002c0ee85530b561da445c872306a5199e6d58027038a1bda2cac80701a216522c0c23b1b56002c3418a0b176a02843338e9f07e2160423f86890f421b2c543458187ea13d46d5800b0fca080c0e58a89019217dc38583970b021b72385c6510c9e10fc0e1830d048e3cfa1fac08b03b2019c1fa46dd803e080c824423b80da407c258913d064a0c4c32b842b0fca27f410181c30476105c6f986dc8e031edc714433589560cd237bc8b9198622d236ec4b114c51b2606b8a308d7f158467d86010dc21afc12d8379106d1afe27b86be811b13dc0468f0a840b15846d5868f040a0912345c15305c1152e2a585d8840b15843478ecf040a090a264c4c918250ba6345865705d11afe68b86bf02a605c235fcd1d1ada0974012468b86fe40ba174c69509ee0dfc35f917102ae0e34174460d8bce05e4295826d0bbe176c1f290508b9f008c7844581861a1bda237c46f10d915960678a8712f90bce4cf899105e6260a2a4ccef0b1e32d20c6c82109560632299c89d0bea17ec05288b48923095c7e2446f84ba0b6a230c36b1ff50f160478278874f266424189a6841b0dfc13f8b090cae08320c6c37f0bca109c4eb831d1392454c0c6846080c7095c052860d1f8901666d58ee8804f0ac4013801d1165009e1e282b100b2002c01388ad0cd2018c458848704571e04344406380161144455865f113a229c276833d117212ac03188b70aaa17e4016872d115d009e02c800b08de22c41d3867f00161a0c5168109173608ac013446f80c622dc02c868302c228b416988af2146223c1b6820b1e2500b6282802c88a319a42e743a588a239b2196c5611aa90afe2b08ade80b336ac0ac83c50d2a1a0c44e88db114e41142f38611144a0e9415f829700be2a9406680131dbe22ac2dd863f075e11fc2688763027e050c02c846f0a6614f41a0832c878b0ac445442cf859e257a1ddc5530eca1d9c7c08b4c874f22ac1d788a886c3082c84843538bf6164a196caa50e3e0d82185c5690f9d05a62758168860712dc1a942b78aca0c2a023c6bb008d09f61d383c484cb12c41964027884a009a115c6c913ed089e34b8b2e841b1b7413e868a83af) (ReplayFast.packedGroup 6 0xa449c844d005236ac0248087097227344e985af1176070c4cd8127061a0c3c194898a8093021c2b681c3009106ee4e985af139901266d586d301860d840dd80492295021e0e18dab0052021c581893913360a7c0618e3f222e27340e2855304960c34187822b1315092e1b7820284571c0c20486a50a7e27bc7c2420f966e27ea043d1170052083c115830d010e36ac84589391176030c07989cd07de16bc52287ee845736ac84589d2841f422c0e18dab005224e44e980c3139a0f543b88741222e080e4cd8207101e26a2043c1c31b5600a484580870052422c10180c31b56274c4e685af07aa1dac3c689bf150e262a103c9bf040b3b6c4cd4203805236ac8458938840317fc2e94105820a1faa0c6c4ad09da4474223842b08520c944fe818d0181070e0e18dab005212c46d388ba83bb148c012418d8406105c0c641c38476070a0ecc9a9206a26d20e1d013005242920c6c2031d32329c3958bb882f7040435840f984163fca06dc43b0ac502de06d80bf080a0aa2020c109049603e41078bb8805336ac02080291fd501066d58029012e445c6d58040812f0b4c46c404180820b4c01488d8808305ec0368097008202dc08f81dd0052101c25b84ef100e002c72f879b0ed61cec494818d0192399418683b7155e1e5a0c6c407096e13bc2f283b7061a15c40c6855106fe1d242a587f8831b16ac66389ae816f00a419f800b012e034472f879b005201044948bab061a070c05b84091afd02de020809700da05ec005802901a2397c3cd876b03b2071412082070bca1e64694818d17560c340e1837f1afe02dc1fd864f051d070e06881c2816f17941bf8d7f07f61fcc30a8495016d07665a689328387084c6ea418d8fae26520bdc0290cfa082c1b081c500da025c020800b0ada0634024c06d1456100c33e820b221a0d8425b8407037610dc76b8049228e0aac1a1817b03722bdc35a8612831b15b40688e5f0f361e643b58d291c3e15dc2b980c9061a15442f28b71040a169472e85f504263072088c2e900e5025e014889d201e01066d580290082025c005856d02220634013914b0606199c0ddc30300da252c515841508060aaa0c6c00b008204443ff8096824f17ec2d583970ed20fbc694875b0ff104463418fa703ae114479d40979b56025c01480d10016173c33e820b067e158476285a4812f201c01480d1001624a43838926808336440208029113a13b40cf812707b501066c880290ada0104258809703da01b40c68541113a12c427a901f227a1bbc183811103760c4c69980b50f761784315418d805219f417a8591067d025e014800b0d06009c0c683811e4a3e9c33484870d121e6410987aa808301043418029001615b417a81c3004e0d8427a901f227a3c947d3830d064a1c3421587b70cd2121c4858097041e0c2c76941c3896207b40368a2b0806351c0a140418d0600a40058041038a009c0c6901f1e4a3e9c0cc830d090e0e92020c4b10052002c3418041195606342df4041896200a42b681ed00da04fc0a1872d0f5204140e184f5203e06740888041228e0c4c05a846f0406294412141c38462138c0d4418d804e13d480f913d0702406418983250cae10ac3db80970406070c3dd80b480df18bc1de40678d2a0cb2014cdab005101462188a7880531a0c014881b00ce01440378177889a127c375406f80522ed40288683103611342b28a0a80a3019c34180291036014410590ab15be44dc08789d1005f27f4017405180523a7c0058683176a01bc52a83af091a028402886830052206c005829f08123b1431b406f8052019c341881b0932275c0bb858107ea0a7c3f282031c79019e3418029103601bc1058067089a282c0c68a55091605dc278863f014202447f990c502e906363418029103601bc33e86dd00ce12ac0c683f50fc90636014806f00ce1a0c40d867d0dba12ac19a802703b21edc75e406f8052019c341881b001611340378029176a05dc03384ab09da1a0c014881b00160fd43f2820303961b7454780c90bfa1c2a0bbc0290401019e014800b1d3e348c033867d0d06206c105818d02ee12f452a8c0718120ebc05082010d7a28ba100c68314590636341881b053e2dc411e80c9038a09da0bbc0290d06206c0338a2d028f082c27a8a331fe5019e014800b1a461a0c40d8067097a051c14f8ce4828f1a0c037c1471459019e0148bb50016348c73687991a521a14341881b02ee0a7c033840900de18dc1b585f515f61abc064818d0425019e5da800b1a4639b43d0874b0f361dac2a986850d06206c2b8869d061a071411e8245004e07dc1018067117e164c1ae8ffc82ef00a45da80519ec6282a014c05100522b940148ac900a100a60bb802904563e9c54c820082ef08ac3418fa700163c940b1c487025b14046ea4029805208ac7d3866900a2002c34184b7025a17cc277840721961fa4344879b0ed6058c76981771f1239920b1c00b096e058c67a412d805212dc1158fa700a2002c341856d03ae114479d84ed05ea2bdc0348027033e407c1ed813d064a29d406082650572234a034c4410cfa04444f183c9041e0b1c16190f3052a453a014c22b00163e9c33486831e4a121c34487990e86014433e806905e600a4264812c85e713cc2588db908821074527820f1772115c87940698456002c7d386690d06)) (q (ReplayFast.packedGroup 6 0x19b44a489b6806f00a404b810b007600dc0348f268077042c032803b1532227201dc097006e3e9c33480291e4e042c0058065096e041444e84f10726067c79d87e9083e1a243cc8143027a1d0c01d80f1045243dc22a41058216019425b8097006e3bfc0148f270016101c1e88a8d1ece21cc3f4819909f63be201bc1110216019425b806d020a025c0a88037039e2274278819f1b36140c35185e30a9e1424779892482a3042c0368065096e20e408ec0291165044608580650052059c498410b9fd6025a084c24b11bd03e660f8ac70a3d03a6863881a81cb054447540d58f8e19cc3df40a98972271a04bc065218e24e2032c065012e03a2034c4a700d21d7401b4069863e3d9c2f7865d0cfe0424253817d0eba160a032c92f01d2002c08e80690bd202a433f81c300ca140c08782c7222e07dc5da80c9091e17f468040a981d2047403485e90a0602a4005811105aa199406a8d2322b61d82054c0210cba19f429a8f670d82082c2ac80f907123a9c08586b880d301a408e8099067d01a6074811d01ca01a435e800b03c2026c0688e5f0cba02a449590a7125907865058bb50bf6400c49540e58cba19f48558f670416156480e80e5006d047607480291f1a445c014800b02c62682074c0691271039607c82c301ca193407482bc813712c406a809b1b7e07842ac81cf023908b601489c680cb17a4797865d0d2a156c03241c38386418a0e3c55b0391070e1058347222203920a6c2c9077902a6492889d067e178c1e540a58a020292034d08b00d102962928b0f1e8901a601480a5121e1a4433c868d0d3601a419f40a5913a02947e786a50d4602a428140c18d4a28ca054c013124a0cfc0a98a8520b90296014893080d7053447140698cf2196c0ff855b138628dc0e38ae080cb15f42bf8045015100be16490a0805719e432d843d0cb100a66d5802b0572070c01780290ada23c415f8a99181a274c11589cd0cfa2b944d4866d127215ec0eb8065133625ec24a80691da613144434069814a2e44305815715ed019625b83db203e247c032834f0e8e0302015c1c300520ae4035802f11e216cc4e68ac9135226fc179802f038600a415c806b11e208b42d989cd159225ec2b68c0d057e24e42428ed3135226fc28084f50056403c80f84b105ea01a40eb87fb136a145c1b68ca883b31784077863282f31784301906e80d7070c15d802f1e4a0b4415c8029057e0b4c035867f1b2a428c5cd849513360a440bc8ed303b2075c44387690e4a0bac4da84ff0f490766164824d05be0f8c2cb41799736428c242825717223ed46e4815702f101ae4d481d91da601ac179cb49133501ae280866d178e39c423f87af07521dac03541d9972205140ab81d885d713ac0ab82e108c238220bcc0230ad21be40bc42d18572070c01489d3137e0afc168899b0052070c01788f1057208ac5a489cd119e26a2168c1c3005226fc4e98d9505a226a401481c313a626fc31187950eb214b4294847f09fa1cb44da42d38052070c4bd42d187e2403c4c542bf8052070c45d42bb838600a449c42b9838600bc40d40f381e60934186836b0e79070e33c84a1038509de40882fd0b9105de0bb88e084970b4442241c3a11636ac80b802f0092070c0bb869116920532115c5bd0cd617ec1dd878f0c3d070e80b802f11c201243488b4911c505de168884682a30b44428414d85a22122088c929169224aa024c8e705a22132017cdab005204445818939089a00a46d5804902222c0c45d893914ee051c064829f01c226fc01789cd029a0542017cb03005d05462aa85fd0f0a1ebc3bf9085048e0b84725814502ae028426389b4829b13ec27f85391369051e14f85ed0f3e2c245c88257010a0b94154862a822301246d58029022222ec4e9893914ee03dc06481470bf205341058ff31e3e063c17181771352431433689e5048e3bd20a3c0291b56012408888bb127229dc07b80c9038600be1058dab1fe624e48558147021e00bc0a841479b56082c7f980f1137e22ec4d481472206266a0e1c0291b5605364e98277139903de5848b9105c60aa407b829d0b1904461b88111038608ac0248dab057226f40a6820b04963fca0a6c0c91172272c438866b1bde39e477a87b506d6091c3ac82e102ae26cc0a682bb1aa50ae60e182b904163fcc024824b8d223f3c35282ff08fe082c33c8dab049628cc4568423115d0ae66d58871057e0ae44dc42bf9b5621c406490170d220afc4d18b4913290afe2d78260845701246d58979114e032413b83731f9e1a94348822a84ef16bc61987910f65070e08880491b56179c13b8b091722095c17181c303920aa445c88b50a660ae62d78adc8553159c0a985d713fa022c308427784ee044402481c31b5625e41b985af0bf6330c0e2807f05d638cc05d88f31941070e15f81c284ef3c7c6d5897902220dcc2d7855304ee39042b942779b5625e41b985fb0b5e01240e2807f19ee18545d38c8e8223196c0248dab124a0cfc49b869904ee36ac492892f113a19e42d784d9186619ac2fd83f10f62249c3b38da70d22044430e847f125624b40fb842284ef24cc10582ff03863fcc2b0845c84cb05ac13a424b8d2e082c07c90c5092619e432d865715c108ae51980f883871a5433c865b0416158457041279c820f52043ca6f0485012604384b91b56) (q (ReplayFast.packedGroup 6 0x2042026c50109020efa024c2e7006100f623684691abd00ee6d58d7503e100ce2258032806f3f1414382da8057035c156402987be185200ec01f002607ca005cdab005200dc005801d005612e402684b70076067c01e85f10cfa395c616855901c6366c049403d8016007401584b90052013401d8037007a067c27884b7102a1f8c0bd85cb14e900ee015801d096e00dc01484b90016013402a803b009101562f8867d1cae30b42ac80e30362024a024c00b003a00ac25c806903ae019401b8029009a0154024803c80ab002c00e802b0972028401b8029009a17c432e86bb082605b440a8a350886098c15085f501aa02a47fc876f1da6155c01640498016007401584b90052013401b8049102a1f8c0808eee809300dc005801d005612e40348029009a0c8c04c88a70d320c9c25b85f10346214c02a804903a61f8c06f810111920b0430782e3055a22ec3f48194809301242e140698016007401584b90052013401b831f0079013679389c68057007400580e8803b002c01b801d00560134564803b902a17c401d85850afa079c034403b80761f8a026c00b10361a44015c037003a17c432e804d001600ac03f867d0ab201ac7928065102a30b42be81e7061a02cc7b387e301c603f406180c103ae04040d880a9101e3bbc1a684fd0e72065c0ce8eb70e9a182c70e8ed280ff00ac01b801d0be201340058815007a0c3403580b3064e0c543f180c3018201fc080817b220a02a410981451fd100f62f8803d0b0901ae845802a80930a0c13c402b806e00742f8800b103601240358679014a156472b8da3061a1a3423f869b005605dc1a6809a814b002c024881b1606289c33c806b003a013401b80e51b4611fc280907b0f6a1d6455481091ca20fbc05240b3864623fc2be404d80160134581881b01662b24059800b003a0134581881b006e20547da40b3801600740268b0310363c94032813301822c8a032cfa71351013601b801d102a00dc00e85f100160134032867d0ab2422c0598f67185a395c792809903ae2b2404980e3018206c41a68eb70bea04142b740c39e76266a054caef13690196026800b1f6a002c026908b00ca02a4060cf2501a20812054c00b009a007484580991e4a02a44e18a45019e22ea054c00b2116028418f81d707e2372c05289a880cb013400e803700ca0c8c89f40a18332273204cceff13a5013601b801d0be2002c40d80490cf2026472b830d0d1a368c34d847f009a05dc348834d00d6026e7a685f5041d02660058049144e206c33c8037003a17c432e80e50d2209f40358177083e120428085fb128e083c078830d02fa15f2034c65d0cae194c2ae80688033205401281e7003101fe0128101221a3e1c16240698cfe1454012403b821e3e8c01d40658cae231c3db404383be07a200ec00b00523c9c116800b0052422c487400b806e007414f800b00ca038402181db22ee438c49f824506b60d3c8894065806e0074021805183b607fc0904043803a2c0c0058029222e209200ec037008600740344043808601440058077160a2b4401b800b00d2010c2f8812f00ee01942fd807f0142127c04c81150a060584064899b22ee043c4da855718ae108404bc4fb0985014603f803700d217c40ed800b00860264871850302c20c9c087805117ba062c2e1407f806e21e4034c00b008601dc0148b171049010e01b8043003a002c88b804300523e32021c00b222e00dc00580430be204bc03486910132438c28189d3137e019405080c9061a0fc445d83c1136a3e441b68ce90e5101a601b8879008700a44e38691001500ee33f910e801700dc01d844d008600dc005801d83b60072005c043005226840058163136d010e03f803b006e45dc2af90e30bda0a7c0ed82790086157401281ff047a261c70c81370cae01a487e407f80762c0c116403b806e01fc0ed803b003b29f400e403b807600dc04b84b900fe04bc0a088ba812f00dc03f812f03b600ec060809b10f2438c3c9801d061a274c4d480970f5e1cec10140978cda39c461987ed14bd01fe014803b006e01fc04b89931342271406189c10bf602a400584831a56372c27d85c1116502a601480a8812f01fc01d818d006d01fe0608097007600dc061802900fd025e01d80370476030404b803b006e00a406189c5134226dc4e085fb01f6041600588ba81f7400c07d8a5c8183422c01d4097807600a4845809713420ca4186831d138e002c4c9843509063c6204bc03b023a403c014908b006e030c03fc9c10052268433889b7138a41ec3d8879d138e002c0688688807700dc01d837100fe076c09785f110f21e4c00e850322ee15440328ad1014226a406485f711760f0401689b480ff00ec1b88029104901965da89cc807700dc04b803b03b604bc2f8807f00ca007487187930a060c8c8bb83c10aa2287405089a913a626fc4e680c9136a17dc27e84c280ff00dc01d85f1025e076c04b86791f9e438c3c988790d4a45dc6d1807f0c1e140c1ab834d06b603041e0824521fa145c184829d07da1fc405f40fb9f5e28445218a6b07e2140480d4097806e019401d81db0be2007428188bb22ee193c329865703b601fc87183270f2617c432e8da706b6170c79e80fb0e4204dc034c2d901d9019601b8879007700a47c689b7134200ec23f84891b4e222a01dc0291342) (ReplayFast.packedGroup 6 0x156c40f87050ab617a432e800d146a2a442278a92801b156c2f485df170a180c0ff8269001a277c6d5838e801b07fc2f4855b0bbe09a486480ad054a1b840068371023e01fa006c55b00ee36ac0068705008e2e1413f86030c5a0e3c4ef823700fd011e2ad85e90e0a4324006865d0d76011c2728eab02ba11dc7d280b313be02da023c6bb008e02c405d840503b1011e1d68386801b156c0ff87051522011c6ed81ac8007003435d800302aa1adc02ec00b00b2228a017c6b70181003627485eb001a00bc02e8697066e0b7c1bd85ad05c10176204805c80cf1a34060405d801a17ac00184cb09d22ab2017c5eb09d20dfc3a986b513e6177408a815d0cae181407782c909b6020c033400d805e0dfc27485eb001a1a5c26b86ad0cc20b7a006c5eb000600bc1bf87d5038236041bd837709d2022403d845910261034286817f00ba003440080cd157642841a685a921e619d40ac893880f7000c017837f09d217ac1bd808900f61f540e08d8106ee102474b9061206d022634b8f1b029500be2f58f0f0bd6296c32584e909b6056c01783ff08221c4c00685eb0c69010632d8661018100be325902f000613a42f58a9d019a205a001c5eb09d21a5c0ee8003071a00bc3568001008209e41398089049e003416486388083000c2f584e90d2e00bc356838d03ba0104127826d0291010600085eb04ea0b6c04487c70de100be01786a1000613a40f38089071a077402086fd05b61f1c83a4041800613a42f583ff017a1a840f3808f071a002c17689a511f900be00184e90d42079c047802f02be0e342f58253049e009416489a4805f2b0c8bd80e6800707742f584e90d2e135c1bb8003008200bc35640418002402c16e82e10fba022420881e0805f0ddc0ee802f0dfa064c5c3402f80060dec0ee84d70d2e13a484385eb005e35d44fe802503c60302017c2790422023c129802480072fcc1bf81dd00f60dec1bb84d70d2e13a42f5801f0026233480582e10fba1bf41278089082209e401788170d421aec55980410502434c33f810f01ba15e42b580031fe5010635d900b0026007c46686970d422acc0d38b8921a619fc2bc80410ad507760ef84e91d8e137c26d864b0866079c04788fd14fe077414c800b1f89077627484df09b610cc32581e7011e17ac34b8f5303ba1ab484381e50181079e274838d0bd61a5c659806f023a0b220efc4e91ea608342f582df06ee0dec19d81df02ba1bf40f281e30789079647e802505b2074410841e18bd609d413c90a104a61f9a0efc4e9041a0b7c1bd8f5305c2094c13d802483af055c7e3908882cf17e427b85f302cd074e0ed812f001607920e7c3450cf611f468386550cae106a0e1cdab0366069484941b3834a002c0d98dab12c506fe2898b5a836701fc00581b30d2236ac4af41b38366122459141b380fe06cc257800b036606f442d81a510ba35343c38da305fe1a94432865110c210fc83d830d0f5e1dac1ea827d10bd06f624d8faa83770d6400d41b380fe002c42c81a510ba1a445a4885a83631a0c03f41a586e201fe6d5807e83471a0c0cec00b1dbd028e03f837100fe1adc32d882907a6210a04cc7c5014617a45488b51060a02620ccc42104bd008e011801703e5038e40480e2832f06fc01b418d831a23620cac08b04e9063600582cb1245062e3488dab018105f6057828910fd05ee16c8e3881ff06cc07f4177897e1462068c0d1040d059e2aa8091120a0fbc13b4149859232ca09bc091166209ec0a484c103a204dc37c414987fe104458e814882ab0ba405a404f8016373200cca85009e13dc048801902ea055418f86d880c709640314161a19207a20a8c4f50889023600386270c5e023438d414182a62cc41d182b0826f094c12e80728267002c6d5839c8243002c7ab411d849e09d208ac15f070904462488b09052a2b4a085c60f05261bcc0e4409d9b56027205fc00b1f3d00ce01983d6813b1aec2a28547017e068c5a386ab022a042c04e829b0221045605f844d175e0302085c9eb013902fe35d854509e2129405f802702161aec2a286ab013a1aec2a284a50a8e13c405f811506be06940138ebb06d2382c00b87771175045635d854509e2151c0d286bb0a8a1aac04e81150d763aec57882f90eee030208ac6bb0a8a13c425280bf004e042e2268371127102fe35d810b017e0454051836707d20be43bb807e822b0dc45a3810b1d760a24060811185ae3b5a05fc10b1d760a241af836907d2028c5a380be82171aec2a286ab013904260058f06820b14043c189fa8203002c07ec2cf135103ee32b80ec81d303a43e240f1937a16bc4db40e98d6e3e3c2f4835703f103962f6827281c706ec4e340679966103c6b440638ab619741068257162209fc16d87cb17223ecc0318d2700cd037e00582e6819f079c47e40c38016236a060c00b06f902ce27284d70d923242054c6e314090296351845a814310bc6c5403580d6002c01a409b854228c201ac3191b5618043708cfb0d06167c01a809b0d7e01fa04dc6830ac2028404d85a281430c0423d86c70f7500d63008cfb0ac213d405080a50b4e00d41a786371bb60902052c325037a34e43f2829f06ae18da050cdab0d06407c03f409b8ca244f403f40998a3a0d8a03fc00b208901ae005815880d3002c1ce406583721e9a02ac30f0b7a)))) (q (q (ReplayFast.packedGroup 6 0x32ec099406384ae018c09c40ab89d61a5c3308157099609ec0a0825301ce00f4817863b20b1028600590948137012403b40758bae09fa030c00b0de5015e27b86990cc208bc09b403f84ae179c5848b91007e177201ac00b006a1a0c6d580bf019a1234061815900b201fc02b830d061e045c27b80611cbe04b408084a71c4e04742a985c703461af436a859c80c336ac01a8683017e015c18680c300fe033424685b100d2389c591810080af36ac341800b006a02fc066848d02b2015c2d885bb00d20674320845f0201015e6d58683006a02fc066848d12b500d66d5800b00b21a0c03f8d95019a04040b1800b00b21a0c2d885bb00d200d40ce4049859a046c0d940438212271a015ce9304f1001e0de807f000e015a009c29f0181001e21284a91b2a275c1898007216213b42738013008600ac77782311ac5010e08180248057109424c8fdf005642c427380070bce0c4c4eb8c57044a055423d834104a218542ec402b93ae0c4c00390b109ce004c21284a909320094081813d0626109425489d7000e42c42738013004a040c32084ed0d4a179c6ca8499046229a438b802b04ae010c2ec81871a7e0184050809b2209010e62b84cd01f500ae2f388fb0d86010c4488c568027179c2b4825502a9001e009800700560ac44698d95114d00ae212911d06aa004c0038313084a12a46ca849913ae1aac2e1815b020601243a2802a80931aac73a8267015e02aa015c103084a12a46ca89d70b86126416e824f021a1bfc13c813d14de1bf40154013800e0c4c19184250952365424c800b0cbe012416e88fd1ec201d471180130cee05646d588ba8093012418984250952126432f80e91abe0094081814b027d03a66ca84990e5a03a4081910509aa05941128181069e04ea074c67706261094254802513fa0744060403da2f60092003c313093200f410a8007084a12a46ca89d7001642c435585c315c60a34177825321d60092062cef703d101d60a48024800f126401e821506260c8c21284a91b2a275c00590b1093a1aac003822502063d844fe8dab03e200ec0dc8dcf180a07a2003c49d092e126410a842509523654005851b04460f746d58ed703e2001c0a4403d89320d3c0628075069e275c7d883130092002c32f80e9003e00f43de8ab281d3109425481cc80eb002c4eb8d95068205740b083451e8e0c4c21284a900ea1c0401286ab020603b40bd85c280eb0d041a2832313ae1094254834b0e6a3654013834f1f620c34024865f003e094c2e182e10d461ef437d8075026621a411f822101d2049c48d41619b9e301438f87dd04e105761a78499018b0614062404993ae002c34c86950d2e1a7c81087fb0091056e02b8325004905562ed8a810bbd052e1a7835b198902d646980b4829306e47d68d748027007c0098d83075504e62ad8479038e17fc0b041239b5601da08fcdab11dd04760058f5e822f002c37a4115803e148a087c1cb056d03e6005880481e33eac23840ef852a0eca074c921001623da06ec6990ab219742f888150062106a06ac2690c6a1eb431e40b3855e387200ac0cd002a03744dc40a58e761d3c0cc4015801603540598015137e03c40748015137e24bc05280ef137a1d5c3d98c3281e303c427d80d5016600544df892f11ce16dc2d989bd136e1adc81289f10d1a084c01086510006057c464814a81e3035405989630172367c3d7877f002a26fc07780e981d2070a077c015137e24bc3c9881521c6032405289bd208e091c3f182e102a622c2052c1db0149005649785b5002a16e42d889bd04ae239c4c389b681d31cc407840d5819a03544de8c3301aa232c4de40dd9fa2070a06ac7870976070a066c00b09a102e6473800b0596258a05bc299023902ce6d58970814b1adc14f80e8814701b403f409980da0302047c19f00fd02264da89a90112262a03bc0b70146026442a827d095e213c1b8884d00ee21144eb831d1cd2023c32883ef1b0e029441d80911051026604c80a3816e0dc40594099814602dc422827d109e0dc404c902500fd02de0d88856816706c442b8691108e21245a4884c8133212442681b110ae39c43d7873b0e12211c25780770f0e215203bc1b110ae21341f8808f0132212c03b884d09fe32f4428849b05fd026627390b0811f212473887b50eb214848ad852881133874064407b85163734139400d80f6003427289570349020e58e815880633a242bf400d801a01ec7fc81a4801b01ec00685e90d7600c46d58a350e0a104c19983eb0512185c83185590c8608cc11c90610166064c0c880d502b2048c42b84b7022d00c604c85e90d7602cc04480b7001a17a435d80bb017200c40668e968063020c0068dad032600c404740b9816e003404485e90d7618d405c80cda2f20302044c099010600346d685e90d7602cc0c98031019a02e40448634819b1aec6c740b7813203e438240b39fea2b343df40998bd21aec00680990a1e104c74b40998a1e14442f486bb0ab219ec04c87c90c1205f431a40998a2217a435d87bf0c7a034c09c408f8a5e1aec40c8c1e811319746bc8ad70c5d020e206807b0d76020c54c831f1ece253c04c8a7c810729f403d8885081a00342f4865d0d761c9c1ba88f90c7901ee03d84b7034901ee2f486bb00f614dc400407b8bd2104c35d809d0c65011e0058a12801b) (ReplayFast.packedGroup 6 0x45ce4029869601040418001005201141ab8243200208241ef80a2808b0104005800106ae090c5538a9f229a1a1c0308aaa8053011401480410016000432e86490cb61a9c3308071003602f41da819d008601a403585af00cd01c602080010cba090c330807100460114014834b00920134353820920020f7c6cb807904da2762051c1430c4a04fa03cc001158101c602280830cc20124000865d0cbe1a9c198835707220ec420583fb048606dc8a3827500e201e456240298cba197c17d83a106610026020830d0cba196c33080090052010c20380cd006a196c330865f017e1974021819d0106000412180a3182a16bc0998e27200204041a884811815028e32d86610cbe02fc041800b00020184713900102020d442408bac80c3192432d86a70de6176c43440098002090c14981b7001217d41f7830d0cb61984005808304360d9425b8e2708fe033408281008053197432d865f0cc2010c013c0bf061e011a004c001048606dc0058da48003196c03f804100521aa4324865b0d4e192c03680a3017a02c405d80ad00020d0c00483e107ce034a000c00100d6197c00080a3017602c405e806d0d52197432486450d421a9c538817901aa0724155806104d609a412b80af06c6030c1de82b31e72009a061c36301aa0184354865d0cbe0de4159852b004d02be05d80b1017a192435380c2800300a403680a3015a000406a80ae818704a406140d58c921a9c41840af8d4205e432286a714e200a432d8061015e293460740618c9219143258383044d000605186a10d4e00041f283d90c6640040578066800301b4051811b0cb6000409583dd07d6400409980af200208745538c01182a2fd45f384190b1e1b3c5c08711046601845b480ff172d02be32e865b0cc2038a000c02900da028c05683c3017602f408d86a90cb6192c26d80af07da00042c38a4d17fa2a8c6078bf117c6031c17b809e8003196c330860f000224e2057c0290cb6287c0949001015d034e1f484db12d201ac057ca4d10d23042056c0bb016202f420084b709c2137407a40a38c92191435380af13da12dc40180a301a61664528858b17a202b2069c0af096e01b435486a101a5028e05784b7100627b403686a90d42028c069ca6f0336119c59440a38c92191432d86a70b320aac52885d30b1605f405140cf8cb619840ce40af8052029632d865f0cc202940808b49017d029632d8661019900a632d807f0052029402080290c92192c83390612282041c1f589f4814b196c03f864b03f9028e4348bce80cf196c3078869182900a605180a50cb600a409980670cb619844e98f110bf6386a052c65b0cc204cc03385af033900a632d866100d200a4051c65d0cb6198402140298c92019c03586a7219207242e284490b62029460a80290c2a0fa41f28c0107862f9c5fa82f7015e1c643998339072a2b6413580a2815f0f345f340a580ce19842fd81a281471924353868e80cf1914350866101460294033829b13be04ac0048d06814b028c05280d30c8a196c32580410536277c057812b08e604d403f40c392ee1762051c001183e029432d80a2814b196c052807e80131b941f48008815f119437281b4815b0b0c0ac40a9818624e2052c0a50cb61984060829b011b129c0468a1e814b02943e982a3094e02340da40a5a14600047ea80a5094e020a052c285014a002c10c40a58106023438e89de811b220487840838cb601fa040c0e91c1d018e27f80a480a70964031405184ae0232018cb990061013e06d80a8806700cc084810300a5012e0c29094805f2e64006c02f2016003434c85f101ba012c1ee86fd0dbe0fdc3e68030809700bc00680dd20161cd41f58d7900610036006802f0be2012c80590cf0f7e1adc018c1d3018100be0058081031617c4017857f22ee1a64018804f05ba0b6c4f880eb1c0a415c1454031805e457401880510d6e19d4741891680a345dc0604031805e17c42bf803113e2054c17080d504da1a940ba4031805e457418a9139103e17c401882df102a0034028800b1eae3bdc1a4871f016e0bb40d780fb010501468ae83152272207c2f880310afe1a6440a865d05ba033c3e089f101f603ac340402f8be2156405682db015e014408e802f01a9047605680af00a20b744f8815f14c229f407d80c0815f02b40fa82dc815b04842ac864f0cae0b7c34c8815001a197436f8b45023a1a9435b84db01061bf431b80ad05c6287a056c159015d020e36f80ad05ca020c057c875015d04762ac86df0c9e17c431a829f00cd045e00189b105bd0436534823114623e540d440938ab6232404941099b56268a081c5890a9103ee34c8a15001a13e203bcf49026501361658dab0016012403b80fb12da3f4425d89670f0e25ac11585fb12ca09f43488baf12ba257c026801481f7087406140f380162582047c0d70e2501e614687e1049100f601e8dab136900f66c68cc7028a1cfc39c872f0eae34a43a6839f0736281c03c83ef09f603cc330808f14e627fc15388d70e7a3f2434c8a6712b204cc278827b18a62cc401e408f873e1db407d808f1fae2992047c079028a13c4047817281f73f5c46a40f393a622ec3b689bf0ff201fa046c4f70bca1a5400c8e4b0df2000414f808c81db30840ea86ae81d339dc70940e78b6e0982052c0a501e61d7c59940af949a)) (q (ReplayFast.packedGroup 6 0x3609980c3001a17c430c8053007a006405285fb01cd0066099803d0aae17ec0238019020200b401c802b0f6608d47a2801509f60e642cd402b8bf6155c016803903b617c43ab9047048e140c26587d8803300f409980470032438401c4019826610b400c836b205e02a200cce8709f62dec0544005a046011c002800d803202a2002c0c3000a02fc0219023008e17142908619015200240318045181a3b4405380d0800b408c0248046800702a400282db000a42dc01c86990bda01cc00180bf016a0054123825b001a02bc7bc81450ef90036002802b216e00e434c85ed00e6000c05f8015007a0034021855505ba016c0a28081008d00ae00286990bda01cc16f8e4705b9004e0158013033900ae05486190bce00bc015836b00ea2e42017c7af0f1a096402185e704ae010458c8e81015e0164052402b805600e43a78fa10202001c05f8aeb028a2e42015cb95015100a6694872501d9005e21386d7024d004e0028b0880170bd403f40058026012400580170026015c00180290026005c0178043007a001402b85ed056200dc0a8809f05c20714186803901aa05146e890b30ed2031c7b880ce8053001c00940178016004c0248f571dee00a40158b95007e005c1c3402b899e017a00bcef7002e0bec0308094805300142f680b71f89004e00285ed1b5600a40098272805336ac015800500ae00a40498cfb0266010c0e28553004e00542ba80a90ed22e5469486b3007100a66d5802b000a02a40148133007a132c01c8e7906da011a014cdab0152001426580051b5602a4345802901c20302014c03d1b560034021802b00ae071400282e1028a00ec06a8089005100ee34c8dab13a2020c08a80c0805300e406a80cf0052034a01bc037018900ae6d5800500ae1a64054804f1c9601e4021863100a1001612b800506360ac400980059b560b6401d8005156a02a2002c0a904ae00f400680430aaa094c16c828d00ae00ec2f6806901c2001413681730d4a13d427583f708c618f476085f501760b940c783ef0dbe073c015400580d2038412b803d001a010c12982d9048e1a6401d800505ca063c0c9823d10ea02344a18ef50bea0fdc0b84005851a0012034c257007a0034021825305b20a341238057007617b40348279010a022c03782e5163a287c31b85f50f8e181c842816902661d5c06680390f661aca037c5ed00f6087c052406984da028a02bc16d053e030402b82e5053e0a840cb82b080af17b403b86bb00fa03bc002403b830a028401d404f9732015a01dc0df009e06142f6803b0352032c13a82d900163cd201dc03b1f5201a403f405180a2045c1264069824220da01dc04f030a03640d581a901be01a40028dab00ae17b414680b701ca06540b5806d007501a60c2804f01b206a406f8dab00ae17b4034828d052202dc072819502d6090c01d4069830a0012027c04f01be1aec2f6807100d214c429d809d0c71013e34c80de805700e406a894301b6130c063804f1019000e05485ed09ea001c064809101861a6400183fd0a2e0b7c54b806f00560262064c00b000e03f406480d5011103261c0807e811302243aa866d104500f66d580c8806b00d401e4089806a022206dc0351439035601a8a4c81a700d450d40cf806a2832063c035141d030e01a897a815f00d44b640ad806a24e2054c0351175029601a88f080d701ac0ce4059828e03da01acdab0152002c0ac80350d06010c5cc8793018100d66d5800b00b200d434180a481330c5c04c40ab89b600e2054c00b1f95029606087ff00fd028e13a817b02dd025e2a880971ed1027e2758157099642dc40e85d5049e02ac28581a10cc62c7203ac15304ae01d413f85dd032a15841548542808736ac0214099865607aa000c0011e6101be000806e811b00041e740838002106a03ec001067901e60008a2e80ef000486f40738002294a038c0011f4901a6000853c80cf00043564049809212bc83e8e6880c3407c03f4049951a01fa01ccdab00921a4404d899d007226b4024827d131e01845a4801480c32ebc02440399b5603cc01c8dab125900e66d5896f056a00e403082570bce0b6c7e28f57052a1b0a030cdab0072260403089b3009219bc06490770f5e1ecc3bf86cb00ce005432189af0b5e393409340678bf20fc431040398072024403080691b5626cc15a806700e2059c0648491052e1e7a038c0490b5e3f444d7406b8bf20322034c04d1b562392030c06100cf0b3409140618e62012202dc0010bda024405b84f70d3201bc0a68e4b0056053c172877c80af0964006405180a2015c08840499b5603e2020c5f50bf601da01ccdab115d00a618790b28013059c03940018106000432d86610131001600582ec8003020c004800500021a8432d86a70cc20304209863504860a4c04680a48013001400087f4800b010400082430002196c3538661000a0024702802904e602a2014c0010cba1a9c33081b7005100260008245001606dc00286490d4e1bcc8a6877b0bb605640308bce800b00140008bb2800b033c00080091752186c5db85a1001200045458ba906c62e841e380c70b0e197432d8661009a012404f8e4505e2001417b86d1174a1b6c01c8ac1181a000432e865f048a016c1c8807c808b16bc09940098012000432d8661010638fc0604029923207b2004c0090052) (q (ReplayFast.packedGroup 5 0x24014806d000603640068007001e0fec5c480ab13de0e841b2400f801e191c6fa897701550036137804904620622003c027001200040368003000e0d2c46080210ec5001e0008027005601b41b28017004e001c006806d00060d940bb80d907f60ec400e8183027d0076014800900361a8c009864f051e183c48a8087046607ba006c025004e006c3518007001a002416e82db03021bcc79e806d22a900361738ef71eae1f840258f3504ca0432003c0130c9e006c3518027004a003400382e71dee3d5c3f083f303f5001e0068011004e000401580090052001c16d82dd0de634840c0801d047a0494047401d87f20192006c0110026193c00d86a3004e00240148201021636ca003c011004e0004012802b001200a46d5801d0b32049406b8bd117120034003834900da008c120400d9b5604c40068118803b009c000802b1b5600b400e87511b5600ac00883f903e606dc6d9402d9c7e0042015c0270026006c0148009004a193c351857d1b5645dc431802b0006026a015c00f0eea06ea003c2e70065000e003800280033eac00040298f0e0002013cda7000100963498000803f12ec000401b9a9a0002009cda30001001e0008fdb0966001c0094019809a238a001c0010e621a4400084bb1fa241c40368ed70c9e0da422989ef017a02c405d801b00060aac8bb824d002f0acc3b14015809a2382009c06d04de114c05880bb000500466d5809a801b007c00e846a801709f4000400985fe00060008008800b0c340024007837a001c24c8c8900b900266d580ac800336ac00040058902083a001cda701e10006000819d0186000c00980c28003030c0048047001600e430c800d00861a6400b8013017e009c01e806b21c210842698555000a0db40158133181a130c00a8035020213ec23f867b068a12d404b8475000216a47f78d4f222a082458581128013002c01c8619001a010c2f980c3002600f40028015015202440048045181a043c3148407002200941268abf10da054c6b580bb07ca3e6c559400b8016011c01480c3007a00b434b800b008e13a42f980670c32003402180a9005e04043368018805f085c35e402d8016011c0068043008a00a401e8167015100a610680c280170e44014800b018500a60618133001a010c00b8027024d005e0238619001a010c009803d00d6155400381010cda00b401c800b005204cc02280170f162b5400a400b801600340218013007a00bc0238619017e00340218013007a085c1a2801507e2015405280a90cf606fc2e886c4805f040433680a90033075c3ab87b30fd90036018819d00320032015c36d0a0a02ca00cc12f0181) (ReplayFast.packedGroup 2 0x11b56007c04d40018002000c6d5818c800300a46d58003001200340008019009a047c2fd8005000e16bc01280b91b8e27ea002cdab0002000c00c800b0be2004c01280150c9e02e4002857c801b01344754007809a23a2001c011177a0044009865100361a940138001004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33502 : (runProg 6 (evenMask 217) (s33502,get4 s33502 0) p33502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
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
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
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
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h63 h64 h69 h74 h89 h94 h96 h100 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u31 := (R u32 (R u30 (R u28 Z1607 28) 30) 32)
  have u24 := (R u32 (R u30 (R u28 Z1617 28) 30) 32)
  have u16 := (R u32 (R u30 (R u28 Z1618 28) 30) 32)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s33502 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4562,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,Z5708,Z943,Z943⟩,⟨(R u100 Z2061 100),(R Z6682 u116 116),(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z2852⟩,⟨⟨Z284,Z4884,Z284,Z284⟩,⟨(R u7 Z1148 7),(R Z5970 u16 16),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2243,(R Z7349 u24 24),Z2243,Z2243⟩,(R Z3069 u127 127)⟩,⟨⟨Z522,Z5148,Z522,Z522⟩,⟨(R u65 Z1698 65),Z6216,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2407 63),Z7827,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3488⟩,⟨⟨(R u71 Z733 71),(R Z5365 u26 26),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1908,(R Z6442 u116 116),Z1908,Z1908⟩,(R Z2610 u116 116),Z3805⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4695,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,Z5769,Z973,Z973⟩,⟨(R u57 Z2089 57),Z6761,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R Z2902 u24 24) u54 54) u64 64)⟩,⟨⟨(R u7 Z305 7),(R (R Z4932 u14 14) u22 22),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1224,Z6016,Z1224,Z1224⟩,⟨Z2274,(R (R Z7488 u16 16) u116 116),Z2274,Z2274⟩,(R u126 Z3200 126)⟩,⟨⟨Z550,Z5190,Z550,Z550⟩,⟨(R u100 Z1751 100),(R Z6286 u116 116),(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2454,Z3651⟩,⟨⟨Z799,(R Z5384 u26 26),Z799,Z799⟩,⟨Z1951,(R Z6506 u24 24),Z1951,Z1951⟩,Z2658,Z3862⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4784 u26 26),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5804,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R Z2185 u74 74),(R Z7020 u116 116),(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R u57 Z2940 57)⟩,⟨⟨Z334,(R (R Z4975 u14 14) u29 29),Z334,Z334⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z6058 u24 24),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2310,Z7624,Z2310,Z2310⟩,Z3319⟩,⟨⟨(R Z597 u92 92),(R Z5266 u22 22),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u100 Z1796 100),(R Z6332 u16 16),(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2499,Z3713⟩,⟨⟨(R u65 Z856 65),(R Z5403 u26 26),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1976,(R Z6576 u31 31),Z1976,Z1976⟩,Z2684,Z4014⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4808,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1072 u69 69),Z5845,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2222,(R (R Z7193 u16 16) u31 31),Z2222,Z2222⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u1 Z389 1),(R Z5078 u26 26),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1498 u89 89) u94 94),(R Z6122 u74 74),(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨Z2346,(R Z7724 u24 24),Z2346,Z2346⟩,Z3382⟩,⟨⟨(R Z646 u69 69),(R Z5319 u26 26),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u100 Z1866 100),Z6378,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u121 Z2544 121),Z3760⟩,⟨⟨Z906,Z5495,Z906,Z906⟩,⟨(R u71 Z2016 71),Z6636,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z2800 126),(R Z4235 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4582,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z950,Z5718,Z950,Z950⟩,⟨(R u100 Z2068 100),(R Z6696 u116 116),(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z2858⟩,⟨⟨Z289,Z4891,Z289,Z289⟩,⟨(R u71 Z1165 71),Z5982,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2249,(R Z7420 u16 16),Z2249,Z2249⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z529,Z5154,Z529,Z529⟩,⟨(R u65 Z1704 65),(R Z6236 u16 16),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2428,(R Z7835 u116 116),Z2428,Z2428⟩,Z3500⟩,⟨⟨(R u71 Z742 71),(R Z5370 u26 26),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1920 u69 69),(R Z6460 u31 31),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2619,Z3824⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4735 u14 14) u26 26),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,Z5776,Z980,Z980⟩,⟨(R u121 Z2117 121),Z6805,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2912⟩,⟨⟨(R u7 Z317 7),(R (R Z4941 u14 14) u26 26),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1231,(R Z6024 u116 116),Z1231,Z1231⟩,⟨Z2278,Z7554,Z2278,Z2278⟩,(R u126 Z3205 126)⟩,⟨⟨(R u28 Z560 28),(R (R Z5198 u22 22) u26 26),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1755,(R Z6298 u16 16),Z1755,Z1755⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),Z3671⟩,⟨⟨(R Z808 u96 96),(R Z5388 u26 26),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1956,(R Z6514 u24 24),Z1956,Z1956⟩,(R Z2663 u116 116),Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4790 u26 26),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1044 u22 22) u29 29),Z5814,(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2189,(R Z7049 u74 74),Z2189,Z2189⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z361 71),(R Z5025 u14 14),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1393 u89 89),Z6070,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7632 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3326⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R Z5275 u22 22),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨Z1817,(R Z6340 u16 16),Z1817,Z1817⟩,Z2503,Z3722⟩,⟨⟨(R Z887 u22 22),(R Z5408 u26 26),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u7 Z1986 7),(R Z6592 u31 31),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4058 u14 14) u26 26)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4861,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1103,Z5854,Z1103,Z1103⟩,⟨Z2226,(R Z7243 u24 24),Z2226,Z2226⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z428 65),(R Z5082 u26 26),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z6164 u74 74) u116 116),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u126 Z2382 126),(R (R Z7730 u24 24) u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3388⟩,⟨⟨(R Z651 u69 69),(R Z5323 u26 26),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z6394 u116 116),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,(R u121 Z2551 121),Z3775⟩,⟨⟨Z910,(R Z5537 u29 29),Z910,Z910⟩,⟨(R u71 Z2022 71),(R Z6648 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z2809 126),(R Z4286 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4603,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z961,Z5741,Z961,Z961⟩,⟨Z2072,Z6706,Z2072,Z2072⟩,(R Z2873 u127 127)⟩,⟨⟨Z293,(R Z4906 u14 14),Z293,Z293⟩,⟨(R u71 Z1172 71),(R Z5996 u31 31),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2258,(R Z7463 u16 16),Z2258,Z2258⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨Z538,Z5168,Z538,Z538⟩,⟨(R u100 Z1739 100),(R Z6252 u24 24),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2434,(R Z7842 u116 116),Z2434,Z2434⟩,Z3517⟩,⟨⟨(R u71 Z749 71),(R Z5375 u26 26),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1924,Z6476,Z1924,Z1924⟩,Z2634,Z3829⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4749 u14 14),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z990 28),Z5786,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u121 Z2125 121),(R (R Z6837 u24 24) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z2924⟩,⟨⟨(R u71 Z322 71),(R (R Z4945 u14 14) u26 26),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),Z6040,(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,⟨(R u100 Z2283 100),(R Z7598 u31 31),(R u100 Z2283 100),(R u100 Z2283 100)⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z577,(R (R Z5202 u22 22) u26 26),Z577,Z577⟩,⟨Z1763,(R (R Z6308 u16 16) u24 24),Z1763,Z1763⟩,Z2484,Z3677⟩,⟨⟨(R u1 Z814 1),(R Z5393 u26 26),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1963,(R Z6524 u24 24),Z1963,Z1963⟩,Z2668,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4794 u26 26),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1053,Z5829,Z1053,Z1053⟩,⟨Z2207,(R (R Z7077 u16 16) u74 74),Z2207,Z2207⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z365 71),(R Z5044 u14 14),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z6082,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2330,(R (R Z7704 u24 24) u31 31),Z2330,Z2330⟩,Z3352⟩,⟨⟨Z629,(R Z5293 u22 22),Z629,Z629⟩,⟨(R u100 Z1849 100),(R Z6348 u16 16),(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2507,Z3737⟩,⟨⟨Z895,(R Z5413 u26 26),Z895,Z895⟩,⟨(R u7 Z1993 7),(R Z6600 u31 31),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2755,Z4130⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4866,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1123 u94 94),Z5866,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2235,(R Z7260 u31 31),Z2235,Z2235⟩,(R u57 Z3032 57)⟩,⟨⟨Z493,(R Z5086 u26 26),Z493,Z493⟩,⟨Z1659,Z6178,Z1659,Z1659⟩,⟨(R u126 Z2390 126),(R Z7781 u31 31),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3424⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R (R Z5333 u26 26) u29 29),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1894,(R Z6414 u31 31),Z1894,Z1894⟩,(R (R Z2581 u54 54) u58 58),Z3782⟩,⟨⟨Z914,(R Z5559 u29 29),Z914,Z914⟩,⟨Z2044,Z6662,Z2044,Z2044⟩,(R u126 Z2816 126),(R Z4302 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4654,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z968,Z5758,Z968,Z968⟩,⟨Z2076,(R (R Z6733 u16 16) u74 74),Z2076,Z2076⟩,Z2878⟩,⟨⟨(R Z297 u69 69),(R Z4918 u14 14),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1212,Z6006,Z1212,Z1212⟩,⟨(R u100 Z2270 100),(R (R Z7477 u16 16) u116 116),(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z545,Z5180,Z545,Z545⟩,⟨Z1744,Z6272,Z1744,Z1744⟩,⟨(R Z2450 u127 127),(R Z7849 u116 116),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3644⟩,⟨⟨Z788,(R Z5379 u26 26),Z788,Z788⟩,⟨Z1937,Z6492,Z1937,Z1937⟩,Z2652,Z3858⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4765,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1008,Z5796,Z1008,Z1008⟩,⟨Z2151,Z6880,Z2151,Z2151⟩,Z2928⟩,⟨⟨(R u71 Z330 71),(R (R Z4949 u14 14) u26 26),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1384,Z6048,Z1384,Z1384⟩,⟨Z2287,Z7612,Z2287,Z2287⟩,(R u126 Z3302 126)⟩,⟨⟨(R (R Z593 u74 74) u92 92),(R (R Z5206 u22 22) u26 26),(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,⟨(R Z1790 u36 36),(R Z6324 u16 16),(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2490,Z3707⟩,⟨⟨(R u65 Z843 65),(R Z5398 u26 26),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1972,(R Z6532 u24 24),Z1972,Z1972⟩,Z2675,(R Z3982 u22 22)⟩⟩,⟨⟨⟨Z141,Z4803,Z141,Z141⟩,⟨Z1060,Z5838,Z1060,Z1060⟩,⟨Z2214,(R (R Z7156 u74 74) u116 116),Z2214,Z2214⟩,(R u121 (R Z2964 u89 89) 121)⟩,⟨⟨(R u71 Z369 71),(R (R Z5057 u22 22) u26 26),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1487,(R Z6094 u116 116),Z1487,Z1487⟩,⟨Z2339,(R Z7718 u24 24),Z2339,Z2339⟩,Z3372⟩,⟨⟨Z637,(R Z5310 u22 22),Z637,Z637⟩,⟨(R u100 Z1857 100),(R Z6366 u31 31),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u121 Z2535 121),Z3756⟩,⟨⟨Z902,Z5477,Z902,Z902⟩,⟨(R u71 Z2007 71),Z6618,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2766,Z4171⟩⟩,⟨⟨⟨Z247,Z4874,Z247,Z247⟩,⟨(R Z1128 u94 94),Z5962,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2239,(R Z7285 u116 116),Z2239,Z2239⟩,(R u121 Z3048 121)⟩,⟨⟨Z517,(R Z5111 u29 29),Z517,Z517⟩,⟨(R u65 Z1689 65),Z6204,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2396,(R Z7821 u116 116),Z2396,Z2396⟩,Z3430⟩,⟨⟨Z705,(R (R Z5337 u26 26) u29 29),Z705,Z705⟩,⟨Z1900,Z6424,Z1900,Z1900⟩,Z2596,Z3793⟩,⟨⟨Z938,(R Z5577 u29 29),Z938,Z938⟩,⟨(R Z2055 u36 36),Z6674,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u63 Z2827 63),Z4350⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4566,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z945,Z5710,Z945,Z945⟩,⟨(R u100 Z2062 100),(R Z6684 u116 116),(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z2854⟩,⟨⟨Z286,Z4886,Z286,Z286⟩,⟨(R u71 Z1158 71),(R Z5972 u16 16),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2245,(R Z7381 u116 116),Z2245,Z2245⟩,Z3071⟩,⟨⟨Z523,Z5150,Z523,Z523⟩,⟨(R u65 Z1700 65),Z6224,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2408,(R Z7828 u116 116),Z2408,Z2408⟩,Z3489⟩,⟨⟨(R u71 Z736 71),(R Z5366 u26 26),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1911,Z6446,Z1911,Z1911⟩,Z2611,Z3806⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4699,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z974,Z5771,Z974,Z974⟩,⟨(R u57 Z2095 57),(R (R Z6784 u16 16) u31 31),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R (R Z2904 u24 24) u54 54) u64 64)⟩,⟨⟨(R u7 Z306 7),(R (R Z4935 u14 14) u22 22),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1227,Z6018,Z1227,Z1227⟩,⟨Z2275,(R Z7490 u24 24),Z2275,Z2275⟩,(R u126 Z3201 126)⟩,⟨⟨(R u28 Z554 28),(R (R Z5193 u22 22) u26 26),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u100 Z1752 100),Z6292,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2459,Z3663⟩,⟨⟨Z802,(R Z5385 u26 26),Z802,Z802⟩,⟨Z1952,(R Z6508 u24 24),Z1952,Z1952⟩,(R Z2660 u116 116),Z3863⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4785 u26 26) u29 29),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5805,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R Z2186 u74 74),Z7031,(R Z2186 u74 74),(R Z2186 u74 74)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z335 7),(R Z5007 u14 14),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1389 u89 89) u92 92),(R Z6060 u24 24),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7627,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3320⟩,⟨⟨(R (R Z598 u74 74) u92 92),(R Z5268 u22 22),(R (R Z598 u74 74) u92 92),(R (R Z598 u74 74) u92 92)⟩,⟨(R u100 Z1797 100),(R Z6334 u16 16),(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2500,Z3716⟩,⟨⟨(R Z859 u89 89),(R Z5404 u26 26),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1977,(R Z6580 u31 31),Z1977,Z1977⟩,(R Z2689 u36 36),Z4022⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4809,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1073 u69 69),Z5847,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2223,(R Z7197 u16 16),Z2223,Z2223⟩,Z3018⟩,⟨⟨(R u1 Z392 1),(R Z5079 u26 26),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1590,(R (R Z6136 u31 31) u74 74),Z1590,Z1590⟩,⟨Z2347,(R Z7727 u24 24),Z2347,Z2347⟩,Z3384⟩,⟨⟨(R Z647 u69 69),(R Z5320 u26 26),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R u100 Z1867 100) u116 116),Z6382,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R u121 Z2547 121),Z3761⟩,⟨⟨Z907,Z5499,Z907,Z907⟩,⟨(R u71 Z2018 71),Z6642,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z2803 126),(R Z4246 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4594,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z952,Z5720,Z952,Z952⟩,⟨(R u100 Z2069 100),Z6698,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z2863⟩,⟨⟨Z290,Z4892,Z290,Z290⟩,⟨(R u71 Z1167 71),(R Z5986 u24 24),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2252,(R (R Z7439 u16 16) u24 24),Z2252,Z2252⟩,(R Z3118 u116 116)⟩,⟨⟨Z531,Z5155,Z531,Z531⟩,⟨Z1706,Z6238,Z1706,Z1706⟩,⟨Z2429,Z7837,Z2429,Z2429⟩,Z3501⟩,⟨⟨(R u71 Z745 71),(R Z5371 u26 26),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1921 u69 69),Z6468,(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2620,Z3826⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4741 u14 14),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z984 28),Z5777,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u121 Z2119 121),(R Z6807 u24 24),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2913⟩,⟨⟨(R u71 Z319 71),(R (R Z4942 u14 14) u26 26),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1232 u96 96),Z6026,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u100 Z2279 100),(R Z7562 u116 116),(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u126 Z3207 126)⟩,⟨⟨Z561,(R (R Z5199 u22 22) u26 26),Z561,Z561⟩,⟨Z1756,(R Z6300 u16 16),Z1756,Z1756⟩,(R (R Z2479 u16 16) u64 64),Z3672⟩,⟨⟨(R Z809 u96 96),(R Z5390 u26 26),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1957,(R Z6516 u24 24),Z1957,Z1957⟩,(R Z2664 u116 116),Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4791 u26 26),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1046 u22 22),Z5818,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2194,(R Z7050 u74 74),Z2194,Z2194⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z362 71),(R Z5027 u14 14),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6074,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R Z2321 u61 61),(R (R Z7701 u24 24) u31 31),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3335⟩,⟨⟨(R Z625 u29 29),(R Z5283 u22 22),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u100 Z1845 100),(R (R Z6342 u16 16) u116 116),(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2504,Z3729⟩,⟨⟨Z891,(R Z5409 u26 26),Z891,Z891⟩,⟨(R u7 Z1987 7),(R (R Z6594 u31 31) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z2741 u54 54) u61 61),(R Z4086 u14 14)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4862,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1105,Z5855,Z1105,Z1105⟩,⟨Z2230,(R Z7244 u24 24),Z2230,Z2230⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u65 Z431 65),(R Z5083 u26 26),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1603 u96 96) u127 127),Z6172,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u126 Z2384 126),(R Z7778 u31 31),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3413⟩,⟨⟨Z680,(R Z5324 u26 26),Z680,Z680⟩,⟨Z1871,Z6398,Z1871,Z1871⟩,Z2556,Z3776⟩,⟨⟨Z911,(R Z5538 u29 29),Z911,Z911⟩,⟨(R u71 Z2023 71),Z6650,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z2812 126),(R Z4290 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4614,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z964,Z5754,Z964,Z964⟩,⟨(R u100 Z2073 100),Z6708,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R Z2875 u127 127)⟩,⟨⟨(R Z294 u69 69),(R Z4913 u14 14),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1174 71),Z5998,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2261,(R Z7464 u16 16),Z2261,Z2261⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨Z540,Z5172,Z540,Z540⟩,⟨(R u100 Z1740 100),(R Z6260 u31 31),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2438,Z7843,Z2438,Z2438⟩,Z3519⟩,⟨⟨(R u71 Z751 71),(R Z5376 u26 26),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1925,Z6478,Z1925,Z1925⟩,Z2635,Z3830⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4752 u26 26),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z997,Z5791,Z997,Z997⟩,⟨(R u121 Z2126 121),Z6866,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z2925 u116 116)⟩,⟨⟨(R u71 Z327 71),(R (R Z4946 u14 14) u26 26),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R (R Z1337 u74 74) u89 89) u92 92) u94 94),(R Z6042 u16 16),(R (R (R (R Z1337 u74 74) u89 89) u92 92) u94 94),(R (R (R (R Z1337 u74 74) u89 89) u92 92) u94 94)⟩,⟨Z2284,(R Z7602 u31 31),Z2284,Z2284⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z579,(R (R Z5203 u22 22) u26 26),Z579,Z579⟩,⟨Z1765,(R (R Z6316 u16 16) u31 31),Z1765,Z1765⟩,Z2485,Z3689⟩,⟨⟨(R u1 Z817 1),(R Z5394 u26 26),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1965,(R (R Z6526 u24 24) u116 116),Z1965,Z1965⟩,Z2670,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4795 u26 26),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1054,Z5830,Z1054,Z1054⟩,⟨Z2210,(R (R Z7079 u16 16) u74 74),Z2210,Z2210⟩,(R u121 Z2958 121)⟩,⟨⟨(R u71 Z366 71),(R Z5049 u14 14),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z6084,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2332,(R Z7713 u24 24),Z2332,Z2332⟩,Z3353⟩,⟨⟨Z631,(R Z5296 u22 22),Z631,Z631⟩,⟨(R u100 Z1851 100),Z6350,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u57 Z2509 57),Z3738⟩,⟨⟨Z897,(R Z5415 u26 26),Z897,Z897⟩,⟨(R u7 Z1995 7),Z6602,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2757,Z4150⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4868,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1124 u94 94),Z5869,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2236,(R Z7261 u31 31),Z2236,Z2236⟩,(R u57 Z3034 57)⟩,⟨⟨Z503,Z5091,Z503,Z503⟩,⟨(R u1 Z1663 1),(R Z6192 u24 24),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2391 126),(R Z7791 u31 31),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3425⟩,⟨⟨(R Z702 u94 94),(R (R Z5334 u26 26) u29 29),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1897,(R Z6416 u31 31),Z1897,Z1897⟩,(R (R Z2582 u54 54) u58 58),Z3784⟩,⟨⟨Z915,(R Z5561 u29 29),Z915,Z915⟩,⟨(R Z2052 u36 36),Z6664,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u126 Z2818 126),(R Z4306 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4655,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,Z5759,Z969,Z969⟩,⟨Z2080,(R Z6744 u74 74),Z2080,Z2080⟩,Z2884⟩,⟨⟨(R Z298 u69 69),(R Z4919 u14 14),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1215,Z6008,Z1215,Z1215⟩,⟨Z2271,(R (R Z7481 u16 16) u116 116),Z2271,Z2271⟩,(R u126 Z3195 126)⟩,⟨⟨Z546,Z5181,Z546,Z546⟩,⟨Z1746,Z6276,Z1746,Z1746⟩,⟨(R Z2451 u127 127),Z7850,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3645⟩,⟨⟨Z791,(R Z5380 u26 26),Z791,Z791⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z6500 u24 24) u31 31),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2655,Z3859⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4768 u22 22) u26 26),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1017 u92 92),Z5797,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6883 u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R Z2929 u116 116)⟩,⟨⟨(R u71 Z331 71),(R (R Z4950 u14 14) u26 26),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1385,Z6052,Z1385,Z1385⟩,⟨(R u100 Z2288 100),Z7615,(R u100 Z2288 100),(R u100 Z2288 100)⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z594 u74 74),(R (R Z5208 u22 22) u29 29),(R Z594 u74 74),(R Z594 u74 74)⟩,⟨Z1791,(R Z6326 u16 16),Z1791,Z1791⟩,Z2493,Z3708⟩,⟨⟨(R u65 Z847 65),(R Z5399 u26 26),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1973,(R Z6570 u31 31),Z1973,Z1973⟩,Z2677,(R Z3986 u26 26)⟩⟩,⟨⟨⟨Z162,Z4804,Z162,Z162⟩,⟨Z1064,Z5840,Z1064,Z1064⟩,⟨Z2217,(R (R Z7165 u74 74) u116 116),Z2217,Z2217⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z370 71),(R Z5073 u26 26),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1495 u89 89) u94 94),Z6098,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨Z2342,(R Z7719 u24 24),Z2342,Z2342⟩,Z3373⟩,⟨⟨Z638,(R Z5316 u26 26),Z638,Z638⟩,⟨(R u100 Z1859 100),(R Z6368 u31 31),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u121 Z2538 121),Z3757⟩,⟨⟨Z903,Z5479,Z903,Z903⟩,⟨(R u71 Z2010 71),(R Z6622 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2767,Z4182⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),Z4876,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1129,Z5964,Z1129,Z1129⟩,⟨Z2240,Z7287,Z2240,Z2240⟩,(R u121 Z3058 121)⟩,⟨⟨Z518,Z5140,Z518,Z518⟩,⟨(R u65 Z1692 65),Z6208,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2401,Z7822,Z2401,Z2401⟩,Z3441⟩,⟨⟨(R u7 Z716 7),(R (R Z5338 u26 26) u29 29),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1902,Z6428,Z1902,Z1902⟩,Z2605,Z3800⟩,⟨⟨Z940,(R Z5578 u29 29),Z940,Z940⟩,⟨(R u100 Z2057 100),Z6676,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u63 Z2830 63),(R Z4403 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4570,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z947,Z5715,Z947,Z947⟩,⟨Z2064,Z6688,Z2064,Z2064⟩,Z2855⟩,⟨⟨Z287,Z4887,Z287,Z287⟩,⟨(R u71 Z1161 71),Z5974,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2246,Z7392,Z2246,Z2246⟩,(R u28 Z3080 28)⟩,⟨⟨Z525,Z5151,Z525,Z525⟩,⟨(R u65 Z1701 65),(R Z6226 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2413 63),(R Z7830 u116 116),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3493⟩,⟨⟨(R u71 Z739 71),(R Z5368 u26 26),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1914,(R Z6452 u24 24),Z1914,Z1914⟩,(R Z2612 u116 116),Z3808⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4703,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u28 Z978 28),Z5772,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u121 Z2112 121),(R Z6790 u16 16),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2907⟩,⟨⟨(R u7 Z314 7),(R (R Z4937 u14 14) u26 26),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1229 u96 96),Z6020,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u100 Z2276 100),Z7500,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u126 Z3202 126)⟩,⟨⟨Z555,(R (R (R Z5194 u22 22) u26 26) u29 29),Z555,Z555⟩,⟨(R u100 Z1753 100),(R Z6294 u16 16),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R Z2475 u46 46) u64 64),Z3665⟩,⟨⟨(R Z805 u96 96),(R Z5386 u26 26),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1954,(R Z6510 u24 24),Z1954,Z1954⟩,(R Z2661 u116 116),Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4788 u26 26),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5809,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R Z2187 u74 74),(R Z7032 u116 116),(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z338 7),(R Z5019 u14 14),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1390 u89 89) u92 92),(R Z6066 u31 31),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7630 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3322⟩,⟨⟨Z599,(R Z5273 u22 22),Z599,Z599⟩,⟨(R u100 Z1799 100),(R Z6336 u16 16),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2501,Z3718⟩,⟨⟨Z864,(R Z5405 u26 26),Z864,Z864⟩,⟨(R u7 Z1981 7),(R Z6584 u31 31),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2719,Z4031⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4810,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1074 u69 69),Z5848,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2224,(R Z7199 u16 16),Z2224,Z2224⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u1 Z398 1),(R Z5080 u26 26),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1591,(R Z6150 u74 74),Z1591,Z1591⟩,⟨(R u126 Z2377 126),(R (R Z7728 u24 24) u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3385⟩,⟨⟨(R Z649 u69 69),(R Z5321 u26 26),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6386,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R u121 Z2548 121),Z3762⟩,⟨⟨Z908,Z5504,Z908,Z908⟩,⟨(R u71 Z2019 71),Z6644,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z2806 126),(R Z4254 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4598,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z954,Z5723,Z954,Z954⟩,⟨Z2070,Z6700,Z2070,Z2070⟩,Z2864⟩,⟨⟨Z291,Z4895,Z291,Z291⟩,⟨(R u71 Z1169 71),(R Z5988 u24 24),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2254,(R (R Z7443 u16 16) u24 24),Z2254,Z2254⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨Z532,Z5158,Z532,Z532⟩,⟨Z1712,Z6244,Z1712,Z1712⟩,⟨Z2431,(R Z7838 u116 116),Z2431,Z2431⟩,Z3503⟩,⟨⟨(R u71 Z746 71),(R Z5373 u26 26),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1922 u69 69),Z6472,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2623,Z3827⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4743 u14 14),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z985 28),Z5780,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u121 Z2121 121),Z6815,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2914⟩,⟨⟨(R u71 Z320 71),(R (R Z4943 u14 14) u26 26),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1233 u96 96),(R Z6030 u74 74),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2281,(R Z7566 u116 116),Z2281,Z2281⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨(R u28 Z562 28),(R (R Z5200 u22 22) u26 26),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1757,(R Z6302 u16 16),Z1757,Z1757⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3674⟩,⟨⟨(R Z810 u96 96),(R Z5391 u26 26),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1959,(R Z6518 u24 24),Z1959,Z1959⟩,Z2665,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4792 u26 26),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1049 u29 29),Z5821,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2196,(R (R Z7051 u74 74) u116 116),Z2196,Z2196⟩,(R u121 Z2954 121)⟩,⟨⟨(R u71 Z363 71),(R Z5040 u14 14),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6076,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2325,(R (R Z7702 u24 24) u31 31),Z2325,Z2325⟩,Z3341⟩,⟨⟨Z626,(R Z5287 u22 22),Z626,Z626⟩,⟨(R u100 Z1846 100),(R (R Z6344 u16 16) u116 116),(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2505,Z3733⟩,⟨⟨Z892,(R Z5410 u26 26),Z892,Z892⟩,⟨(R u7 Z1990 7),(R (R Z6596 u31 31) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z2743 u54 54) u61 61),(R Z4103 u14 14)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4863,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1108,Z5860,Z1108,Z1108⟩,⟨Z2232,(R (R Z7246 u24 24) u116 116),Z2232,Z2232⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R (R Z436 u74 74) u89 89),(R Z5084 u26 26),(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z6174 u16 16),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u126 Z2386 126),(R Z7779 u31 31),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3417⟩,⟨⟨Z682,(R Z5325 u26 26),Z682,Z682⟩,⟨Z1879,Z6404,Z1879,Z1879⟩,Z2560,Z3778⟩,⟨⟨Z912,(R Z5551 u29 29),Z912,Z912⟩,⟨Z2024,Z6652,Z2024,Z2024⟩,(R u126 Z2813 126),(R Z4295 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4631,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z966,Z5755,Z966,Z966⟩,⟨(R u100 Z2074 100),(R Z6710 u116 116),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R Z2876 u127 127)⟩,⟨⟨(R Z295 u69 69),(R Z4915 u14 14),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1175 71),Z6002,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2264 u36 36),(R Z7465 u16 16),(R Z2264 u36 36),(R Z2264 u36 36)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z541,Z5173,Z541,Z541⟩,⟨(R u100 Z1741 100),Z6264,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2440,(R Z7844 u116 116),Z2440,Z2440⟩,Z3613⟩,⟨⟨Z754,(R Z5377 u26 26),Z754,Z754⟩,⟨Z1928,Z6484,Z1928,Z1928⟩,Z2639,Z3831⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4762,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z999,Z5792,Z999,Z999⟩,⟨(R u121 Z2128 121),Z6878,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z2926 u116 116)⟩,⟨⟨(R u71 Z328 71),(R (R Z4947 u14 14) u26 26),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,(R Z6044 u16 16),Z1341,Z1341⟩,⟨(R u100 Z2285 100),(R (R Z7603 u31 31) u116 116),(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z581,(R (R Z5204 u22 22) u26 26),Z581,Z581⟩,⟨(R Z1787 u36 36),(R Z6318 u16 16),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2487,Z3691⟩,⟨⟨(R u1 Z823 1),(R Z5395 u26 26),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1968,(R (R Z6528 u24 24) u116 116),Z1968,Z1968⟩,Z2671,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4796 u26 26),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1056,Z5832,Z1056,Z1056⟩,⟨Z2212,(R (R (R Z7080 u16 16) u74 74) u116 116),Z2212,Z2212⟩,(R u121 Z2959 121)⟩,⟨⟨(R u71 Z367 71),(R Z5052 u14 14),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z6086,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2334,(R Z7714 u24 24),Z2334,Z2334⟩,Z3355⟩,⟨⟨Z632,(R Z5303 u22 22),Z632,Z632⟩,⟨(R u100 Z1853 100),Z6354,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u57 Z2512 57),Z3739⟩,⟨⟨Z899,(R Z5427 u29 29),Z899,Z899⟩,⟨(R u7 Z1996 7),Z6610,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2761,Z4154⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4869,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1126 u94 94),Z5954,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2237,(R Z7262 u31 31),Z2237,Z2237⟩,(R u121 Z3046 121)⟩,⟨⟨Z514,Z5098,Z514,Z514⟩,⟨(R u1 Z1666 1),(R Z6200 u31 31),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2393 126),(R (R Z7792 u31 31) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3427⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R Z5335 u26 26) u29 29),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1898,Z6418,Z1898,Z1898⟩,(R (R Z2585 u54 54) u58 58),Z3787⟩,⟨⟨Z916,(R Z5562 u29 29),Z916,Z916⟩,⟨(R Z2053 u36 36),(R Z6666 u116 116),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2825,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4675,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z970,Z5766,Z970,Z970⟩,⟨Z2083,(R Z6749 u16 16),Z2083,Z2083⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4921 u14 14) u22 22) u26 26),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1220,Z6010,Z1220,Z1220⟩,⟨Z2272,(R (R Z7484 u16 16) u116 116),Z2272,Z2272⟩,(R u126 Z3197 126)⟩,⟨⟨Z548,Z5184,Z548,Z548⟩,⟨(R u100 Z1749 100),Z6278,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2452 u127 127),(R Z7852 u116 116),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3647⟩,⟨⟨Z795,(R Z5382 u26 26),Z795,Z795⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6502 u24 24),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2656,Z3860⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4778 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5799,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2164,(R Z6915 u116 116),Z2164,Z2164⟩,(R Z2930 u116 116)⟩,⟨⟨(R u71 Z332 71),(R Z4962 u14 14),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1386,Z6054,Z1386,Z1386⟩,⟨Z2291,(R Z7621 u116 116),Z2291,Z2291⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R (R Z595 u74 74) u92 92),(R (R Z5230 u22 22) u29 29),(R (R Z595 u74 74) u92 92),(R (R Z595 u74 74) u92 92)⟩,⟨(R u100 Z1793 100),(R Z6328 u16 16),(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2495,Z3710⟩,⟨⟨(R u65 Z849 65),(R Z5400 u26 26),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1974,(R Z6572 u31 31),Z1974,Z1974⟩,Z2679,Z3990⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4806,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1067,Z5841,Z1067,Z1067⟩,⟨Z2219,(R Z7167 u74 74),Z2219,Z2219⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z386,(R (R Z5074 u26 26) u29 29),Z386,Z386⟩,⟨(R (R Z1496 u89 89) u94 94),(R (R Z6110 u16 16) u74 74),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨Z2344,(R (R Z7721 u24 24) u116 116),Z2344,Z2344⟩,Z3375⟩,⟨⟨Z641,(R Z5317 u26 26),Z641,Z641⟩,⟨(R u100 Z1862 100),Z6370,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u121 Z2541 121),Z3758⟩,⟨⟨Z904,Z5481,Z904,Z904⟩,⟨(R u71 Z2012 71),Z6632,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2769,(R (R Z4190 u22 22) u26 26)⟩⟩,⟨⟨⟨(R Z269 u14 14),Z4879,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1141 7),Z5966,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2241,Z7289,Z2241,Z2241⟩,(R u121 Z3059 121)⟩,⟨⟨Z519,Z5142,Z519,Z519⟩,⟨(R u65 Z1694 65),Z6212,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2402,Z7824,Z2402,Z2402⟩,Z3443⟩,⟨⟨(R u7 Z720 7),(R Z5363 u26 26),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1903,Z6432,Z1903,Z1903⟩,(R Z2607 u116 116),Z3801⟩,⟨⟨Z941,(R Z5581 u29 29),Z941,Z941⟩,⟨Z2058,Z6678,Z2058,Z2058⟩,(R u63 Z2836 63),Z4535⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4571,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z948,Z5717,Z948,Z948⟩,⟨(R u100 Z2067 100),(R Z6694 u116 116),(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z2857⟩,⟨⟨Z288,Z4889,Z288,Z288⟩,⟨(R u71 Z1163 71),Z5978,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2248,(R Z7393 u116 116),Z2248,Z2248⟩,(R u28 Z3091 28)⟩,⟨⟨Z526,Z5152,Z526,Z526⟩,⟨(R u65 Z1703 65),Z6232,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2423,Z7831,Z2423,Z2423⟩,Z3498⟩,⟨⟨(R u71 Z740 71),(R Z5369 u26 26),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1919 u69 69),(R Z6458 u31 31),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2613,Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4733 u14 14),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z979 28),Z5774,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u121 Z2115 121),Z6803,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2908⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4938 u14 14) u26 26) u29 29),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1230 u96 96),(R Z6022 u116 116),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u100 Z2277 100),(R (R Z7520 u24 24) u116 116),(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u28 Z556 28),(R (R Z5197 u22 22) u26 26),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u100 Z1754 100),(R Z6296 u16 16),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3668⟩,⟨⟨(R Z807 u96 96),(R Z5387 u26 26),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1955,(R Z6512 u24 24),Z1955,Z1955⟩,(R Z2662 u116 116),Z3868⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4789 u26 26),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1023,Z5812,Z1023,Z1023⟩,⟨(R Z2188 u74 74),(R (R Z7038 u16 16) u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,(R u121 Z2950 121)⟩,⟨⟨(R u7 Z341 7),(R Z5023 u14 14),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1391 u89 89) u92 92),(R Z6068 u31 31),(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7631,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3323⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5274 u22 22),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1805,(R Z6338 u16 16),Z1805,Z1805⟩,Z2502,Z3719⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5406 u26 26),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u7 Z1984 7),(R Z6588 u31 31),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2735,Z4042⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4859,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1075 u69 69),Z5850,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2225,Z7224,Z2225,Z2225⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z424 65),(R Z5081 u26 26),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z6154 u74 74),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u126 Z2380 126),(R Z7729 u24 24),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3386⟩,⟨⟨(R Z650 u69 69),(R Z5322 u26 26),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R u100 Z1869 100) u116 116),Z6390,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,(R u121 Z2550 121),Z3763⟩,⟨⟨Z909,Z5506,Z909,Z909⟩,⟨(R u71 Z2021 71),(R Z6646 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z2807 126),(R Z4278 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4602,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,Z5736,Z958,Z958⟩,⟨Z2071,(R Z6702 u116 116),Z2071,Z2071⟩,(R Z2872 u127 127)⟩,⟨⟨Z292,(R (R Z4905 u14 14) u26 26),Z292,Z292⟩,⟨(R u71 Z1171 71),(R Z5994 u31 31),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2255,(R (R (R Z7459 u16 16) u31 31) u116 116),Z2255,Z2255⟩,(R Z3120 u92 92)⟩,⟨⟨Z535,Z5160,Z535,Z535⟩,⟨Z1729,Z6248,Z1729,Z1729⟩,⟨Z2432,Z7839,Z2432,Z2432⟩,Z3505⟩,⟨⟨(R u71 Z748 71),(R Z5374 u26 26),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1923 u69 69),Z6474,(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2632,Z3828⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4745 u14 14),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z986,Z5781,Z986,Z986⟩,⟨(R u121 Z2123 121),Z6817,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2920⟩,⟨⟨(R u71 Z321 71),(R (R Z4944 u14 14) u26 26),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1234 u96 96),Z6034,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u100 Z2282 100),(R (R Z7586 u24 24) u116 116),(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u28 Z566 28),(R (R Z5201 u22 22) u26 26),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1758,(R Z6304 u16 16),Z1758,Z1758⟩,Z2482,Z3675⟩,⟨⟨Z811,(R Z5392 u26 26),Z811,Z811⟩,⟨Z1960,(R Z6520 u24 24),Z1960,Z1960⟩,Z2667,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4793 u26 26),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1051,Z5828,Z1051,Z1051⟩,⟨Z2198,(R (R Z7066 u74 74) u116 116),Z2198,Z2198⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z364 71),(R Z5042 u14 14),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z6078,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2326,(R (R (R Z7703 u24 24) u31 31) u116 116),Z2326,Z2326⟩,Z3351⟩,⟨⟨Z628,(R Z5290 u22 22),Z628,Z628⟩,⟨(R u100 Z1848 100),(R Z6346 u16 16),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2506,Z3735⟩,⟨⟨Z894,(R Z5412 u26 26),Z894,Z894⟩,⟨(R u7 Z1992 7),(R Z6598 u31 31),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z2744 u54 54) u61 61),(R Z4126 u26 26)⟩⟩,⟨⟨⟨Z188,Z4865,Z188,Z188⟩,⟨Z1114,Z5864,Z1114,Z1114⟩,⟨Z2233,(R Z7258 u31 31),Z2233,Z2233⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z5085 u26 26),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R Z1605 u127 127),(R Z6176 u16 16),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2388 126),(R (R Z7780 u31 31) u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3422⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R Z5332 u26 26) u29 29),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1893,(R Z6408 u24 24),Z1893,Z1893⟩,Z2576,Z3780⟩,⟨⟨Z913,(R Z5552 u29 29),Z913,Z913⟩,⟨Z2030,Z6656,Z2030,Z2030⟩,(R u126 Z2815 126),(R Z4298 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4634,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z967,Z5756,Z967,Z967⟩,⟨(R u100 Z2075 100),(R Z6731 u74 74),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R Z2877 u127 127)⟩,⟨⟨(R Z296 u69 69),(R Z4916 u14 14),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1209,Z6004,Z1209,Z1209⟩,⟨Z2269,(R (R Z7472 u16 16) u116 116),Z2269,Z2269⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z544,Z5178,Z544,Z544⟩,⟨Z1743,Z6268,Z1743,Z1743⟩,⟨(R Z2448 u127 127),(R Z7846 u116 116),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3642⟩,⟨⟨Z785,(R Z5378 u26 26),Z785,Z785⟩,⟨Z1931,(R Z6486 u116 116),Z1931,Z1931⟩,Z2651,Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4763,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1002,Z5794,Z1002,Z1002⟩,⟨Z2131,(R Z6879 u116 116),Z2131,Z2131⟩,(R Z2927 u116 116)⟩,⟨⟨(R u71 Z329 71),(R (R Z4948 u14 14) u26 26),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 Z1349 28),Z6046,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u100 Z2286 100),(R Z7604 u31 31),(R u100 Z2286 100),(R u100 Z2286 100)⟩,(R u126 Z3301 126)⟩,⟨⟨Z590,(R (R Z5205 u22 22) u26 26),Z590,Z590⟩,⟨(R Z1788 u36 36),(R Z6322 u16 16),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2489,Z3696⟩,⟨⟨(R u65 Z840 65),(R Z5397 u26 26),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1971,(R Z6530 u24 24),Z1971,Z1971⟩,Z2673,Z3978⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4797 u26 26),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1058,Z5835,Z1058,Z1058⟩,⟨Z2213,(R Z7155 u74 74),Z2213,Z2213⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z368 71),(R Z5054 u14 14),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1414 28),Z6090,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2336,(R (R Z7716 u24 24) u116 116),Z2336,Z2336⟩,Z3359⟩,⟨⟨Z635,(R Z5308 u22 22),Z635,Z635⟩,⟨(R u100 Z1855 100),(R Z6360 u24 24),(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u57 Z2518 57),Z3752⟩,⟨⟨Z901,Z5473,Z901,Z901⟩,⟨(R u7 Z1997 7),Z6614,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2764,Z4162⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4871,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5958 u74 74),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2238,(R Z7281 u116 116),Z2238,Z2238⟩,(R u121 Z3047 121)⟩,⟨⟨Z515,Z5099,Z515,Z515⟩,⟨(R u1 Z1672 1),Z6202,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2394 126),(R (R Z7796 u31 31) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3428⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R (R Z5336 u26 26) u29 29),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1899,Z6422,Z1899,Z1899⟩,(R (R Z2586 u54 54) u58 58),Z3789⟩,⟨⟨Z917,(R Z5572 u29 29),Z917,Z917⟩,⟨Z2054,Z6672,Z2054,Z2054⟩,Z2826,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4694,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z972 28),Z5768,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u57 Z2086 57),Z6760,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R Z2900 u24 24) u54 54) u64 64)⟩,⟨⟨(R u7 Z304 7),(R (R Z4922 u14 14) u22 22),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1221,Z6014,Z1221,Z1221⟩,⟨(R u100 Z2273 100),(R (R Z7486 u16 16) u116 116),(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u28 Z549 28),Z5185,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u100 Z1750 100),Z6284,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R Z2453 u127 127),Z3649⟩,⟨⟨Z797,(R Z5383 u26 26),Z797,Z797⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6504 u24 24),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2657,Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4779 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1019 u116 116),Z5800,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z2183,(R (R Z6944 u16 16) u116 116),Z2183,Z2183⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4964 u14 14),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1387,Z6056,Z1387,Z1387⟩,⟨Z2295,Z7622,Z2295,Z2295⟩,Z3318⟩,⟨⟨(R (R Z596 u74 74) u92 92),(R (R Z5231 u22 22) u29 29),(R (R Z596 u74 74) u92 92),(R (R Z596 u74 74) u92 92)⟩,⟨(R u100 Z1794 100),(R Z6330 u16 16),(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2498,Z3712⟩,⟨⟨(R u65 Z853 65),(R Z5401 u26 26),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1975,(R Z6574 u31 31),Z1975,Z1975⟩,Z2681,Z4010⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4807,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1070 u69 69),Z5843,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2220,(R Z7169 u74 74),Z2220,Z2220⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z387,(R Z5077 u26 26),Z387,Z387⟩,⟨(R Z1497 u94 94),(R Z6114 u74 74),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2345,(R Z7723 u24 24),Z2345,Z2345⟩,Z3380⟩,⟨⟨Z644,(R Z5318 u26 26),Z644,Z644⟩,⟨(R (R u100 Z1865 100) u116 116),Z6374,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,(R u121 Z2542 121),Z3759⟩,⟨⟨Z905,Z5484,Z905,Z905⟩,⟨(R u71 Z2013 71),Z6634,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2770,(R Z4194 u22 22)⟩⟩,⟨⟨⟨(R Z270 u22 22),Z4883,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u7 Z1145 7),Z5968,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2242,(R Z7290 u116 116),Z2242,Z2242⟩,(R u121 Z3060 121)⟩,⟨⟨Z520,Z5143,Z520,Z520⟩,⟨(R u65 Z1695 65),Z6214,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2404 63),(R Z7825 u116 116),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3445⟩,⟨⟨(R u7 Z723 7),(R Z5364 u26 26),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1905,Z6434,Z1905,Z1905⟩,(R Z2608 u116 116),Z3803⟩,⟨⟨Z942,(R Z5584 u29 29),Z942,Z942⟩,⟨Z2059,Z6680,Z2059,Z2059⟩,Z2848,Z4554⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33502 ok33502)
